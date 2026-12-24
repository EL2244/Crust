import Gyre.Keyed.Quantum.Proof.FollowRel
import Gyre.Keyed.Quantum.Proof.Facts
/-! # Both hosts of Follows as programs with no calls -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β γ δ : Type}

/-! ## Couplings of programs with no calls -/
abbrev Shut := Prog Empty Nil
def lawC (c : Shut α) : PMF α := fixed (fun _ => ()) c
def Cp (P : α → β → Prop) (c : Shut α) (c' : Shut β) : Prop := Coupled P 1 0 (lawC c) (lawC c')
theorem lawC_bind (c : Shut α) (f : α → Shut β) : lawC (c >>= f) = (lawC c).bind fun a => lawC (f a) := by
  induction c with
  | ret a => exact (PMF.pure_bind a fun a => lawC (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind _ _ _).symm
  | ask x => exact x.elim
theorem fixed_onT (T : Table p π) (c : Tabs p π α) : fixed T c = lawC (onT T c) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
namespace Cp
variable {P : α → β → Prop} {P' : γ → δ → Prop}
theorem pure {a b} (h : P a b) : Cp P (pure a) (pure b) := Coupled.pure h
theorem bind {c c'} {f : α → Shut γ} {f' : β → Shut δ} (h : Cp P c c') (hf : ∀ a b, P a b → Cp P' (f a) (f' b)) : Cp P' (c >>= f) (c' >>= f') := by
  unfold Cp; rw [lawC_bind, lawC_bind]; simpa using Coupled.bind h hf
/-- The same draws on both sides. -/
theorem same (c : Shut α) {f : α → Shut γ} {f' : α → Shut δ} (hf : ∀ a, Cp P' (f a) (f' a)) : Cp P' (c >>= f) (c >>= f') :=
  bind (P := Eq) (Coupled.refl _) fun a _ e => e ▸ hf a
/-- Draws of one side alone. -/
theorem right (c : Shut β) {d : Shut γ} {f' : β → Shut δ} (hf : ∀ a, Cp P' d (f' a)) : Cp P' d (c >>= f') :=
  bind (c := Pure.pure ()) (P := fun _ _ => True) (f := fun _ => d) (Coupled.of_forall _ fun _ _ _ => trivial) fun _ a _ => hf a
theorem of_leaves {c : Shut α} (c' : Shut β) {Q : α → Prop} (h : Leaves Q c) (hP : ∀ a b, Q a → P a b) : Cp P c c' := fun F F' h1 hF => by
  have sup : ∀ a ∈ (lawC c).support, Q a := by
    clear hF
    induction c with
    | ret a => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
    | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hb
    | ask x => exact x.elim
  rw [one_mul, add_zero, ← mean_const (lawC c') (mean (lawC c) F)]
  exact mean_mono _ fun b _ => mean_le _ fun a ha => hF a b (hP a b (sup a ha))
theorem mono {Q : α → β → Prop} {c c'} (h : Cp P c c') (i : ∀ a b, P a b → Q a b) : Cp Q c c' := Coupled.mono h i le_rfl le_rfl
end Cp

variable (T : Table p π) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes)
  (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-! ## The simulator -/
/-- The tables as the simulator reads them: a pad of an honest pair is zero until an end has disclosed. -/
def cut (s : Late.State (kinds p π)) : Table p π
  | .inl (.pad none sid d u i l) => if (i, sid) ∈ s.disclosed ∨ (l, sid) ∈ s.disclosed then T (.inl (.pad none sid d u i l)) else (0 : Fq)
  | x => T x
def sim (c : Outer p π α) (s : Late.State (kinds p π)) : Shut (α × Late.State (kinds p π)) := onT T (c.serve (lateHost ω mat Γ H E) s)
theorem sim_pure (a : α) (s) : sim T ω mat Γ H E (pure a) s = pure (a, s) := rfl
theorem sim_bind (c : Outer p π α) (f : α → Outer p π β) (s) :
    sim T ω mat Γ H E (c >>= f) s = sim T ω mat Γ H E c s >>= fun y => sim T ω mat Γ H E (f y.1) y.2 := by
  unfold sim onT; rw [serve_seq, via_bind]
theorem sim_map (f : α → β) (c : Outer p π α) (s) : sim T ω mat Γ H E (f <$> c) s = (fun y => (f y.1, y.2)) <$> sim T ω mat Γ H E c s := by
  unfold sim onT; rw [serve_map, via_map]
theorem sim_sample (l : PMF α) (f : α → Outer p π β) (s) :
    sim T ω mat Γ H E (sample l >>= f) s = sample l >>= fun a => sim T ω mat Γ H E (f a) s := rfl
theorem sim_lift (c : Tabs p π α) (s) : sim T ω mat Γ H E (lift c) s = (·, s) <$> onT (cut T s) c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih =>
    rcases x with x | x
    · cases x
      case pad k' sid d u i l =>
        cases k'
        · refine (sim_bind T ω mat Γ H E (call (.inl (.inl (.pad none sid d u i l)))) (fun r => lift (k r)) s).trans ?_
          by_cases h : (i, sid) ∈ s.disclosed ∨ (l, sid) ∈ s.disclosed
          · have e : cut T s (.inl (.pad none sid d u i l)) = T (.inl (.pad none sid d u i l)) := if_pos h
            simp only [sim, serve_call, lateHost, Late.answer, if_pos h]
            exact (ih _).trans (by rw [← e]; rfl)
          · have e : cut T s (.inl (.pad none sid d u i l)) = (0 : Fq) := if_neg h
            simp only [sim, serve_call, lateHost, Late.answer, if_neg h]
            exact (ih _).trans (by rw [← e]; rfl)
        · exact ih _
      all_goals exact ih _
    · exact ih _
theorem logged_fst (c : Code p π α) (l : Log p π) : Prod.fst <$> logged c l = c := by
  induction c generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg (Prog.ask (.inl x)) (funext fun b => ih b l)
    · cases x <;> exact congrArg (Prog.ask _) (funext fun b => ih b _)
theorem inside_logged (ν inlaid) (m : Mem p π) (c : Code p π α) (l : Log p π) :
    (fun y => (y.1.1, y.2)) <$> inside z ν inlaid m (logged c l) = inside z ν inlaid m c := by
  conv => rhs; rw [← logged_fst c l]
  unfold inside; rw [serve_map]
/-- Honest code on the shadow, with any list of digests. -/
theorem sim_run (m : Mem p π) (c : Code p π α) (ν) (s) (l : Log p π) : sim T ω mat Γ H E (run z m c ν) s =
    (fun y => ((y.1, y.2.1), s)) <$> walk (cut T s) z ν True m c m.book l := by
  rw [run, sim_lift, ← inside_logged z ν True m c l]
  have := onT_inside (cut T s) z ν True m c l
  unfold onT at this ⊢; rw [via_map, this]; simp only [Functor.map_map]
theorem sim_gives {m : Mem p π} {c : Code p π α} {ν s a A} (h : Gives (cut T s) z ν True m m.book c a A) (f : α × Book p.N π → Outer p π β) :
    sim T ω mat Γ H E (run z m c ν >>= f) s = sim T ω mat Γ H E (f (a, m.book)) s := by
  obtain ⟨l', e, -⟩ := h []
  rw [sim_bind, sim_run T z ω mat Γ H E m c ν s [], e]; rfl
theorem cut_hash (s) : (cut T s).hash = T.hash := rfl
theorem cut_keys (s) : (cut T s).keys = T.keys := rfl
theorem evalT_bind [Inhabited α] [Inhabited β] {c : Tabs p π α} (h : NoDraw c) (f : α → Tabs p π β) : evalT T (c >>= f) = evalT T (f (evalT T c)) := by
  induction c with
  | ret a => rfl
  | draw => exact h.elim
  | ask x k ih => exact ih _ (h _)
/-- Reads that are no streams and no pads give the same values in game 3 and on the shadow. -/
theorem rd_cut (ν ν' i i') (m m' : Mem p π) (s) (x : In p π) (h : match x with | .stream .. | .pad .. | .nonce .. => False | _ => True) :
    rd (cut T s) z ν i m x = rd T z ν' i' m' x := by
  cases x <;> first | exact h.elim | skip
  all_goals unfold rd look; simp only [true_or, and_true, true_and]
  all_goals first | rfl | skip
  · split <;> rfl
  all_goals split; swap; rfl
  all_goals (simp only [drawn, side, priv, call, Prog.bind_eq, Prog.bind, evalT]; erw [apply_ite (evalT _), apply_ite (evalT _)]; rfl)
/-! ## A move of the late game -/
/-- Honest code of the late game on the tables, with its list. -/
def act (c : Late.Act (kinds p π) Empty (fun _ => Unit) α) (l : List (Late.Entry (kinds p π))) : Shut (α × List (Late.Entry (kinds p π))) :=
  onT T ((c.serve (Late.resolve (format (p := p) (π := π) mat)) l).via fun | .inl e => e.elim | .inr a => late a)
/-- The reply of the late game after the move. -/
def face (mv : Late.Move (kinds p π)) (s : Late.State (kinds p π)) (o : List Fq) (t : Late.State (kinds p π)) : Late.Reply (kinds p π) :=
  (o, (t.procs[mv.proc s]?).map fun x => (x.toFace, Late.kind (Late.place Γ H E t x).1, (Late.place Γ H E t x).2))
theorem sim_ideal (mv) (s) : sim T ω mat Γ H E (ideal mv) s = (fun y => (face Γ H E mv s y.1.1 y.1.2.1, { y.1.2.1 with log := y.2 })) <$>
    act T mat (Late.drive (format mat) Γ H E plainHook ω mv s ()) s.log := by
  simp only [sim, ideal, serve_call, lateHost, Late.answer, act, onT, via_map, Functor.map_map]; rfl
theorem act_pure (a : α) (l) : act T mat (pure a) l = pure (a, l) := rfl
theorem act_bind (c : Late.Act (kinds p π) Empty (fun _ => Unit) α) (f : α → Late.Act (kinds p π) Empty (fun _ => Unit) β) (l) :
    act T mat (c >>= f) l = act T mat c l >>= fun y => act T mat (f y.1) y.2 := by
  unfold act onT; rw [serve_seq, via_bind, via_bind]
theorem act_map (f : α → β) (c : Late.Act (kinds p π) Empty (fun _ => Unit) α) (l) :
    act T mat (f <$> c) l = (fun y => (f y.1, y.2)) <$> act T mat c l := by
  unfold act onT; rw [serve_map, via_map, via_map]
/-- The digest of a datum on the tables. -/
def dig (a : Late.Datum (kinds p π)) : Digest := Late.value T.hash ((format mat).code a)
theorem act_hash (a) (l) : act T mat (Late.hash a) l = pure (dig T mat a, .datum a (dig T mat a) :: l) := by
  rcases a with ⟨_ | _, _, _, _ | _⟩ | _ | _ | ⟨_, _, _, _ | _⟩ | _ | _ | _ | _ <;> rfl
theorem act_look (x : Late.In (kinds p π)) (l) : act T mat (Late.look x) l =
    pure (T (.inl x), if x matches .pad .. then l else .read x (T (.inl x)) :: l) := by cases x <;> rfl
theorem simHost_eq (mv) (v : Mem p π × Late.State (kinds p π)) : fixed T (simHost z ω enc mat Γ H E (.inr mv) v) =
    lawC ((fun y => (y.1.1, y.1.2, y.2)) <$> sim T ω mat Γ H E (mimic z enc mat Γ H E mv v.1) v.2) := by
  rw [fixed_onT]; unfold simHost sim onT; rw [via_map]; rfl
/-! ## Game 3 -/
theorem host_eq (mv) (u : Mem p π × Log p π) (hc : ¬ Clash u.2) : fixed T (host 3 z ω enc mat Γ H E (.inr mv) u) =
    lawC ((fun y => if Clash y.2.2 then ({}, u.1, y.2.2) else y) <$> onT T (moveAt 3 z ω enc mat Γ H E mv u.1 u.2)) := by
  rw [fixed_onT]; simp only [host, if_neg hc]; unfold onT; rw [via_map]
/-- It is enough to relate the two programs where game 3 ends with no clash. -/
theorem mirrors_of (mv) {u v} (hc : ¬ Clash u.2) (h : Cp (fun y y' => ¬ Clash y.2.2 → y.1 = y'.1.1 ∧ Rel T z ω y.2 (y'.1.2, y'.2))
      (onT T (moveAt 3 z ω enc mat Γ H E mv u.1 u.2)) (sim T ω mat Γ H E (mimic z enc mat Γ H E mv v.1) v.2)) :
    Coupled (Alike T z ω) 1 0 (fixed T (host 3 z ω enc mat Γ H E (.inr mv) u)) (fixed T (simHost z ω enc mat Γ H E (.inr mv) v)) := by
  rw [host_eq T z ω enc mat Γ H E mv u hc, simHost_eq]
  refine Cp.bind h fun y y' a => Cp.pure ?_
  dsimp only
  by_cases c : Clash y.2.2
  · exact .inl (by rw [if_pos c]; exact c)
  · rw [if_neg c]; exact .inr (a c)
end Gyre.Keyed.Typed.Lifted
