import RobustTables.Proof.Ahead.Real.Defs

/-! # Both forms of the real game on fixed cells -/
noncomputable section
namespace RobustTables.Ahead.RealGame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open scoped ENNReal

section General
variable {α β : Type}
/-- A coupling may read the support of the right side. -/
theorem coupled_on {Rel : α → β → Prop} {P : β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') (s : ∀ b ∈ μ'.support, P b) :
    Coupled (fun a b => Rel a b ∧ P b) 1 0 μ μ' := fun F F' h1 hF => by
  refine (c F (fun b => if P b then F' b else 1) h1 fun a b r => ?_).trans_eq ?_
  · split_ifs with e; exacts [hF a b ⟨r, e⟩, h1 a]
  · rw [mean_congr μ' fun b hb => if_pos (s b hb)]
theorem ends_fixed {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {P : α → Prop} {q : Prog Z V α} (e : Ends P q) : ∀ a ∈ (fixed g q).support, P a := by
  induction q with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact e
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (e b hb) r hr
  | ask x k ih => exact ih _ (e _)
theorem fixed_mapM {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {f : α → Prog Z V β} {v : α → β} (h : ∀ a, fixed g (f a) = .pure (v a)) (l : List α) :
    fixed g (l.mapM f) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, fixed_seq, h, PMF.pure_bind, fixed_seq, ih, PMF.pure_bind]; rfl
theorem foldl_update [DecidableEq α] (l : List α) (v : α → β) (f : α → β) (a : α) :
    l.foldl (fun g x => update g x (v x)) f a = if a ∈ l then v a else f a := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    by_cases e : a = x
    · subst e; simp
    · simp [e]
/-- The point of a holder in the named set does not read the value. -/
theorem fill_mem {H R : Type} [CommRing R] (π : Points H R) {B : Finset H} {j : H} (hj : j ∈ B) (a v : R) (y : H → R) :
    π.fill a B v y j = ∑ l ∈ B, y l * ((π.x j - a) * Ring.inverse (π.x l - a) * π.phi (π.x l) (B.erase l) (π.x j)) := by
  rw [Points.fill, Points.phi, prod_eq_zero hj (by simp), mul_zero, zero_add]
end General

variable {p : Profile} {X : Firm p} (ν : Shares → PMF Pair) (C C' : Finset p.Party) (Q : ℕ) {τ : Type} (h : (x : Bytes) → τ → PMF (Out × τ)) (g : Values X)
  {α β : Type}
theorem sums_known {j : p.Party} (hj : j ∈ C') (m : Named X.R) (n a x μ k w) : sums C' m n a x μ k w j = sums C' m n a 0 0 0 w j := by
  simp only [sums, Named.atZero, keyPoints, fill_mem _ hj]
theorem keyPoints_known {j : p.Party} (hj : j ∈ C') (n a) (k : X.Keys) : keyPoints C' n a k j = keyPoints C' n a 0 j := by
  funext o; simp only [keyPoints, fill_mem _ hj]

/-! ## The operations on tables -/
/-- The law of a caller on tables. -/
def ev (q : Ops X α) : PMF α := fixed g (q.via (onTables ν C))
theorem ev_seq (q : Ops X α) (f : α → Ops X β) : ev ν C g (q >>= f) = (ev ν C g q).bind fun a => ev ν C g (f a) := by
  rw [ev, via_bind', fixed_seq]; rfl
theorem ev_map (f : α → β) (q : Ops X α) : ev ν C g (f <$> q) = (ev ν C g q).map f := ev_seq ν C g q _
theorem ev_pure (a : α) : ev ν C g (pure a : Ops X α) = .pure a := rfl
theorem ev_op (x : Op X) : ev ν C g (op x) = fixed g (onTables ν C x) := congrArg (fixed g) (bind_pure (onTables ν C x))
theorem ev_each {n : ℕ} {f : Fin n → Ops X α} {v : Fin n → α} (e : ∀ i, ev ν C g (f i) = .pure (v i)) : ev ν C g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, ev_seq, e 0, PMF.pure_bind, ev_seq, ih fun i => e i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem ev_mapM {f : α → Ops X β} {v : α → β} (e : ∀ a, ev ν C g (f a) = .pure (v a)) (l : List α) : ev ν C g (l.mapM f) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ev_seq, e, PMF.pure_bind, ev_seq, ih, PMF.pure_bind]; rfl
theorem ev_ask (z : X.Early) : ev ν C g (op (.ask z)) = .pure (tableAt g z) := ev_op ν C g _
theorem ev_keys (a : Name) : ev ν C g (op (.keys a)) = .pure (keysAt g a) := (ev_op ν C g _).trans (fixed_allKeys g a)
theorem ev_known (a : Name) : ev ν C g (op (.known a)) = .pure (knownAt C g a) := (ev_op ν C g _).trans (fixed_knownKeys C g a)
theorem ev_salt (j : p.Party) (a : Name) : ev ν C g (op (.salt j a)) = .pure (g (.salt, .salt j a)) := ev_op ν C g _
theorem ev_leaf (j : p.Party) (a : Name) (m) : ev ν C g (op (.leaf j a m)) = .pure (tableAt g (.leaf a j (g (.salt, .salt j a)) m)) := ev_op ν C g _
/-- The Commit at true points of the tables. -/
def commitAt (key : Key) (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) : Sent :=
  shaped C' key F V a j (tableAt g (.noise a j (keysAt g a (.inl j)) (centres C' F V a j)))
    fun l => if l ∈ (members a).erase j then tableAt g (.pad a s(j, l) (keysAt g a (.inr s(j, l)))) else 0
theorem ev_form (key : Key) (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) : ev ν C g (form C' key F V a j) = .pure (commitAt C' g key F V a j) := by
  have e : ev ν C g (op (.noise j a (centres C' F V a j))) = .pure (tableAt g (.noise a j (keysAt g a (.inl j)) (centres C' F V a j))) := ev_op ν C g _
  rw [form, ev_seq, e, PMF.pure_bind, ev_seq, ev_each (v := fun l => if l ∈ (members a).erase j then
    tableAt g (.pad a s(j, l) (keysAt g a (.inr s(j, l)))) else 0), PMF.pure_bind]
  · rfl
  · intro l; split_ifs; exacts [ev_op ν C g _, rfl]
theorem fixed_remake (key : Key) (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) :
    fixed g (remake table key.1.2 a j (claimed C' (F.at' (some (.attempt a))) a (V.nonces a).x (V.nonces a).mask (keysAt g a) j)) =
      .pure (commitAt C' g key F V a j) := by
  rw [remake, fixed_seq, fixed_table, PMF.pure_bind, fixed_seq, fixed_each (v := fun l => if l ∈ (members a).erase j then
    tableAt g (.pad a s(j, l) (keysAt g a (.inr s(j, l)))) else 0), PMF.pure_bind]
  · rfl
  · intro l; split_ifs with e
    · simp only [claimed]; rw [if_pos e]; rfl
    · rfl

/-! ## Code of the game on cells -/
/-- The law of code of the game. -/
def run (c : X.Whole α) (t : τ) : PMF (α × τ) := fixed g (spread h false c t)
theorem run_seq (c : X.Whole α) (f : α → X.Whole β) (t : τ) : run h g (c >>= f) t = (run h g c t).bind fun r => run h g (f r.1) r.2 := by
  rw [run, spread, serve_seq, fixed_seq]; rfl
theorem run_map (f : α → β) (c : X.Whole α) (t : τ) : run h g (f <$> c) t = (run h g c t).map fun r => (f r.1, r.2) := run_seq h g c _ t
theorem run_pure (a : α) (t : τ) : run h g (pure a : X.Whole α) t = .pure (a, t) := rfl
theorem run_early (z : X.Early) (t : τ) : run h g (early z) t = .pure (tableAt g z, t) := rfl
theorem run_keys (a : Name) (t : τ) : run h g (keysOf a) t = .pure (keysAt g a, t) := by
  refine (fixed_seq g ((·, t) <$> allKeys a) _).trans ?_
  rw [fixed_map, fixed_allKeys, PMF.pure_map, PMF.pure_bind]; rfl
theorem run_lift (c : X.Rear α) (t : τ) : run h g (lift c) t = ev ν C g (rear h c t) := by
  induction c generalizing t with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b t)
  | ask x k ih =>
    rcases x with (x | z) | z
    · exact congrArg (h x t).bind (funext fun r => ih r.1 r.2)
    · rcases z with z | (_ | _ | _) | _ | _ <;> exact ih _ t
    · exact ih _ t
/-- The statement is true on the cells. -/
def HoldsAt (F : X.Front) (V : Vault p) (j : p.Party) : X.Fore → Prop
  | .sums a K s y => y = sums C' (F.at' (some (.attempt a))) (F.points a) a (V.nonces a).x (V.nonces a).mask (keysAt g a) (tableAt g (.blend a K s)) j
  | .keys a y => y = keyPoints C' (F.points a) a (keysAt g a) j
theorem run_sums (F : X.Front) (V : Vault p) (a K s j) (t : τ) : run h g (trueSums C' F V a K s j) t =
    .pure (sums C' (F.at' (some (.attempt a))) (F.points a) a (V.nonces a).x (V.nonces a).mask (keysAt g a) (tableAt g (.blend a K s)) j, t) := by
  rw [trueSums, run_seq, run_keys, PMF.pure_bind, run_seq, run_early, PMF.pure_bind]; rfl
theorem run_holds (F : X.Front) (V : Vault p) (j : p.Party) (c : X.Fore) (t : τ) : run h g (c.holds C' F V j) t = .pure (HoldsAt C' g F V j c, t) := by
  cases c with
  | sums a K s y => rw [Fore.holds, run_map, run_sums, PMF.pure_map]; rfl
  | keys a y => rw [Fore.holds, run_map, run_keys, PMF.pure_map]; rfl

end RobustTables.Ahead.RealGame
