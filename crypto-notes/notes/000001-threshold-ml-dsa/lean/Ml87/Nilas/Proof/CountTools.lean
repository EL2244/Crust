import Ml87.Nilas.Proof.CountPlan
-- A copy of `Nilas.Proof.CountTools` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The one-signer game with the slots that count, beside the game without them -/
noncomputable section
namespace ShortLived.Answered
open Common Common.Ladder ShortLived Classical Function
variable {S : Signer} (a : Rho × Mat) {α β : Type}
/-- The signer that draws its share at the key's request, with the slots that count. -/
def lateStep (x : Move S.X S.Off) (t : State S × Finset ℕ) : Prg (x.Reply × State S × Finset ℕ) :=
  (fun r => (r.1, r.2, counted S x t.1.sessions t.2)) <$> ShortLived.lateStep S a x t.1
theorem serve_late (A : Prog (Move S.X S.Off) Move.Reply α) {st : State S} (D) (ht : st.t ≠ none) :
    A.serve (lateStep a) (st, D) = A.serve (step S a) (st, D) := by
  induction A generalizing st D with
  | ret x => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b D ht)
  | ask x k ih =>
    have e : lateStep a x (st, D) = step S a x (st, D) := by
      unfold lateStep step
      exact congrArg _ (by cases x <;> first | rfl | exact if_neg ht)
    rw [Prog.serve, Prog.serve, e]
    refine bind_congr_leaves (P := fun y => y.2.1.t ≠ none) (Leaves.map _ (step_keeps_some a x ht)) fun y hy => ?_
    exact ih y.1 y.2.2 hy
theorem counted_none (x : Move S.X S.Off) (D) : counted S x (fun _ => none) D = D := by
  cases x <;> first | rfl | exact if_pos rfl
theorem late_same (A : Prog (Move S.X S.Off) Move.Reply α) (r : ZMod 512) (s₀ : Pair) (D : Finset ℕ)
    (last : α → Option (Vec 8 Fq) → (ℕ → Option Session) → Finset ℕ → Prg β) :
    Same (sample S.share >>= fun s => A.serve (step S a) (⟨s, none, r, fun _ => none⟩, D) >>= fun y =>
        last y.1 y.2.1.t y.2.1.sessions y.2.2)
      (A.serve (lateStep a) (⟨s₀, none, r, fun _ => none⟩, D) >>= fun y => last y.1 y.2.1.t y.2.1.sessions y.2.2) := by
  induction A with
  | ret x => exact Same.sample_const S.share (last x none (fun _ => none) D)
  | draw l k ih =>
    exact (Same.sample_comm S.share (sample l) fun s b => (k b).serve (step S a) (⟨s, none, r, fun _ => none⟩, D) >>= fun y =>
      last y.1 y.2.1.t y.2.1.sessions y.2.2).trans (Same.right (sample l) ih)
  | ask x k ih =>
    by_cases hx : ∃ r o, x = .key r o
    · obtain ⟨r', o, rfl⟩ := hx
      refine Same.right (sample S.share) fun s => .of_eq (congrArg (· >>= _) ?_)
      exact (serve_late a (k _) D (Option.some_ne_none _)).symm
    · have hx' : ∀ r o, x ≠ .key r o := fun r o c => hx ⟨r, o, c⟩
      obtain ⟨q, e⟩ := step_early a hx' r
      have e' : ShortLived.lateStep S a x ⟨s₀, none, r, fun _ => none⟩ = ShortLived.step S a x ⟨s₀, none, r, fun _ => none⟩ := by
        cases x <;> first | rfl | exact absurd rfl (hx' _ _)
      simp only [Prog.serve, ← bind_def, lateStep, step, e', e, counted_none, _root_.map_bind, map_pure]
      simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
      exact (Same.sample_comm S.share q fun s y => (k y).serve (step S a) (⟨s, none, r, fun _ => none⟩, D) >>= fun y =>
        last y.1 y.2.1.t y.2.1.sessions y.2.2).trans (Same.right q ih)
/-- A session stays. -/
theorem late_keeps (x : Move S.X S.Off) (st : State S) :
    Leaves (fun y => ∀ k e, st.sessions k = some e → y.2.sessions k = some e) (ShortLived.lateStep S a x st) := by
  cases x with
  | hash x => exact fun _ _ _ h => h
  | key r o =>
    rw [ShortLived.lateStep]; split_ifs
    · refine leaves_then _ fun s => ?_
      rw [ShortLived.step]; split <;> exact fun _ _ h => h
    · rw [ShortLived.step]; split <;> exact fun _ _ h => h
  | «open» k msg g o =>
    show Leaves _ (ShortLived.step S a (.open k msg g o) st)
    rw [ShortLived.step]; split
    next hk =>
      split_ifs
      · refine leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ j e h => ?_
        exact (update_of_ne (fun c : j = k => by rw [c, hk] at h; cases h) ..).trans h
      · exact fun _ _ h => h
    · exact fun _ _ h => h
  | answer k =>
    show Leaves _ (ShortLived.step S a (.answer k) st)
    rw [ShortLived.step]; split <;> [split_ifs; skip] <;> exact fun _ _ h => h
theorem late_answer (k : ℕ) (st : State S) : ∃ z, ShortLived.lateStep S a (.answer k) st = pure (z, st) := by
  show ∃ z, ShortLived.step S a (.answer k) st = _
  rw [ShortLived.step]; split <;> [split_ifs; skip] <;> exact ⟨_, rfl⟩
end ShortLived.Answered

namespace Nilas.Count
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps Nilas.Leak
open scoped ENNReal
variable (P : Params) {I : SigScheme Bytes fun _ => Out}
abbrev CoreN := CoreState P × Finset ℕ
def coreStepN (x : ShortLived.Move (Pad P.b) (Mat × Pad P.b)) (t : CoreN P) : Prg (x.Reply × CoreN P) :=
  (fun r => (r.1, r.2, Answered.counted (signer P) x t.1.2.sessions t.2)) <$> coreStep P x t.1
def coreFirstN : Prg ((Rho × Mat) × CoreN P) := (fun y => (y.1, y.2, ∅)) <$> coreFirst P
def coreLastN (out : Bytes × List Sig) (t : CoreN P) : Prg Bool :=
  (fun p : Prop => decide p) <$> winsWith (signer P) call t.1.1 out t.1.2.t (Answered.within t.2 t.1.2.sessions)
variable {P}
theorem serve_coreN {α : Type} (a : Rho × Mat) (A : Prog (ShortLived.Move (Pad P.b) (Mat × Pad P.b)) ShortLived.Move.Reply α)
    (st : ShortLived.State (signer P)) (D) : A.serve (coreStepN P) ((a, st), D) =
      (fun r => (r.1, (a, r.2.1), r.2.2)) <$> A.serve (Answered.lateStep (S := signer P) a) (st, D) := by
  induction A generalizing st D with
  | ret x => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b st D)
  | ask x k ih =>
    simp only [Prog.serve, ← Ladder.bind_def, coreStepN, coreStep, Answered.lateStep, Functor.map_map, _root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1 r.2 _)
theorem core_chanceN (𝒜 : ShortLived.Adversary (signer P)) : Answered.chance (signer P) 𝒜 =
    (Game.on (fun _ => unif Out) (coreFirstN P) (coreStepN P) (coreLastN P)).chance 𝒜 := by
  have e := (Ladder.rom_pr _).symm.trans ((Ladder.Same.pr (Ladder.Same.right (sample (unif (Rho × Mat))) fun a =>
    Answered.late_same (S := signer P) a (𝒜 a) 0 0 ∅ fun out t ss D =>
      winsWith (signer P) call a out t (Answered.within D ss)) World.rom.env).trans (Ladder.rom_pr _))
  refine e.trans ?_
  rw [chance_on, Pr, Ladder.law_eq_lazy, ← lazy_decide]
  refine congrArg (fun p => (lazy (fun _ => unif Out) p (fun _ => none) true).toReal) ?_
  unfold play coreFirstN coreFirst
  simp only [_root_.map_bind, map_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine congrArg (sample (unif (Rho × Mat)) >>= ·) (funext fun a => ?_)
  exact ((congrArg (· >>= fun r => coreLastN P r.1 r.2) (serve_coreN a (𝒜 a) ⟨0, none, 0, fun _ => none⟩ ∅)).trans
    (bind_map_left ..)).symm

variable (g : Table P I) {α β : Type}
def rightN (p : Low P I α) (t : CoreN P) : PMF (α × CoreN P) :=
  fixed (seenRight g) (p.serve (under Priv.Ans (coreStepN P)) t)
theorem rightN_bind (p : Low P I α) (f : α → Low P I β) (t) :
    rightN g (p >>= f) t = (rightN g p t).bind fun y => rightN g (f y.1) y.2 :=
  (congrArg (fixed _) (Law.serve_bind p f t)).trans (fixed_bind ..)
theorem rightN_core (x) (t : CoreN P) : rightN g (core P I x) t =
    (right' g (core P I x) t.1).map fun y => (y.1, y.2, Answered.counted (signer P) x t.1.2.sessions t.2) := by
  rw [right_core, ← fixed_map]
  exact (congrArg (fixed _) (bind_pure _)).trans (fixed_second ..)
/-- Code that asks for no response leaves the slots that count. -/
theorem rightN_quiet {p : Low P I α} (h : p.Calls (asksAnswer P I) 0) (t : CoreState P) (D) :
    rightN g p (t, D) = (right' g p t).map fun y => (y.1, y.2, D) := by
  induction p generalizing t with
  | ret a => exact (PMF.pure_map (fun y : α × CoreState P => (y.1, y.2, D)) (a, t)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b (h b) t)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rcases x with x | z
    · have e : Answered.counted (signer P) x t.2.sessions D = D := by
        cases x <;> first | rfl | exact absurd h.1 (by simp [asksAnswer])
      refine (rightN_bind g (core P I x) k _).trans (Eq.trans ?_ (congrArg (PMF.map _) (Plan.right_bind g (core P I x) k t)).symm)
      rw [rightN_core, PMF.bind_map, PMF.map_bind, e]
      exact congrArg _ (funext fun y => ih y.1 (Prog.Calls.mono (h.2 y.1) (Nat.sub_le ..)) y.2)
    · exact ih _ (Prog.Calls.mono (h.2 _) (Nat.sub_le ..)) t
theorem right_leaves {X : α → Prop} {p : Low P I α} (h : Leaves X p) (t) : ∀ y ∈ (right' g p t).support, X y.1 :=
  Plan.leaves_fixed _ (Plan.leaves_out h _ _)
theorem right_keeps (p : Low P I α) (t : CoreState P) :
    ∀ y ∈ (right' g p t).support, ∀ k e, t.2.sessions k = some e → y.2.2.sessions k = some e := by
  induction p generalizing t with
  | ret a => intro y hy; rw [show right' g (.ret a) t = .pure (a, t) from rfl, PMF.mem_support_pure_iff] at hy; exact hy ▸ fun _ _ h => h
  | draw q k ih =>
    intro y hy
    obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hy
    exact ih x t y hx
  | ask x k ih =>
    intro y hy
    rcases x with x | z
    · obtain ⟨w, hw, hy⟩ := (PMF.mem_support_bind_iff ..).1 ((Plan.right_bind g (core P I x) k t) ▸ hy :)
      rw [right_core] at hw
      have := Plan.leaves_fixed _ (X := fun y => ∀ k e, t.2.sessions k = some e → y.2.2.sessions k = some e)
        (p := coreStep P x t) (Leaves.map _ (Answered.late_keeps t.1 x t.2)) w hw
      exact fun j e h => ih w.1 w.2 y hy j e (this j e h)
    · exact ih _ t y hy
theorem quiet_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {c : Q' → Bool} {f : (x : Q) → Prog Q' R' (R x)}
    (h : ∀ x, (f x).Calls c 0) (p : Prog Q R α) : (p.via f).Calls c 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact Prog.Calls.bind_le (a := 0) (b := 0) (h x) ih le_rfl
/-- A relation that follows on the supports may be added, with a part of the right side's state that the relation reads. -/
theorem tracks_lift {α β γ : Type} {M : α → β → Prop} {M' : α → γ → Prop} {bad : α → Prop} {p : PMF α} {p' : PMF β}
    (h : Tracks M bad p p') (f : β → γ) (k : ∀ y ∈ p.support, ¬ bad y → ∀ y' ∈ p'.support, M y y' → M' y (f y')) :
    Tracks M' bad p (p'.map f) := fun F F' z H => by
  have := h (fun y => if y ∈ p.support then F y else 0) (fun y' => if y' ∈ p'.support then F' (f y') else ⊤)
    (fun y b => by simp only [z y b, ite_self]) fun y y' m => by
      split_ifs with c c'
      · by_cases b : bad y
        · rw [z y b]; exact zero_le
        · exact H _ _ (k y c b y' c' m)
      · exact le_top
      · exact zero_le
      · exact zero_le
  refine ((avg_le_avg fun y hy => (if_pos hy).ge).trans this).trans ((avg_le_avg fun y hy => (if_pos hy).le).trans ?_)
  exact (Hop.avg_map ..).ge
end Nilas.Count
