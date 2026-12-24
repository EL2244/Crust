import Quantum.Proof.CloserTop
import Quantum.Witness.MoreBase
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # A witness and one control for Closer

The witness also shows that the conclusion fails at a smaller η. The control is on Wrap.Ok, and no control here shows
that A.Caps is needed. -/
noncomputable section
namespace Quantum.More
open Classical Common
open scoped ENNReal

/-- A reduction that keeps nothing and passes each call on. -/
def bare (Q : Type) : Keeps (Bits Q) (Bits Q) :=
  ⟨Empty, Bits Empty, fun z => z.elim, Unit, fun _ => True, fun _ x => .ask (.inl x) .ret⟩
def pass (Q : Type) : Wrap (bare Q) Unit Bool Bool :=
  ⟨Unit, .ret ((), ()), fun x s => .ask (.inl x) fun r => .ret (r, s), fun a _ => .ret a, id⟩
/-- The adversary reads a bit in a layer and reports a 1 with chance 1/2. The program beside it reports the bit. The
hypotheses of Closer hold at η = 1/2, so its conclusion holds there, and the conclusion fails at 1/4. -/
def CloserTight : Prop := let A := reads (one ()) (1 / 2); let p := fun _ : Unit => (Prog.ask () .ret : Prog Unit (Bits _) Bool)
  (pass Unit).Ok all all 1 ∧ A.Caps all 1 1 1 0 ∧ (∀ i, Nearby (1 / 2) (A.shadow i) (p i)) ∧
  Nearby (1 / 2) ((pass Unit).run p) (aside (bare Unit).ν ((A.wrap (pass Unit)).shadow ())) ∧
  ¬ Nearby (1 / 4) ((pass Unit).run p) (aside (bare Unit).ν ((A.wrap (pass Unit)).shadow ()))
/-- A reduction whose host notes in its state that true was called, and shows the note. -/
def noter : Keeps (Bits Bool) (Bits Empty) := ⟨Empty, Bits Empty, fun z => z.elim, Bool, fun _ => True, fun s _ => .ret s⟩
def notes : Wrap noter Unit Bool Bool := ⟨Bool, .ret ((), false), fun x s => .ret (s, x || s), fun a _ => .ret a, id⟩
/-- Without Wrap.Ok the conclusion fails, though the program is the shadow itself. -/
def CloserNeedsOk : Prop := noted.Caps id 1 1 1 0 ∧ (∀ i, Nearby 0 (noted.shadow i) (noted.shadow i)) ∧
  (∀ a k, ¬ notes.Ok id a k) ∧ ¬ Nearby (1 / 2) (notes.run noted.shadow) (aside noter.ν ((noted.wrap notes).shadow ()))

theorem half : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
theorem pass_run {Q : Type} (c : Unit → Prog Q (Bits Q) Bool) : (pass Q).run c = c () := by
  have key (p : Prog Q (Bits Q) Bool) (T) : Prod.fst <$> ((p.serve (pass Q).host ()).bind fun r => (pass Q).last r.1 r.2).serve
      (keeps (bare Q).ν) T = p := by
    induction p with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  exact key _ _
theorem pass_ok {Q : Type} : (pass Q).Ok all all 1 := fun _ _ _ => ⟨rfl, rfl, one_pos, fun _ => trivial⟩
theorem toss_law {σ : Type} (g : (x : Unit) → σ → PMF (Bits Unit x × σ)) (s : σ) (E : Set (Bool × σ)) :
    ((lawWith g (last (1 / 2) half (bit true)) s).toOuterMeasure E).toReal =
      (if (false, s) ∈ E then 1 / 2 else 0) + if (true, s) ∈ E then 1 / 2 else 0 := by
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [last, bit, lawWith, if_true, ne_eq, one_ne_zero, not_false_eq_true, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_pure_apply, tsum_fintype, Fin.sum_univ_two, toss, PMF.ofFintype_apply, e, ite_self]
  by_cases a : (false, s) ∈ E <;> by_cases b : (true, s) ∈ E <;> simp [a, b, ENNReal.toReal_add]
theorem near_last (r : Bool) : Nearby (1 / 2) (last (1 / 2) half (bit r) : Prog Unit (Bits _) Bool) (.ret r) := fun σ g s E => by
  cases r
  · simp [last, bit, lawWith]
  · rw [toss_law]
    by_cases a : (false, s) ∈ E <;> by_cases b : (true, s) ∈ E <;> simp [lawWith, PMF.toOuterMeasure_pure_apply, a, b] <;>
      norm_num [abs_le]
theorem closerTight : CloserTight := by
  have caps : (reads (one ()) (1 / 2)).Caps all 1 1 1 0 := reads_meets half (plain_one _ rfl)
  have near : Nearby (1 / 2) ((reads (one ()) (1 / 2)).shadow ()) (.ask () .ret) := by
    rw [reads_shadow _ half]
    exact Nearby.after (call ()) near_last
  refine ⟨pass_ok, caps, fun _ => near, closer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pass_ok caps fun _ => near, fun h => ?_⟩
  have h' := h.same_right (fun σ g s => ((same_of_alike (wrap_alike (pass Unit) _ caps
    (fun _ => stays_plain pass_ok.pointwise) fun _ => .refl _)) σ g s).symm)
  rw [pass_run, pass_run, reads_shadow _ half] at h'
  have := h' Unit (fun _ _ => .pure (true, ())) () {(true, ())}
  have e : lawWith (fun _ _ => PMF.pure (true, ())) ((one ()).bind (last (1 / 2) half)) () =
      lawWith (fun _ _ => PMF.pure (true, ())) (last (1 / 2) half (bit true) : Prog Unit (Bits _) Bool) () := PMF.pure_bind ..
  rw [e, toss_law] at this
  simp [lawWith] at this
  norm_num [abs_le] at this
theorem closerNeedsOk : CloserNeedsOk := by
  refine ⟨⟨mass_point _, fun _ => ⟨fun _ => plain_one _ rfl, (Finset.card_fin 1).le, le_rfl, le_rfl, fun _ => trivial⟩⟩,
    fun _ => .refl _, fun a k h => ?_, fun h => ?_⟩
  · cases (h false true rfl).1
  · have l : notes.run noted.shadow = .ret true :=
      (congrArg notes.run (funext fun _ => layer_unit _ _ _ _)).trans rfl
    have r : aside noter.ν ((noted.wrap notes).shadow ()) = .ret false :=
      (congrArg (aside noter.ν) (layer_unit _ _ _ _)).trans rfl
    rw [l, r] at h
    have := h Unit (fun x => x.elim) () {(true, ())}
    simp [lawWith] at this
    norm_num at this
theorem closer_witnesses : CloserTight ∧ CloserNeedsOk := ⟨closerTight, closerNeedsOk⟩
end Quantum.More
