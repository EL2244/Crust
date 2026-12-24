import MoulinTables.Proof.Engine.Digest.Plan
import MoulinTables.Witness.Engine.LayerControls

/-! # Controls for streams on digests

The step from digests to labels is shown on a small family with two labels, one use, bits as streams and digests from a type of one element. -/
noncomputable section
namespace MoulinTables.Digest.Controls
open Common Finset Function Classical Scheme Layer.Controls
open scoped ENNReal

/-- The label `b` has the forest of one tree with the tag `b`. -/
@[reducible] def small : Scheme where
  A := Bool
  V _ := Bool
  ν _ := unif Bool
  Tag := Bool
  U := Unit
  D := Unit
  Val _ := Bool
  μ _ := unif Bool
  Z _ := Bool
  wood _ b := .one b
  Good _ _ := True
  place _ b := b
  read _ _ := id
theorem small_ok : small.Ok where
  small _ := inferInstance
  small' _ := inferInstance
  one _ _ _ _ _ e := by cases e; rfl
  apart := by rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl
  law _ _ := PMF.map_id _
abbrev ask (c : small.Call) : small.Code (small.Ans c) := call (R := small.Ans) c
theorem digest (t : Bool) (T : Tab small.Below) (k : Unit → small.Low Prop) {μ : PMF Prop}
    (h : ∀ T' : Tab small.Below, (∀ ds, T' (.inr (.inr (), ds)) = T (.inr (.inr (), ds))) → lazy small.laws (k ()) T' = μ) :
    lazy small.laws (.ask (.inr (.inl t, [])) k) T = μ := by
  rcases e : T (.inr (.inl t, [])) with _ | v
  · exact (lazy_new e).trans ((congrArg _ (funext fun v => h _ fun ds => away _ (by simp))).trans (PMF.bind_const ..))
  · exact (lazy_old e).trans (h T fun _ => rfl)

/-- Asks for the streams under both labels, and compares them. -/
def compare : small.Code Prop := do
  let a : Bool ← ask (.inr (.inl ⟨(), false⟩)); let b : Bool ← ask (.inr (.inl ⟨(), true⟩)); pure (a = b)
/-- **Digests that meet break the step.** With one digest, two labels share their stream on digests, and have equal streams half the time at their places. -/
theorem met : small.Ok ∧ compare.Calls small.stray 0 ∧ compare.Spent small.weight 2 ∧ lazy small.laws (compare.via small.real) (fun _ => none) True = 1 ∧
    lazy small.laws (Prod.fst <$> compare.serve small.ideal fun _ => none) (fun _ => none) True = 1 / 2 := by
  refine ⟨small_ok, ⟨by simp [stray], fun _ => ⟨by simp [stray], fun _ => trivial⟩⟩, ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩, ?_, ?_⟩
  · refine won (digest false _ _ fun T h => (lazy_new (h _)).trans (sure _ fun a => digest true _ _ fun T' h' => ?_))
    exact (lazy_old (v := a) ((h' _).trans (here _))).trans (congrArg PMF.pure (eq_self a))
  · refine halved ((lazy_new rfl).trans (congrArg (unif Bool).bind (funext fun a => ?_)))
    exact lazy_new (away _ (by simp))

/-- Asks for the stream under one label, and compares it with the stream on the one digest, which it has not asked for. -/
def guess : small.Code Prop := do
  let a : Bool ← ask (.inr (.inl ⟨(), false⟩)); let b : Bool ← ask (.inl (.inr (.inr (), [()]))); pure (a = b)
/-- **A digest that is guessed breaks the step.** The call on a digest that was never given finds the stream of the label on digests, and a stream of its own beside the places. -/
theorem guessed : small.Ok ∧ guess.Calls small.stray 0 ∧ guess.Spent small.weight 2 ∧ lazy small.laws (guess.via small.real) (fun _ => none) True = 1 ∧
    lazy small.laws (Prod.fst <$> guess.serve small.ideal fun _ => none) (fun _ => none) True = 1 / 2 := by
  refine ⟨small_ok, ⟨by simp [stray], fun _ => ⟨by simp [stray], fun _ => trivial⟩⟩, ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩, ?_, ?_⟩
  · refine won (digest false _ _ fun T h => (lazy_new (h _)).trans (sure _ fun a => ?_))
    exact (lazy_old (v := a) (here _)).trans (congrArg PMF.pure (eq_self a))
  · refine halved ((lazy_new rfl).trans (congrArg (unif Bool).bind (funext fun a => ?_)))
    have e : small.label () (Forest.Seen.read (fun _ => none) [()]) = none := dif_neg fun ⟨_, _, h⟩ => by cases h
    show lazy small.laws (Prod.fst <$> (small.ideal (.inl (.inr (.inr (), [()]))) (fun _ => none) >>= fun r => pure (a = r.1, r.2))) _ = _
    rw [ideal, e]
    exact lazy_new (away _ (by simp))

end MoulinTables.Digest.Controls
