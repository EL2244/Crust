import Pingo.Game.Inner.Responses.Respond
import Pingo.Game.Inner.Kernel
import Pingo.Game.Inner.Resample

/-! # Pingo: the hop from stage 9 to stage 10

Responses are uniform, and the locks of a released view are uniform apart from the one that the sum of the values sets. Stage 10
leaves the masks of honest pairs and the locks undrawn, and `Resp.dress` draws them given what was shown. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common
open Coin (rows)
open scoped ENNReal
namespace Resp
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s : St Γ}

theorem fits (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (g : Good C l s) {x : Inner Γ} (h : l.Allows C s.tapes s.pick x) :
    Fits C key part l s x := by
  by_cases o : Other x
  · exact fits_other g h o
  cases x <;> try exact (o trivial).elim
  exacts [fits_part r few g h, fits_respond h r few g, fits_try r few g h]
theorem step (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (x : Bytes ⊕ Inner Γ) (w : Whole Γ) (g : Good C w.1.1 w.1.2.2)
    (F : Reply Γ x × Whole Γ → ℝ≥0∞) :
    mean ((unif (Pairs Γ)).map (dress C w)) (fun s => mean (hostAt 9 C key part x s) F) =
      mean (hostAt 10 C key part x w) fun r => mean ((unif (Pairs Γ)).map (dress C r.2)) fun s => F (r.1, s) := by
  obtain ⟨⟨l, f, s⟩, t⟩ := w
  simp only [mean_map]
  rcases x with y | x
  · rw [mean_hostAt_hash]
    have k (m : Pairs Γ) : mean (hostAt 9 C key part (.inl y) (dress C ((l, f, s), t) m)) F =
        mean (fipsRo y t) fun r => F (r.1, dress C ((l, f, s), r.2) m) := by rw [mean_hostAt_hash]; simp only [dress]
    simp only [k]
    rw [mean_comm]
  by_cases h : l.Allows C s.tapes s.pick x
  · rw [mean_hostAt_allowed h]
    exact (mean_congr _ fun m _ => mean_hostAt_allowed (s := suit C l s m) h F).trans
      (fits r few g h t fun r => F (r.1.1, (⟨x, r.1.1⟩ :: l, f, r.1.2), r.2))
  · rw [mean_hostAt_refused h]
    exact mean_congr _ fun m _ => mean_hostAt_refused (s := suit C l s m) h F
theorem dress_first (T E H M) : dress C (first (Γ := Γ) T E H) M = first T E (remask H M) := rfl
theorem good_first (T E H) : Good C (first (Γ := Γ) T E H).1.1 (first T E H).1.2.2 :=
  ⟨.nil, fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩

theorem responsesAt : StepAt 9 fun _ _ => 0 := fun Γ C key part D N g a c => by
  rw [ENNReal.ofReal_zero, add_zero]
  refine mean_mono _ fun T _ => mean_mono _ fun E _ => ?_
  rw [mean_lens masks remask masks_remask remask_masks remask_remask fun _ H =>
    mean (lawWith (hostAt 9 C key part) D (first T E H)) (verdict 9 key), mean_comm]
  refine mean_mono _ fun H _ => ?_
  have := run_kernel (h := hostAt 9 C key part) (h' := hostAt 10 C key part) (fun w => (unif (Pairs Γ)).map (dress C w))
    (Inv := fun w => Good C w.1.1 w.1.2.2) (o := guesses) (δ := 0) (φ := verdict 9 key) (φ' := verdict 10 key)
    (hostAt_keeps (I := Good C) fun _ _ _ _ => Good.step) (fun x w g F _ => (step a.row a.few x w g F).le.trans le_self_add)
    (verdict_le 9 key) (fun z w _ => by
      rw [mean_map]
      refine mean_le _ fun m _ => le_of_eq ?_
      simp only [verdict, Nat.reduceLeDiff]; rfl) c.1 (good_first T E H)
  simpa only [mean_map, dress_first, mul_zero, add_zero] using this
end Resp

theorem responses : Responses := Step.of_at (fun _ _ => le_rfl) Resp.responsesAt
end Pingo.Game
