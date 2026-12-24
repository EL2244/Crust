import Rime.OpenForm.Witness.Idle
/-! # The exact right side can be small at counted gains -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Common Rime.Bound Num
/-- At each line with T < N, in some world that meets the premises at one counted run and five in all, both exact right
sides are at most 2^-116 for an adversary that makes no call and no move, at the gains of 2^128 classical calls and 2^93 messages. No witness evaluates them at quantum gains. -/
def IdleExact : Prop := ∀ ℓ ∈ lines, ℓ.t < ℓ.n → ∀ (C : Finset (Fin ℓ.n)) (h : Fin ℓ.n), #C < ℓ.t → h ∉ C →
  ∃ (W : World ℓ.n) (U : _) (i : _) (w : _) (k : Model.Counts) (y : Choice) (A : Adversary w), (W.C = C ∧ W.h = h) ∧
    (W.qG = 1 ∧ k.qG = 1 ∧ W.qRun = 5 ∧ k.qRun = 5) ∧ (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) ∧ Sends Sum.isLeft A q) ∧
    Premises (W := W) U i w k ∧ y.Ok ∧ ∀ c, atFewest U i y c A (.counted (2 ^ 128)) (2 ^ 93) ≤ 1 / 2 ^ 116 ∧
      atParty U i y c A (.counted (2 ^ 128)) (2 ^ 93) ≤ 1 / 2 ^ 116
theorem idleExact : IdleExact := fun ℓ hℓ lt C h few hh => by
  obtain ⟨W, U, i, w, k, ⟨rfl, e⟩, r, p, cap, A, idle, s, -⟩ := idleBound.1 ℓ hℓ lt C h few hh
  have hQ : Num.size ℓ (2 ^ 128) (2 ^ 93) ≤ 2 ^ 256 := by
    have := (entry ℓ hℓ).1.t.2; unfold Num.size; omega
  refine ⟨W, U, i, w, k, Model.Closed.ch, A, ⟨rfl, e⟩, r, idle, p, ⟨by norm_num [Model.Closed.ch], by norm_num [Model.Closed.ch],
    by norm_num [Model.Closed.ch], by norm_num [Model.Closed.ch]⟩, fun c => ⟨?_, ?_⟩⟩
  · exact (sum_le_sum fun h _ => line_le (W := counting W h) c U i hℓ ⟨cap.1, cap.2, cap.3, cap.4⟩ few hQ _).trans (s c).1
  · exact ((line_le c U i hℓ cap few hQ A).trans (s c).2).trans (by norm_num)
end Rime.Tie.OpenTie.Outer
