import AllLive.Proof.Plan.Box
import Rime.Proof.Box.CallSets
/-! # Points written in order, and reads of the hash, in the forms of the box of nonces and of Rime's box -/
noncomputable section
namespace AllLive.Proof
open Classical Common Function
open Rime (B Cells)

/-- Writing eight distinct points is Rime's writing with all points kept. -/
theorem put_eq (s : Inner.Cover) {y : Fin 8 → Bytes} (hy : Injective y) (o : Fin 8 → Out) :
    Inner.Cover.put s y o = Rime.Core.Cover.put s y (some <| o ·) fun _ => True := by
  funext x
  unfold Inner.Cover.put Rime.Core.Cover.put
  by_cases h : ∃ j, y j = x
  · have h' : ∃ j, True ∧ y j = x := let ⟨j, e⟩ := h; ⟨j, trivial, e⟩
    rw [dif_pos h, dif_pos h']
    exact congrArg (some ∘ o) (hy (h.choose_spec.trans h'.choose_spec.2.symm))
  · have h' : ¬ ∃ j, True ∧ y j = x := fun ⟨j, _, e⟩ => h ⟨j, e⟩
    rw [dif_neg h, dif_neg h']
theorem puts_eq {K : ℕ} (s : Inner.Cover) {y : Fin K → Fin 8 → Bytes} (hy : ∀ k, Injective (y k)) (o : Fin K → Fin 8 → Out) :
    Inner.Cover.puts s y o = Rime.Core.Cover.puts s y o := by
  unfold Inner.Cover.puts Rime.Core.Cover.puts
  generalize List.finRange K = l
  induction l generalizing s with
  | nil => rfl
  | cons k l ih => simp only [List.foldl_cons]; rw [put_eq s (hy k), ih]
theorem base_eq (g : Option Table) (y : Bytes) : base g y = Rime.Core.base g y := by
  cases g <;> rfl
theorem look_eq (g : Option Table) (s : Inner.Cover) (y : Bytes) : Inner.look (base g) s y = Rime.Core.read g s y := by
  unfold Inner.look Rime.Core.read; rw [base_eq]
theorem points_eq (mu : Dig) (X : Cells) (j : Fin 8) : Inner.points mu X j = Rime.Core.points mu X j := rfl
theorem points_injective' {r : Row} (mu : Dig) (A : Mat) (off : Pad r.bits) (w : Vec 6 Fq) :
    Injective (Inner.points mu (Inner.cellsAt (r := r) A off w)) :=
  Rime.Core.points_injective mu A r.hid _
end AllLive.Proof
