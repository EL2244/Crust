import Gyre.Circuit.Witness.Tapes
import Gyre.Online.Witness.Play
/-! # An accepted attempt whose high bits are zero -/
noncomputable section
namespace Refine.Gyre.Witness
open Common _root_.Gyre _root_.Gyre.Circuit

/-- Under every hash, matrix and key some tape gives a signature on the commitment to zero high bits. -/
theorem signs_zero (H : Bytes → Out) (A : Mat) (k : KeyDraw) (mu : Bytes) : ∃ (τ : Tape Fq) (r : Ready Fq) (σ : Sig),
    (prepare A τ).run.2 = some r ∧ (finish H A (image A k.key) (modq k.key.1) r mu).run.2 = some σ ∧
    σ.ct = take 48 (H (mu ++ w1Encode 0)) := by
  obtain ⟨d, hd⟩ := Circuit.Witness.every_draw A
  let δ : Draw := (Online.wide 0, fun _ => 288, fun _ => 9, 0)
  have m : δ.masks = (0, 0) := Prod.ext (funext fun _ => by show (-288 : ℤ) + ((288 : Fin 576).val : ℤ) = 0; decide)
    (funext fun _ => by show (-9 : ℤ) + ((9 : Fin 18).val : ℤ) = 0; decide)
  obtain ⟨x, σ, h⟩ := Online.zero_accepted H A (size_key k) d mu
  obtain ⟨τ, h1, -⟩ := hd δ
  have e : outcome H A k.key d mu δ = Online.tryOut H A k.key d mu (0, 0) (Online.wide 0) 0 := by unfold outcome; rw [m]; rfl
  refine ⟨τ, _, σ, h1, by rw [finish_run, e, h], ?_⟩
  have w := (Online.low_chosen (A := A) (d := d) (W := 0) (m' := 0) (y := 0) (by simp)
    (fun k => by simp [Mat.app, ringMul, modq]) (by simp) (Online.bounds 0 (size_key k) (image A k.key))).1
  unfold Online.tryOut at h
  dsimp only at h
  split_ifs at h
  · obtain rfl := Option.some.inj (Prod.ext_iff.1 h).2
    exact congrArg (Online.ctOf H mu) w
  · cases (Prod.ext_iff.1 h).2
end Refine.Gyre.Witness
