import Refine.Nunatak.Proof.RelationsWord
/-! # One product relation, written at one word -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Nunatak _root_.Nunatak.Adder nunatak
open nunatak.adder (Side Planes Shares)
open Classical

variable {rels : ℕ → List (List Bit × Bit)} {F R words : ℕ}
theorem product_relation_in {P₀ P : nunatak.adder.Part} {w : ℕ} {dF dL : ℕ → Prop}
    (h : InWord rels F R words P₀ w dF dL P) (hw : w < words) (r wu : Usize) (ew : wu.val = w) (y z x : U64) (v : Bool)
    (hr : 2 * r.val + 1 < F) (hF : F ≤ 128) (hR : r.val < R) (Y Z X : ℕ → Bit) (hy : ∀ t < 64, bit y.val t = Y t)
    (hz : ∀ t < 64, bit z.val t = Z t) (hx : ∀ t < 64, bit x.val t = X t)
    (hrel : ∀ t < 64, tgtF rels (64 * w + t) (2 * r.val) = (if v then Z t else Y t) ∧
      tgtF rels (64 * w + t) (2 * r.val + 1) = (if v then Y t else Z t) ∧ tgtL rels (64 * w + t) r.val = X t + Y t * Z t) :
    adder.product_relation P r wu y z x v ⦃ Q => InWord rels F R words P₀ w
      (fun s => dF s ∨ s = 2 * r.val ∨ s = 2 * r.val + 1) (fun j => dL j ∨ j = r.val) Q ⦄ := by
  unfold adder.product_relation
  have big := usize_big
  have k1 : 2 * r.val ≤ Usize.max := by omega
  have k2 : 2 * r.val + 1 ≤ Usize.max := by omega
  split
  · rename_i hv
    step as ⟨i, ei⟩
    step with h.setF hw i z (by omega) (fun t ht => by rw [hz t ht, ei, (hrel t ht).1, if_pos hv]) wu ew as ⟨Q1, q1⟩
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step with q1.setF hw i2 y (by omega) (fun t ht => by rw [hy t ht, ei2, ei1, (hrel t ht).2.1, if_pos hv]) wu ew as ⟨Q2, q2⟩
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step with q2.setL hw r b hR (fun t ht => by
      rw [eb, bit_xor, ea, bit_and, hx t ht, hy t ht, hz t ht, (hrel t ht).2.2]) wu ew as ⟨Q3, q3⟩
    refine q3.mono (fun s => ?_) (fun j => Iff.rfl)
    simp only [ei, ei2, ei1]; tauto
  · rename_i hv
    step as ⟨i, ei⟩
    step with h.setF hw i y (by omega) (fun t ht => by rw [hy t ht, ei, (hrel t ht).1, if_neg hv]) wu ew as ⟨Q1, q1⟩
    step as ⟨i1, ei1⟩
    step as ⟨i2, ei2⟩
    step with q1.setF hw i2 z (by omega) (fun t ht => by rw [hz t ht, ei2, ei1, (hrel t ht).2.1, if_neg hv]) wu ew as ⟨Q2, q2⟩
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step with q2.setL hw r b hR (fun t ht => by
      rw [eb, bit_xor, ea, bit_and, hx t ht, hy t ht, hz t ht, (hrel t ht).2.2]) wu ew as ⟨Q3, q3⟩
    refine q3.mono (fun s => ?_) (fun j => Iff.rfl)
    simp only [ei, ei2, ei1]; tauto

end Refine.Nunatak
