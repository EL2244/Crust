import Nunatak.Engine.Proof.Facts.Claims
/-! # A signer's halves in the exchange are the adder's bits -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

theorem shareAt_bridge (S : Nunatak.Adder.Shape) (L : Local S.n) (r e m t : ℕ → Bit) :
    ∀ p : ℕ, (∀ q < p, S.w ≤ q → e q = m q + t q ∧ m q = halfAt S L r e q) →
      Engine.shareAt S L r e p = Engine.Adder.shareAt S L r t p := by
  intro p
  induction p with
  | zero => intro _; simp [Engine.shareAt, Engine.Adder.shareAt, Engine.Adder.start]
  | succ p ih =>
    intro H
    have ih' := ih (fun q hq hw => H q (by omega) hw)
    by_cases hw : p + 1 ≤ S.w
    · simp [Engine.shareAt, Engine.Adder.shareAt, Engine.Adder.start, hw]
    · have hwp : S.w ≤ p := by omega
      obtain ⟨he, hm⟩ := H p (by omega) hwp
      have hm' : m p = Engine.Adder.send S L r p (Engine.Adder.shareAt S L r t p) := by
        rw [hm, halfAt, ih']; rfl
      simp only [Engine.shareAt, Engine.Adder.shareAt, hw, if_false, Engine.Adder.move, he, hm', ih']

theorem bridge : Bridge := by
  refine ⟨fun S L r e m t p H => ?_, fun S e hbn => ?_⟩
  · have h := shareAt_bridge S L r e m t p H
    refine ⟨h, ?_⟩
    rw [halfAt, h]; rfl
  · unfold outputOf Engine.Adder.outValue
    obtain ⟨k, hk⟩ : ∃ k, S.n = S.b + k := ⟨S.n - S.b, by omega⟩
    rw [hk, Finset.sum_range_add, show S.b + k - S.b = k by omega]
    have h0 : ∑ x ∈ range S.b, (if S.b ≤ x then (e x).val * 2 ^ (x - S.b) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp at hx; simp [show ¬ S.b ≤ x by omega]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
end Nunatak.Engine.Facts
