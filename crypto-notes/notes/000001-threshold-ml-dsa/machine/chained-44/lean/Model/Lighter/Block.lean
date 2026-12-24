import Model.Lighter.Assemble
import Model.Lighter.Bridge
import Model.Lighter.PoMain
import Model.Lighter.TeFin
import Model.Lighter.TeTailK
import Model.Lighter.TeTE
import Model.Lighter.TeMgfN
/-! The bound for one block. -/
namespace Lighter
open Sig Sig.Real Lean.Grind in
attribute [local instance] Semiring.natCast Ring.intCast in
theorem block_of {R : Row} {C : Num} {p0 : Rat} (h : R.Ok) (hw : R.Wide (1 + 3 / 2 ^ 83)) (hC : C.Fits) (hc : C.Cuts)
    (hP : Nonempty (R.Poly1 C) ∧ Nonempty (R.Poly2 C)) (hT : R.Tested C p0) (e : Nat) (he : e ≤ 4096) {δ ρ : Rat}
    (hδ : (1 + 1 / 2 ^ 76) * C.del + 1 / 2 ^ 380 ≤ δ) (hρ : (1 + ((e : Rat) + 2) / 2 ^ 76) * C.rho e ≤ ρ) : R.Block (e + 1) δ ρ (R.sim p0) := by
  intro s hs hk f h1 h2 c hg
  obtain ⟨⟨P1⟩, ⟨P2⟩⟩ := hP
  obtain ⟨T⟩ := hT s c ⟨hs, hk, hg⟩
  have hp : ∀ v, v < 𝐩ₙ → 0 < R.pq p0 v ∧ 2 * R.pq p0 v < 1 := fun v hv => by
    have a := T.p_range v hv
    have b : 2 * R.pq p0 v ≤ C.pmax := ofRat_le.1 (by rw [ofRat_mul]; exact a.2)
    have := hC.1.2.2.2.1
    exact ⟨ofRat_lt.1 a.1, by grind⟩
  have d0 : 0 ≤ C.del := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, a, -⟩ := hC.1
    have t : ∀ i, 0 ≤ (C.l i true + 1) * C.τ i true + C.m i true := fun i => by
      have x := ((hc i).2 true).1
      obtain ⟨-, -, y, -, z, -⟩ := (hC.2.1 i).2.2.2.2.2.2.2.2 true
      have := Rat.mul_nonneg (show 0 ≤ C.l i true + 1 by grind) y
      grind
    have := t false; have := t true
    have : (0 : Rat) ≤ Num.e1 := by decide +kernel
    unfold Num.del Num.be; grind
  refine Row.block_of_grid h hw hp (fun s c hi => (hT s c hi).elim fun T => Row.on_grid h.p1 h.p2 hC hc P1 P2 T) e he (ofRat_le.2 d0) ?_ ?_
    s hs hk f h1 h2 c hg
  · have := ofRat_le.2 hδ
    simp only [ofRat_add, ofRat_mul, ofRat_div, ofRat_pow] at this
    exact this
  · have := ofRat_le.2 hρ
    simp only [ofRat_add, ofRat_mul, ofRat_div, ofRat_pow] at this
    exact this
end Lighter
