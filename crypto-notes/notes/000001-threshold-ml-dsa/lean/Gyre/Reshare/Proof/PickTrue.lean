import Gyre.Reshare.Proof.KeyIs
/-! # A newcomer takes the true share although some givers are false -/
noncomputable section
namespace Gyre.Reshare
open Common Classical Finset Polynomial
open Gyre.Engine (Setup Party)
variable {p : Setup}

/-- If `2 f + 1` or more givers send values on polynomials of degree `f`, and at most `f` others send anything, then the newcomer takes the
values at 0. -/
theorem pick_true {c : Committee p} (ok : c.Ok) {J T : Finset (Party p)} (hJ : J ⊆ c.members) (hT : T ⊆ J) (many : 2 * c.f + 1 ≤ #T)
    (few : #(J \ T) ≤ c.f) {v : Party p → List Fq} {Q : Fin (5 * 256) → Fq[X]} (deg : ∀ k, (Q k).natDegree ≤ c.f)
    (on : ∀ i ∈ T, ∀ k : Fin (5 * 256), (v i).getD k 0 = (Q k).eval (c.point i)) : pick c J v = some fun k => (Q k).eval 0 := by
  have hc := card_sdiff_add_card_eq_card hT
  rw [pick_unique ok hJ hT many (by omega) (P := fun k e => (Q k).coeff e) fun k =>
    ⟨(coeff_spec ok (deg k)).1, fun i hi => ((coeff_spec ok (deg k)).2 i).trans (on i hi k).symm⟩]
  exact congrArg some (funext fun k => coeff_zero_eq_eval_zero (Q k))
end Gyre.Reshare
