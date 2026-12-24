import Gyre.Async.Proof.Keys.Run
import Gyre.Async.Proof.Signing.MapStepIn
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {e : ℕ}

theorem masksFor_subS (S : Subalgebra Fq (V L)) {m : ℕ} {rnd zeta : List (V L) → V L} {xb yb xb' yb' : ℕ → V L} {v : List (V L)} {F0 G0 : V L}
    (hr : ∀ v, rnd v ∈ S) (hz : zeta v ∈ S) (hi : Ring.inverse (1 - zeta v) ∈ S) (h1 : ∀ t, xb t ∈ S)
    (h2 : ∀ t, yb t ∈ S) (h3 : ∀ t, xb' t ∈ S) (h4 : ∀ t, yb' t ∈ S) (hF : F0 ∈ S) (hG : G0 ∈ S)
    (n : ℕ) : masksFor m rnd zeta xb' yb' v F0 G0 n - masksFor m rnd zeta xb yb v F0 G0 n ∈ S := by
  have hc : ∀ b, chal (m := m) rnd v b ∈ S := fun b => hr _
  have ha : ∀ {z : ℕ → V L} {y : V L}, (∀ t, z t ∈ S) → y ∈ S →
      Ring.inverse (1 - zeta v) * (y - zeta v * extendAt m z (chal rnd v)) ∈ S := fun h hy =>
    mul_mem hi (sub_mem hy (mul_mem hz (extendAt_mem _ h hc)))
  unfold masksFor
  split_ifs
  · rw [sub_sub_sub_cancel_right]
    exact sub_mem (trueMasked_mem _ hc h3 h4 (ha h3 hF) (ha h4 hG) n) (trueMasked_mem _ hc h1 h2 (ha h1 hF) (ha h2 hG) n)
  · exact sub_mem (ha h3 hF) (ha h1 hF)
  · exact sub_mem (ha h4 hG) (ha h2 hG)
theorem endShift_inS (S : Subalgebra Fq (V L)) {h : V L} {m : ℕ} {rnd zeta : List (V L) → V L} {lx ly : ℕ → V L} {lS : V L} {v : List (V L)}
    (hh : h ∈ S) (hr : ∀ v, rnd v ∈ S) (hz : zeta v ∈ S) (hi : Ring.inverse (1 - zeta v) ∈ S)
    (h1 : ∀ t, lx t ∈ S) (h2 : ∀ t, ly t ∈ S) (h3 : lS ∈ S) (n : ℕ) :
    endShift h m rnd zeta lx ly lS v n ∈ S := by
  have hc : ∀ b, chal (m := m) rnd v b ∈ S := fun b => hr _
  have h4 := mul_mem hi (mul_mem (mul_mem hz (sub_mem hz (ofNat_mem S 2)))
    (sumAfter_mem S (g := fun _ => 0) hh hc h3 (fun _ => zero_mem _) m))
  unfold endShift
  split_ifs
  exacts [zero_mem _, h4, neg_mem h4, mul_mem hi (sub_mem (zero_mem _) (mul_mem hz (extendAt_mem _ h1 hc))),
    mul_mem hi (sub_mem (zero_mem _) (mul_mem hz (extendAt_mem _ h2 hc)))]

theorem inverse_inE {y : V L} (h : y ∈ inE L e) : Ring.inverse y ∈ inE L e := by
  obtain ⟨a, ha, rfl⟩ := h
  show Ring.inverse (algebraMap L (V L) a) ∈ _
  rw [inverse_diag]
  exact diag_inE (inv_mem ha)
theorem alg_inE (a : Fq) : algebraMap Fq (V L) a ∈ inE L e := algebraMap_mem _ a
theorem chain_inE {x : Bool → List (V L) → V L} (hx : ∀ b v c, x b v c ∈ field L e) (v : List (V L)) :
    (chain x).rnd v ∈ inE L e ∧ (chain x).zeta v ∈ inE L e ∧ Ring.inverse (1 - (chain x).zeta v) ∈ inE L e ∧
      IsUnit (1 - (chain x).zeta v) := by
  have hz : ((List.ofFn (x true v)).find? (· ≠ 1)).getD 0 ∈ field L e := by
    rcases h : (List.ofFn (x true v)).find? (· ≠ 1) with _ | z
    · rw [h]; exact (field L e).zero_mem
    · rw [h]
      obtain ⟨c, hc⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_find?_eq_some h)
      rw [Option.getD_some, ← hc]
      exact hx true v c
  have hz' : (chain x).zeta v ∈ inE L e := diag_inE hz
  refine ⟨diag_inE (hx false v 0), hz', inverse_inE (sub_mem (one_mem _) hz'), (chain_in x v).2.2.2⟩
theorem sum_repr (p : Game.Setup L) {y : V L} (h : y ∈ inE L e) :
    ∑ i : Fin (p.X e).dim, (p.X e).basis.repr (onto L e (y 0)) i • p.ways.coeff (2 + e) i = y := by
  obtain ⟨a, ha, rfl⟩ := h
  show ∑ i : Fin (p.X e).dim, (p.X e).basis.repr (onto L e a) i • p.ways.coeff (2 + e) i = algebraMap L (V L) a
  have e1 : onto L e a = ⟨a, ha⟩ := onto_coe ⟨a, ha⟩
  have e2 := congrArg (fun z : field L e => algebraMap L (V L) z) ((p.X e).basis.sum_repr ⟨a, ha⟩)
  rw [e1]
  refine Eq.trans ?_ e2
  simp only [IntermediateField.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Plan.coeff_basis]
  simp only [PowerBasis.coe_basis]
  rfl
theorem repr_alg (p : Game.Setup L) (a : Fq) (h : 0 < (p.X e).dim) :
    (p.X e).basis.repr (onto L e (algebraMap Fq (V L) a 0)) ⟨0, h⟩ = a := by
  have e1 : onto L e (algebraMap Fq (V L) a 0) = a • (p.X e).basis ⟨0, h⟩ := by
    rw [PowerBasis.basis_eq_pow, pow_zero, ← Algebra.algebraMap_eq_smul_one]
    exact onto_coe (algebraMap Fq (field L e) a)
  rw [e1, map_smul, Module.Basis.repr_self]
  simp
theorem tau_raw (ω : Ω I) : ω.τ = inField sidOf ω.raw := rfl
theorem upsilon_raw (ω : Ω I) : ω.υ = inField (fun y : MulCall (V L) => y.s) (table I.M ω.1.2.2.2.1) := rfl
theorem tau_mem (ω : Ω I) (x : Place (V L)) (c : Fin 3584) : ω.τ x c ∈ field L (degree (sidOf x).committee) := by
  rw [tau_raw]; exact inField_mem sidOf ω.raw x c
theorem upsilon_mem (ω : Ω I) (x : MulCall (V L)) (c : Fin 3584) : ω.υ x c ∈ field L (degree x.s.committee) := by
  rw [upsilon_raw]; exact inField_mem (fun y : MulCall (V L) => y.s) _ x c
theorem nth_tau_mem (ω : Ω I) (x : Place (V L)) (b : ℕ) : nth (ω.τ x) b ∈ field L (degree (sidOf x).committee) := by
  rw [tau_raw]; exact (lies_inField sidOf ω.raw).nth_mem x b
theorem nth_upsilon_mem (ω : Ω I) (x : MulCall (V L)) (b : ℕ) : nth (ω.υ x) b ∈ field L (degree x.s.committee) := by
  rw [upsilon_raw]; exact (lies_inField (fun y : MulCall (V L) => y.s) _).nth_mem x b
end Gyre.Async.Coupling
