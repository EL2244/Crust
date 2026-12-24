import LargeTables.Statement.Engine.Rings
import SeedEngine.Witness.Galois
import Mathlib.FieldTheory.Finite.Extension

/-! # Check rings over a ring of points, dual bases and shapes -/
noncomputable section
namespace LargeTables.Proof
open Finset Function Classical Polynomial Module SeedEngine

section Step
variable {A K : Type} [CommRing A] [Field K] {p : ℕ} (red : A →+* K) (onto : Surjective red) (ker : ∀ y, red y = 0 → (p : A) ∣ y)
include onto ker
theorem unit_of_red (h : IsNilpotent (p : A)) {a : A} (ha : red a ≠ 0) : IsUnit a := by
  obtain ⟨b, hb⟩ := onto (red a)⁻¹
  obtain ⟨t, ht⟩ := ker (a * b - 1) (by rw [map_sub, map_mul, hb, mul_inv_cancel₀ ha, map_one, sub_self])
  have u := ((Commute.all (p : A) t).isNilpotent_mul_right h).isUnit_add_one
  rw [← ht, sub_add_cancel] at u
  exact isUnit_of_mul_isUnit_left u
theorem local_of_red (h : IsNilpotent (p : A)) : IsLocalRing A :=
  haveI := red.domain_nontrivial
  .of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases z : red a = 0
    · exact .inr (unit_of_red red onto ker h (by simp [z]))
    · exact .inl (unit_of_red red onto ker h z)
theorem small_of_red (h : IsNilpotent (p : A)) (x : A) : ¬ IsUnit x ↔ (p : A) ∣ x := by
  refine ⟨fun n => ker x (by_contra fun z => n (unit_of_red red onto ker h z)), ?_⟩
  rintro ⟨t, rfl⟩ u
  have : red (p : A) = 0 := (h.map red).eq_zero
  exact (u.map red).ne_zero (by rw [map_mul, this, zero_mul])
/-- One step up, for any prime. -/
theorem exists_step (L : Type) [Field L] [Finite K] [Finite L] [Algebra K L] :
    ∃ (g : A[X]) (red' : AdjoinRoot g →+* L), g.Monic ∧ g.natDegree = finrank K L ∧ Surjective red' ∧ ∀ y, red' y = 0 → (p : AdjoinRoot g) ∣ y := by
  let pb := Field.powerBasisOfFiniteOfSeparable K L
  obtain ⟨g, hg, hd, hm⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).2 (map_surjective red onto (minpoly K pb.gen))) (minpoly.monic pb.isIntegral_gen)
  have ev : ∀ p : A[X], p.eval₂ ((algebraMap K L).comp red) pb.gen = aeval pb.gen (p.map red) := fun p => by
    rw [aeval_def, eval₂_map]
  refine ⟨g, AdjoinRoot.lift ((algebraMap K L).comp red) pb.gen (by rw [ev, hg, minpoly.aeval]), hm,
    by rw [hd, pb.natDegree_minpoly, pb.finrank], fun y => ?_, fun y => ?_⟩
  · obtain ⟨p, rfl⟩ := pb.exists_eq_aeval' y
    obtain ⟨p, rfl⟩ := map_surjective red onto p
    exact ⟨AdjoinRoot.mk g p, by rw [AdjoinRoot.lift_mk, ev]⟩
  · obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [AdjoinRoot.lift_mk, ev]
    intro z
    obtain ⟨r, hr⟩ := minpoly.dvd K pb.gen z
    obtain ⟨r, rfl⟩ := map_surjective red onto r
    obtain ⟨t, ht⟩ : C (p : A) ∣ u - g * r := (C_dvd_iff_dvd_coeff _ _).2 fun i => ker _ (by
      rw [← coeff_map, Polynomial.map_sub, Polynomial.map_mul, hg, hr, sub_self, coeff_zero])
    refine ⟨AdjoinRoot.mk g t, ?_⟩
    rw [show u = g * r + C (p : A) * t by rw [← ht]; ring, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, map_mul]
    simp
end Step

/-- The part of a kind above its ring. -/
structure Check {H σ : Type} (k : Ring H σ) where
  Λ : Type
  [ringΛ : CommRing Λ] [isLocal : IsLocalRing Λ] [finΛ : Fintype Λ] [algA : Algebra (ZMod k.N) Λ] [algP : Algebra k.P Λ]
  [tower : IsScalarTower (ZMod k.N) k.P Λ]
  p : ℕ
  small : ∀ x : Λ, ¬ IsUnit x ↔ (p : Λ) ∣ x
  (d ℓ : ℕ)
  whole : Module.Basis (Fin d) k.P Λ
  coords : Module.Basis (Fin ℓ) (ZMod k.N) Λ
  node : ℕ → Λ
  nodes : Nodes node
attribute [instance] Check.ringΛ Check.isLocal Check.finΛ Check.algA Check.algP Check.tower
/-- The kind. Its ring is k by definition. -/
@[reducible] def Check.kind {H σ : Type} {k : Ring H σ} (c : Check k) : Kind H σ :=
  { k with Λ := c.Λ, p := c.p, small := c.small, d := c.d, ℓ := c.ℓ, whole := c.whole, coords := c.coords, node := c.node, nodes := c.nodes }

/-- **A check ring of each degree e** over points that map onto a finite field with multiples of a nilpotent p in the kernel. -/
theorem exists_check {H σ K : Type} (k : Ring H σ) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] (red : k.P →+* K) (onto : Surjective red)
    (ker : ∀ y, red y = 0 → (p : k.P) ∣ y) (nil : IsNilpotent (p : k.P)) (e : ℕ) [NeZero e] (big : 15 ≤ Nat.card K ^ e) :
    ∃ c : Check k, residues c.Λ = Nat.card K ^ e ∧ c.p = p ∧ c.d = e ∧ c.ℓ = k.w * e := by
  obtain ⟨g, red', hm, hd, onto', ker'⟩ := exists_step red onto ker (FiniteField.Extension K p e)
  rw [FiniteField.finrank_extension] at hd
  have nil' : IsNilpotent (p : AdjoinRoot g) := by simpa using nil.map (algebraMap k.P (AdjoinRoot g))
  have := local_of_red red' onto' ker' nil'
  let b : Basis (Fin e) k.P (AdjoinRoot g) := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis'_dim, hd]))
  have : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ b.equivFun.symm.toEquiv
  have res : residues (AdjoinRoot g) = Nat.card K ^ e := (Witness.residues_of_onto red' onto').trans (FiniteField.natCard_extension K p e)
  obtain ⟨ν, hν, -⟩ := Witness.exists_nodes (AdjoinRoot g) (res ▸ big)
  exact ⟨⟨AdjoinRoot g, p, small_of_red red' onto' ker' nil', e, k.w * e, b, (k.basis.smulTower b).reindex finProdFinEquiv, ν, hν⟩, res, rfl, rfl, rfl⟩

/-- A family that is dual to a basis under a linear form is a basis. -/
theorem exists_dual {A P : Type} [CommRing A] [Fintype A] [CommRing P] [Algebra A P] {w : ℕ} (b : Basis (Fin w) A P) (tr : P →ₗ[A] A) (d : Fin w → P)
    (h : ∀ t u, tr (b t * d u) = if t = u then 1 else 0) : ∃ b' : Basis (Fin w) A P, ∀ u, b' u = d u := by
  let φ := Fintype.linearCombination A d
  have inj : Injective φ := (injective_iff_map_eq_zero φ).2 fun c hc => funext fun t => by
    have := congrArg (fun y => tr (b t * y)) hc
    simpa [φ, Fintype.linearCombination_apply, mul_sum, h] using this
  have : Fintype P := Fintype.ofEquiv _ b.equivFun.symm.toEquiv
  have bij : Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨inj, Fintype.card_congr b.equivFun.symm.toEquiv⟩
  exact ⟨Basis.ofEquivFun (LinearEquiv.ofBijective φ bij).symm, fun u => by
    simp [Basis.coe_ofEquivFun, φ, Fintype.linearCombination_apply, Pi.single_apply]⟩

end LargeTables.Proof
