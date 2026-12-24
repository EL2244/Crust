import MoulinCores.Statement.Engine.Frame
import SeedEngine.Witness.Rings

/-! # Galois rings over the integers modulo `2^(n + 1)`

A ring of points of degree `m` and a check ring of degree `l` over it are built by adjoining roots, as for the modulus 16. -/
noncomputable section
namespace MoulinCores.Run.Witness
open Finset Function Classical Module Polynomial SeedEngine SeedEngine.Witness

/-- A ring that is free over the integers modulo `2^(n + 1)` on a basis that holds 1, and maps onto the field `K` with even elements alone in the kernel. -/
structure Cover (n : ℕ) (K : Type) [Field K] where
  (R ι : Type)
  [ring : CommRing R] [alg : Algebra (ZMod (2 ^ (n + 1))) R] [few : Fintype ι]
  basis : Basis ι (ZMod (2 ^ (n + 1))) R
  first : ι
  one : basis first = 1
  red : R →+* K
  onto : Surjective red
  ker : ∀ y, red y = 0 → 2 ∣ y
attribute [instance] Cover.ring Cover.alg Cover.few

namespace Cover
variable {n : ℕ} {K : Type} [Field K] (G : Cover n K)
theorem unit {a : G.R} (ha : G.red a ≠ 0) : IsUnit a := by
  obtain ⟨b, hb⟩ := G.onto (G.red a)⁻¹
  obtain ⟨t, ht⟩ := G.ker (a * b - 1) (by rw [map_sub, map_mul, hb, mul_inv_cancel₀ ha, map_one, sub_self])
  have z : (2 : G.R) ^ (n + 1) = 0 := by
    have := congrArg (algebraMap (ZMod (2 ^ (n + 1))) G.R) (ZMod.natCast_self (2 ^ (n + 1)))
    rwa [map_natCast, map_zero, Nat.cast_pow, Nat.cast_ofNat] at this
  have : IsNilpotent (2 * t) := ⟨n + 1, by rw [mul_pow, z, zero_mul]⟩
  have u := this.isUnit_add_one
  rw [← ht, sub_add_cancel] at u
  exact isUnit_of_mul_isUnit_left u
instance : IsLocalRing G.R :=
  haveI := G.red.domain_nontrivial
  .of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases z : G.red a = 0
    · exact .inr (G.unit (by simp [z]))
    · exact .inl (G.unit z)
instance : Fintype G.R := Fintype.ofEquiv _ G.basis.equivFun.symm.toEquiv
theorem faithful : Injective (algebraMap (ZMod (2 ^ (n + 1))) G.R) :=
  LeftInverse.injective (g := fun y => G.basis.repr y G.first) (repr_algebraMap _ G.one)

/-- The integers modulo `2^(n + 1)` themselves. -/
def base (n : ℕ) : Cover n (ZMod 2) where
  R := ZMod (2 ^ (n + 1))
  ι := Unit
  basis := Basis.singleton Unit _
  first := ()
  one := by simp
  red := ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero n)) (ZMod 2)
  onto := ZMod.castHom_surjective _
  ker y h := by
    rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [← ZMod.natCast_zmod_val y, hc]; push_cast; rfl⟩

/-- One step up, to a larger residue field. -/
theorem exists_over [Finite K] (L : Type) [Field L] [Finite L] (ι : K →+* L) :
    ∃ (G' : Cover n L) (φ : G.R →+* G'.R), Injective φ ∧ ∀ a, G'.red (φ a) = ι (G.red a) := by
  let := ι.toAlgebra
  obtain ⟨g, red', hm, irr, -, onto', ker', sq⟩ := exists_step G.red G.onto G.ker L
  let pb := AdjoinRoot.powerBasis' hm
  have pos : 0 < pb.dim := by
    rw [AdjoinRoot.powerBasis'_dim, ← hm.natDegree_map G.red]; exact irr.natDegree_pos
  have one : pb.basis ⟨0, pos⟩ = 1 := by rw [pb.basis_eq_pow]; simp
  exact ⟨⟨AdjoinRoot g, G.ι × Fin pb.dim, G.basis.smulTower pb.basis, (G.first, ⟨0, pos⟩),
    by rw [Basis.smulTower_apply, G.one, one, one_smul], red', onto', ker'⟩,
    algebraMap G.R _, LeftInverse.injective (g := fun y => pb.basis.repr y ⟨0, pos⟩) (repr_algebraMap pb.basis one), sq⟩
/-- A lift of each element of the residue field. Zero lifts to zero. -/
def lift (z : K) : G.R := surjInv G.onto z - surjInv G.onto 0
theorem red_lift (z : K) : G.red (G.lift z) = z := by simp [lift, surjInv_eq]
/-- Points and slots lift to the ring. -/
def spots {H σ : Type} (s : Spots H σ K) : Spots H σ G.R :=
  ⟨fun u => G.lift (s.x u), fun u v h => G.unit (by rw [map_sub, G.red_lift, G.red_lift]; exact (s.apart u v h).ne_zero)⟩
end Cover

/-- A check ring on points and slots. -/
@[reducible] def checkOf {H σ Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (s : Spots H σ Λ) (h : 15 ≤ residues Λ) : CheckRing H σ :=
  { Λ := Λ, pts := s.points, slot := s.slots.a, isSlot := s.slots.slot, node := (exists_nodes Λ h).choose, nodes := (exists_nodes Λ h).choose_spec.1 }

/-- A ring of points over `E` inside a check ring over `K`. -/
structure Tower (n : ℕ) (E K : Type) [Field E] [Field K] where
  (low : Cover n E) (high : Cover n K) (emb : low.R →+* high.R) (inj : Injective emb)
theorem exists_tower {E K : Type} [Field E] [Field K] [Finite E] [Finite K] [CharP E 2] (ι : E →+* K) (n : ℕ) : Nonempty (Tower n E K) := by
  obtain ⟨G, -⟩ := (Cover.base n).exists_over E (ZMod.castHom (dvd_refl 2) E)
  obtain ⟨G', φ, inj, -⟩ := G.exists_over K ι
  exact ⟨⟨G, G', φ, inj⟩⟩
theorem Cover.residues_eq {n : ℕ} {K : Type} [Field K] (G : Cover n K) : residues G.R = Nat.card K := residues_of_onto G.red G.onto
/-- The points for values modulo `2^(n + 1)` in a tower. -/
@[reducible] def Tower.words {H σ E K : Type} [Field E] [Field K] {n : ℕ} (T : Tower n E K) (s : Spots H σ E) (h : 15 ≤ Nat.card K) : Words H σ n where
  R := T.low.R
  pts := (T.low.spots s).points
  slot := (T.low.spots s).slots.a
  isSlot := (T.low.spots s).slots.slot
  alg := algebraMap _ _
  pr := (T.low.basis.coord T.low.first).toAddMonoidHom
  linear c y := by rw [← Algebra.smul_def]; exact map_smul (T.low.basis.coord T.low.first) c y
  one := by simpa using repr_algebraMap _ T.low.one 1
  check := checkOf ((T.low.spots s).map T.emb) (T.high.residues_eq ▸ h)
  emb := T.emb
  points := ⟨fun _ => rfl, fun _ => rfl⟩
  faithful := T.inj.comp T.low.faithful

/-- **Points modulo `2^(n + 1)` exist.** Points and slots in a field `E` of characteristic 2 lift to a ring of points, whose check ring has the residue
field `K ⊇ E`. A slot at zero stays at zero. -/
theorem exists_words {H σ E K : Type} [Field E] [Field K] [Finite E] [Finite K] [CharP E 2] (s : Spots H σ E) (ι : E →+* K)
    (h : 15 ≤ Nat.card K) (n : ℕ) : ∃ w : Words H σ n, residues w.check.Λ = Nat.card K ∧ (∀ a, s.slots.a a = 0 → w.slot a = 0) ∧
      ∃ red : w.R →+* E, Surjective red ∧ (∀ j, red (w.pts.x j) = s.points.x j) ∧ ∀ a, red (w.slot a) = s.slots.a a := by
  obtain ⟨T⟩ := exists_tower ι n
  exact ⟨T.words s h, T.high.residues_eq, fun a z => (congrArg T.low.lift z).trans (sub_self _), T.low.red, T.low.onto,
    fun _ => T.low.red_lift _, fun _ => T.low.red_lift _⟩

end MoulinCores.Run.Witness
