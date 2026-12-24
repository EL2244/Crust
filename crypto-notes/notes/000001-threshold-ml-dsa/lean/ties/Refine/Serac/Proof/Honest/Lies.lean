import Refine.Serac.Proof.Honest.Joined
import Refine.Serac.Proof.Terms.Base
/-! # Points on polynomials: sums, products and their values -/
noncomputable section
namespace Refine.Serac
open Refine.SeedEngine Finset Polynomial Refine.Serac.Proof
open Refine.NunatakCores (deg slotE)
variable {R : Type} [CommRing R] {x : ℕ → R} {z : R} {d d' O O' : ℕ} {y y' : ℕ → R} {v v' : R}

theorem Lies.const (c : R) : Lies x z d O (fun _ => c) c := ⟨C c, by simp, by simp, fun _ _ => by simp⟩
theorem Lies.congr (h : Lies x z d O y v) (e : ∀ j ∈ members O, y' j = y j) (ev : v' = v) : Lies x z d O y' v' :=
  let ⟨P, a, b, c⟩ := h; ⟨P, a, ev ▸ b, fun j hj => (e j hj).trans (c j hj)⟩
theorem Lies.mono (h : Lies x z d O y v) (hd : d ≤ d') (hO : members O' ⊆ members O) : Lies x z d' O' y v :=
  let ⟨P, a, b, c⟩ := h; ⟨P, a.trans hd, b, fun j hj => c j (hO hj)⟩
theorem Lies.add (h : Lies x z d O y v) (h' : Lies x z d O y' v') : Lies x z d O (fun j => y j + y' j) (v + v') := by
  obtain ⟨P, a, rfl, c⟩ := h; obtain ⟨Q, a', rfl, c'⟩ := h'
  exact ⟨P + Q, natDegree_add_le_of_degree_le a a', by simp, fun j hj => by simp [c j hj, c' j hj]⟩
theorem Lies.mul (h : Lies x z d O y v) (h' : Lies x z d' O y' v') : Lies x z (d + d') O (fun j => y j * y' j) (v * v') := by
  obtain ⟨P, a, rfl, c⟩ := h; obtain ⟨Q, a', rfl, c'⟩ := h'
  exact ⟨P * Q, natDegree_mul_le.trans (add_le_add a a'), by simp, fun j hj => by simp [c j hj, c' j hj]⟩
theorem Lies.smul (c : R) (h : Lies x z d O y v) : Lies x z d O (fun j => c * y j) (c * v) := by
  simpa using (Lies.const (d := 0) c).mul h
theorem Lies.mul_const (h : Lies x z d O y v) (c : R) : Lies x z d O (fun j => y j * c) (v * c) := by
  simpa using h.mul (Lies.const (d := 0) c)
theorem Lies.neg (h : Lies x z d O y v) : Lies x z d O (fun j => -y j) (-v) := by simpa using h.smul (-1)
theorem Lies.sub (h : Lies x z d O y v) (h' : Lies x z d O y' v') : Lies x z d O (fun j => y j - y' j) (v - v') := by
  simpa [sub_eq_add_neg] using h.add h'.neg
theorem Lies.sum {ι : Type} (s : Finset ι) {g : ι → ℕ → R} {w : ι → R} (h : ∀ i ∈ s, Lies x z d O (g i) (w i)) :
    Lies x z d O (fun j => ∑ i ∈ s, g i j) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lies.const 0
  | insert i s hi ih =>
    simpa [sum_insert hi] using (h i (mem_insert_self ..)).add (ih fun k hk => h k (mem_insert_of_mem hk))
theorem Lies.map {R' : Type} [CommRing R'] (φ : R →+* R') (h : Lies x z d O y v) :
    Lies (fun j => φ (x j)) (φ z) d O (fun j => φ (y j)) (φ v) := by
  obtain ⟨P, a, rfl, c⟩ := h
  exact ⟨P.map φ, natDegree_map_le.trans a, by rw [eval_map, eval₂_hom], fun j hj => by simp only [c j hj, eval_map, eval₂_hom]⟩
/-- In a field, the weights of more than d distinct points give the value. -/
theorem Lies.rebuild (hR : IsField R) (h : Lies x z d O y v) (inj : Set.InjOn x (members O)) (hd : d < (members O).card) :
    ∑ j ∈ members O, weight x z O j * y j = v := by
  obtain ⟨P, a, rfl, c⟩ := h
  let _ := hR.toField
  rw [← Honest.rebuilt_holds' R x O P z inj (a.trans_lt hd)]
  exact sum_congr rfl fun j hj => by rw [c j hj]

theorem points_inj {n : ℕ} (hO : ∀ j ∈ members O, j < n) [Nontrivial R] (π : SeedEngine.Points (Fin n) R) (e : ∀ j, π.x j = x j) :
    Set.InjOn x (members O) := fun j hj l hl h => by
  by_contra ne
  have u := π.apart ⟨j, hO j hj⟩ ⟨l, hO l hl⟩ (by simpa using ne)
  rw [e, e, show x (⟨j, hO j hj⟩ : Fin n) = x l from h, sub_self] at u
  exact not_isUnit_zero u
theorem mem_lt {j : ℕ} (h : j ∈ members O) : j < 32 := mem_range.1 (mem_filter.1 h).1
theorem injQ : Set.InjOn pointQ (members O) :=
  haveI := Terms.Proof.isField_Fq.nontrivial
  let ⟨π, e⟩ := (SeedEngine.Proof.joined_holds 32 le_rfl).2.1
  points_inj (fun _ => mem_lt) π e
theorem injP : Set.InjOn pointP (members O) := fun j hj l hl h => by
  have a := mem_lt hj; have b := mem_lt hl
  have := (ZMod.natCast_eq_natCast_iff' (j + 1) (l + 1) wideP).1 h
  rw [Nat.mod_eq_of_lt (by unfold wideP q; omega), Nat.mod_eq_of_lt (by unfold wideP q; omega)] at this
  omega
theorem below {n j : ℕ} (hO : O < 2 ^ n) (hj : j ∈ members O) : j < n := by
  by_contra c
  have := (mem_filter.1 hj).2
  rw [Nat.testBit_eq_false_of_lt (hO.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
  cases this
theorem injE {p : serac.profile.Profile} (h : Row p) (hO : O < 2 ^ N p) : Set.InjOn (pointE (deg p.cores)) (members O) := by
  have := SeedEngine.Proof.isField_K.nontrivial
  have s := h.fields; have d := h.cores.degree
  obtain ⟨π, e⟩ := (SeedEngine.Proof.joined_holds (N p) (by unfold N; omega)).1 _ d.1 (by unfold N; omega)
  exact points_inj (fun _ => below hO) π e

section
variable {p : serac.profile.Profile}
theorem rebuildQ {y : ℕ → Fq} {v} (h : Lies pointQ 0 d O y v) (hd : d < (members O).card) : ∑ j ∈ members O, weight pointQ 0 O j * y j = v :=
  h.rebuild Terms.Proof.isField_Fq injQ hd
theorem rebuildP {y : ℕ → Fp} {v} (h : Lies pointP 0 d O y v) (hd : d < (members O).card) : ∑ j ∈ members O, weight pointP 0 O j * y j = v :=
  h.rebuild Terms.Proof.isField_Fp injP hd
theorem rebuildK (hp : Row p) (hO : O < 2 ^ N p) {y : ℕ → K} {z v} (h : Lies (pointE (deg p.cores)) z d O y v) (hd : d < (members O).card) :
    ∑ j ∈ members O, weight (pointE (deg p.cores)) z O j * y j = v := h.rebuild SeedEngine.Proof.isField_K (injE hp hO) hd
theorem rebuildF {y : ℕ → F} {v} (h : Lies (fun j => inF (pointQ j)) 0 d O y v) (hd : d < (members O).card) :
    ∑ j ∈ members O, inF (weight pointQ 0 O j) * y j = v := by
  have φ := Terms.Proof.map_weight Terms.Proof.isField_Fq SeedEngine.Proof.isField_F (AdjoinRoot.of _) pointQ 0 O
  have := SeedEngine.Proof.isField_F.nontrivial
  let _ := Terms.Proof.isField_Fq.toField
  rw [← h.rebuild SeedEngine.Proof.isField_F (fun j hj l hl e => injQ hj hl ((AdjoinRoot.of _).injective e)) hd]
  rw [map_zero] at φ
  exact sum_congr rfl fun j _ => congrArg (· * y j) (φ j).symm
theorem rebuildSix {y : ℕ → Six} {v} (h : Lies (fun j => inSix (pointP j)) 0 d O y v) (hd : d < (members O).card) :
    ∑ j ∈ members O, inSix (weight pointP 0 O j) * y j = v := by
  have φ := Terms.Proof.map_weight Terms.Proof.isField_Fp SeedEngine.Proof.isField_Six (AdjoinRoot.of _) pointP 0 O
  have := SeedEngine.Proof.isField_Six.nontrivial
  let _ := Terms.Proof.isField_Fp.toField
  rw [← h.rebuild SeedEngine.Proof.isField_Six (fun j hj l hl e => injP hj hl ((AdjoinRoot.of _).injective e)) hd]
  rw [map_zero] at φ
  exact sum_congr rfl fun j _ => congrArg (· * y j) (φ j).symm
theorem Lies.toF {y : ℕ → Fq} {v} (h : Lies pointQ 0 d O y v) : Lies (fun j => inF (pointQ j)) 0 d O (fun j => inF (y j)) (inF v) := by
  have := h.map (R' := F) (AdjoinRoot.of _)
  rwa [map_zero] at this
theorem Lies.toSix {y : ℕ → Fp} {v} (h : Lies pointP 0 d O y v) : Lies (fun j => inSix (pointP j)) 0 d O (fun j => inSix (y j)) (inSix v) := by
  have := h.map (R' := Six) (AdjoinRoot.of _)
  rwa [map_zero] at this
end

end Refine.Serac
