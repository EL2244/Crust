import Graupel.Proof.RowsMaps
import Graupel.Statement.Circuit.NoiseBounds
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Function Polynomial Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11)

theorem gen_eq : gen = RingSk.ofOk RingOk.X * RingSk.ofOk zeta7 * RingSk.ofOk zeta11 * RingSk.zeta5 := by rw [gen, RingOk.gen, map_mul, map_mul]
theorem hom_ext_gen {B : Type} [CommRing B] {φ ψ : RingSk →+* B} (h : φ gen = ψ gen) : φ = ψ :=
  congrArg AlgHom.toRingHom (power.algHom_ext (f := φ.toIntAlgHom) (g := ψ.toIntAlgHom) (by rw [power_gen]; exact h))
theorem hom_ext {B : Type} [CommRing B] {φ ψ : RingSk →+* B} (h5 : φ RingSk.zeta5 = ψ RingSk.zeta5) (hX : φ (RingSk.ofOk RingOk.X) = ψ (RingSk.ofOk RingOk.X))
    (h7 : φ (RingSk.ofOk zeta7) = ψ (RingSk.ofOk zeta7)) (h11 : φ (RingSk.ofOk zeta11) = ψ (RingSk.ofOk zeta11)) : φ = ψ :=
  hom_ext_gen (by simp only [gen_eq, map_mul, h5, hX, h7, h11])
theorem prim_map {B : Type} [CommRing B] [IsDomain B] [CharZero B] (φ : RingSk →+* B) {y : RingSk} {n : ℕ} (hn : n ≠ 0)
    (h : IsPrimitiveRoot y n) : IsPrimitiveRoot (φ y) n := by
  have : NeZero (n : B) := ⟨Nat.cast_ne_zero.2 hn⟩
  rw [← isRoot_cyclotomic_iff, ← map_cyclotomic n φ]
  exact (h.isRoot_cyclotomic (Nat.pos_of_ne_zero hn)).map
theorem upX_prim : IsPrimitiveRoot (RingSk.ofOk RingOk.X) 512 := up_prim RingOk.X_prim
theorem up7_prim : IsPrimitiveRoot (RingSk.ofOk zeta7) 7 := up_prim RingOk.zeta7_prim
theorem up11_prim : IsPrimitiveRoot (RingSk.ofOk zeta11) 11 := up_prim RingOk.zeta11_prim

abbrev Spot := Fin 4 × (Fin 6 × Fin 10) × Fin 256
theorem coprime5 : ∀ a : Fin 4, (a.val + 1).Coprime 5 := by decide
theorem coprime7 : ∀ a : Fin 6, (a.val + 1).Coprime 7 := by decide
theorem coprime11 : ∀ a : Fin 10, (a.val + 1).Coprime 11 := by decide
theorem coprimeX {m : ℕ} (h : Odd m) : m.Coprime 512 := (Nat.Coprime.pow_right 9 (Nat.coprime_two_right.2 h) : Nat.Coprime _ (2 ^ 9))
def point (i : Fin 256) : ℂ := unitRoot 512 ^ (2 * i.val + 1)
theorem point_prim (i : Fin 256) : IsPrimitiveRoot (point i) 512 :=
  (unitRoot_prim (by norm_num)).pow_of_coprime _ (coprimeX (odd_two_mul_add_one _))
theorem point_injective : Injective point := fun i j h =>
  Fin.ext (by have := (unitRoot_prim (by norm_num)).pow_inj (by omega) (by omega) h; omega)
theorem exists_emb (t : Spot) : ∃ σ : Emb, σ RingSk.zeta5 = unitRoot 5 ^ (t.1.val + 1) ∧ σ (RingSk.ofOk RingOk.X) = point t.2.2 ∧
    σ (RingSk.ofOk zeta7) = unitRoot 7 ^ (t.2.1.1.val + 1) ∧ σ (RingSk.ofOk zeta11) = unitRoot 11 ^ (t.2.1.2.val + 1) :=
  haveI : NeZero ((39424 : ℕ) : ℂ) := ⟨by norm_num⟩
  haveI : NeZero ((197120 : ℕ) : ℂ) := ⟨by norm_num⟩
  exists_hom ((unitRoot_prim (by norm_num)).pow_of_coprime _ (coprime5 _)) (point_prim _)
    ((unitRoot_prim (by norm_num)).pow_of_coprime _ (coprime7 _)) ((unitRoot_prim (by norm_num)).pow_of_coprime _ (coprime11 _))
def emb (t : Spot) : Emb := (exists_emb t).choose
theorem emb5 (t : Spot) : emb t RingSk.zeta5 = unitRoot 5 ^ (t.1.val + 1) := (exists_emb t).choose_spec.1
theorem embX (t : Spot) : emb t (RingSk.ofOk RingOk.X) = point t.2.2 := (exists_emb t).choose_spec.2.1
theorem emb7 (t : Spot) : emb t (RingSk.ofOk zeta7) = unitRoot 7 ^ (t.2.1.1.val + 1) := (exists_emb t).choose_spec.2.2.1
theorem emb11 (t : Spot) : emb t (RingSk.ofOk zeta11) = unitRoot 11 ^ (t.2.1.2.val + 1) := (exists_emb t).choose_spec.2.2.2
theorem root_inj {n : ℕ} {a b : Fin n} (h : unitRoot (n + 1) ^ (a.val + 1) = unitRoot (n + 1) ^ (b.val + 1)) : a = b :=
  Fin.ext (by have := (unitRoot_prim (by omega)).pow_inj (by omega) (by omega) h; omega)
theorem root_onto {n : ℕ} (hn : n ≠ 0) {z : ℂ} (h : IsPrimitiveRoot z (n + 1)) : ∃ a : Fin n, z = unitRoot (n + 1) ^ (a.val + 1) := by
  obtain ⟨i, hi, hc, rfl⟩ := (unitRoot_prim (m := n + 1) (by omega)).isPrimitiveRoot_iff.1 h
  obtain _ | i := i
  · simp [hn] at hc
  · exact ⟨⟨i, by omega⟩, rfl⟩
theorem point_onto {z : ℂ} (h : IsPrimitiveRoot z 512) : ∃ i, z = point i := by
  obtain ⟨i, hi, hc, rfl⟩ := (unitRoot_prim (m := 512) (by omega)).isPrimitiveRoot_iff.1 h
  have : i % 2 = 1 := Nat.odd_iff.1 (Nat.coprime_two_right.1 (hc.coprime_dvd_right (by norm_num)))
  exact ⟨⟨i / 2, by omega⟩, by rw [point]; congr 1; simp only; omega⟩
theorem odd_emb {t u : Spot} : odd (emb t) = odd (emb u) ↔ t.1 = u.1 ∧ t.2.1 = u.2.1 := by
  simp only [odd, emb5, emb7, emb11, Prod.mk.injEq]
  exact ⟨fun h => ⟨root_inj h.1, Prod.ext (root_inj h.2.1) (root_inj h.2.2)⟩, fun h => by rw [h.1, h.2]; simp⟩
theorem emb_bijective : Bijective emb := by
  refine ⟨fun t u h => ?_, fun σ => ?_⟩
  · have := odd_emb.1 (congrArg odd h)
    exact Prod.ext this.1 (Prod.ext this.2 (point_injective (by rw [← embX, ← embX, h])))
  · obtain ⟨a, ha⟩ := root_onto (n := 4) (by norm_num) (prim_map σ (by norm_num) zeta5_prim)
    obtain ⟨b, hb⟩ := root_onto (n := 6) (by norm_num) (prim_map σ (by norm_num) up7_prim)
    obtain ⟨c, hc⟩ := root_onto (n := 10) (by norm_num) (prim_map σ (by norm_num) up11_prim)
    obtain ⟨i, hi⟩ := point_onto (prim_map σ (by norm_num) upX_prim)
    exact ⟨(a, (b, c), i), hom_ext (by rw [emb5, ha]) (by rw [embX, hi]) (by rw [emb7, hb]) (by rw [emb11, hc])⟩

variable {M : Type} [AddCommMonoid M]
theorem sum_emb (p : Emb → Prop) [DecidablePred p] (f : Emb → M) :
    ∑ σ with p σ, f σ = ∑ a, ∑ r, ∑ i, if p (emb (a, r, i)) then f (emb (a, r, i)) else 0 := by
  rw [sum_filter, ← emb_bijective.sum_comp]
  simp only [Fintype.sum_prod_type (α₁ := Fin 4), Fintype.sum_prod_type (α₁ := Fin 6 × Fin 10)]
theorem points_eq : points = univ.image point := by
  ext z
  simp only [points, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨σ, h⟩ => (point_onto (prim_map σ (by norm_num) upX_prim)).imp fun _ e => e.symm.trans h,
    fun ⟨i, h⟩ => ⟨emb (0, 0, i), (embX _).trans h⟩⟩
theorem sum_points (g : ℂ → M) : ∑ z ∈ points, g z = ∑ i, g (point i) := by
  rw [points_eq, sum_image fun _ _ _ _ h => point_injective h]
theorem above_point (f : Emb → M) (i : Fin 256) : above f (point i) = ∑ a, ∑ r, f (emb (a, r, i)) := by
  rw [above, sum_emb]
  simp only [embX, point_injective.eq_iff, sum_ite_eq', mem_univ, if_true]
theorem sum_row (f : Emb → M) (t : Spot) : ∑ τ with odd τ = odd (emb t), f τ = ∑ i, f (emb (t.1, t.2.1, i)) := by
  rw [sum_emb, sum_eq_single t.1 (fun a _ h => by simp [odd_emb, h]) (by simp),
    sum_eq_single t.2.1 (fun a _ h => by simp [odd_emb, h]) (by simp)]
  simp [odd_emb]
end Graupel.Proof.Noise
