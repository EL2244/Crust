import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Outer.Proof.Fields.Irreducible

namespace Aggregate.Circuit.Chi
open Finset Polynomial

section Aes
variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

theorem aes_powers_independent {A : F} (hA : IsAesRoot A) :
    LinearIndependent (ZMod 2) (fun i : Fin 8 => A ^ (i : ℕ)) := by
  have hm : (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]).Monic := by monicity!
  have hd : (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 8 := by compute_degree!
  have he : aeval A (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) = 0 := by simpa [IsAesRoot] using hA
  have hmin := minpoly.eq_of_irreducible_of_monic aes_irreducible he hm
  have h := linearIndependent_pow (K := ZMod 2) A
  rw [← hmin, hd] at h
  exact h

theorem emb_injective [CharP F 2] {A : F} (hA : IsAesRoot A) : Function.Injective (emb A) := by
  intro a b h
  have h0 : ∑ i : Fin 8, A ^ (i : ℕ) * bit (a.toNat.testBit i ^^ b.toNat.testBit i) = 0 := by
    simp only [bit_xor, mul_add, Finset.sum_add_distrib]
    unfold emb at h
    rw [h, CharTwo.add_self_eq_zero]
  rw [sum_bit_eq_zero_iff (aes_powers_independent hA)] at h0
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · have := h0 ⟨i, hi⟩
    simpa using this
  · have h8 : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.toNat_lt h8), Nat.testBit_lt_two_pow (lt_of_lt_of_le b.toNat_lt h8)]

end Aes

section Tools

theorem li_of_cert {R V J P : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype J] [Fintype P]
    [DecidableEq J] {T : P → V} (hT : LinearIndependent R T) (M : J → P → R) (N : P → J → R)
    (h : ∀ i j, ∑ p, M i p * N p j = if i = j then 1 else 0) :
    LinearIndependent R (fun j => ∑ p, M j p • T p) := by
  rw [Fintype.linearIndependent_iff] at hT ⊢
  intro c hc j
  have h1 : ∑ p, (∑ i, c i * M i p) • T p = 0 := by
    rw [← hc]
    simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  have h2 := hT _ h1
  have h3 : ∑ p, (∑ i, c i * M i p) * N p j = c j := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h]
    simp
  rw [← h3]
  simp [h2]

variable {K E : Type*} [Field K] [Field E] [Algebra (ZMod 2) K] [Algebra K E] [Algebra (ZMod 2) E]
  [IsScalarTower (ZMod 2) K E]

theorem li_planes {I J : Type*} [Fintype I] [Fintype J] {u : I → K} {v : J → K}
    (hu : LinearIndependent (ZMod 2) u) (hv : LinearIndependent (ZMod 2) v) {Y : E}
    (hY : LinearIndependent K ![(1 : E), Y]) :
    LinearIndependent (ZMod 2) (Sum.elim (fun i => algebraMap K E (u i)) (fun j => Y * algebraMap K E (v j))) := by
  rw [Fintype.linearIndependent_iff] at hu hv ⊢
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  have h1 : (∑ i, c (Sum.inl i) • u i) • (1 : E) + (∑ j, c (Sum.inr j) • v j) • Y = 0 := by
    rw [← hc]
    simp only [Finset.sum_smul, Sum.elim_inl, Sum.elim_inr, smul_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.algebraMap_eq_smul_one]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def (v j), mul_comm]
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.mp hY _ _ h1
  rintro (i | j)
  · exact hu _ ha i
  · exact hv _ hb j

theorem li_scale {I : Type*} [Fintype I] {w : I → E} (hw : LinearIndependent (ZMod 2) w) {s : E} (hs : s ≠ 0) :
    LinearIndependent (ZMod 2) (fun i => s * w i) := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro c hc
  apply hw
  have : s * ∑ i, c i • w i = 0 := by
    rw [← hc, Finset.mul_sum]
    simp only [mul_smul_comm]
  exact (mul_eq_zero.mp this).resolve_left hs

end Tools

section Binprove
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

abbrev TIdx := Fin 8 × Fin 2 × Fin 2 × Fin 2

def tower (A t1 t2 t3 : K) (p : TIdx) : K := A ^ (p.1 : ℕ) * t1 ^ (p.2.1 : ℕ) * t2 ^ (p.2.2.1 : ℕ) * t3 ^ (p.2.2.2 : ℕ)

def plane (t1 t2 : K) (i : ℕ) : K := t1 ^ (i % 2) * t2 ^ (i / 2 % 2)

def kappa (A t1 t2 : K) (Y : E) (i : Fin 32) : E :=
  if (i : ℕ) < 4 then algebraMap K E (plane t1 t2 i)
  else if (i : ℕ) = 4 then algebraMap K E (emb A 0x20 + emb A 0x08 * t1)
  else if 16 ≤ (i : ℕ) then
    Y * algebraMap K E (plane t1 t2 (((i : ℕ) - 16) / 4) * emb A ((1 : UInt8) <<< UInt8.ofNat (2 * ((i : ℕ) % 4))))
  else 0

def rt0 (t3 : K) : E := algebraMap K E (t3 * (t3 + 1)⁻¹)

def eq0 (t3 : K) (b : Fin 2) : E := if b = 0 then 1 + rt0 t3 else rt0 t3

abbrev WIdx := Fin 2 × ((Fin 5 × Fin 5) ⊕ (Fin 16 × Fin 2))

def weight (A t1 t2 t3 : K) (Y : E) : WIdx → E
  | (b, .inl (y, x)) => eq0 t3 b * kappa A t1 t2 Y ⟨y, by omega⟩ * algebraMap K E (emb A (GAMMA x))
  | (b, .inr (g, j)) => eq0 t3 b * kappa A t1 t2 Y ⟨16 + g, by omega⟩ *
      (if j = 0 then 1 else algebraMap K E (emb A ALPHA))

def chiK (A t1 t2 : K) (y x : Fin 5) : K :=
  (if (y : ℕ) < 4 then plane t1 t2 y else A ^ 5 + A ^ 3 * t1) * A ^ (x : ℕ)

def chiMask (y x : Fin 5) : ℕ :=
  if (y : ℕ) < 4 then 2 ^ (8 * (y : ℕ) + x) else (![0x0820, 0x1040, 0x2080, 0x401b, 0x8036] : Fin 5 → ℕ) x

def chiDual (y x : Fin 5) : ℕ :=
  if (y : ℕ) = 4 then (![0x8020, 0x40, 0x80, 0x4000, 0x8000] : Fin 5 → ℕ) x
  else if (y : ℕ) = 0 then (![0x4001, 0xc002, 0x8004, 0x4008, 0xc010] : Fin 5 → ℕ) x
  else if (y : ℕ) = 1 then (![0x100, 0x200, 0x400, 0x8820, 0x1040] : Fin 5 → ℕ) x
  else 2 ^ (8 * (y : ℕ) + x)

def pos (p : Fin 8 × Fin 2 × Fin 2) : ℕ := 8 * ((p.2.1 : ℕ) + 2 * p.2.2) + p.1
def tb (n i : ℕ) : ZMod 2 := if n.testBit i then 1 else 0

theorem chi_cert : ∀ i j : Fin 5 × Fin 5,
    ∑ p : Fin 8 × Fin 2 × Fin 2, tb (chiMask i.1 i.2) (pos p) * tb (chiDual j.1 j.2) (pos p) = if i = j then 1 else 0 := by
  decide +kernel

variable [Algebra (ZMod 2) K] [CharP K 2]

theorem chiK_expand {A : K} (hA : IsAesRoot A) (t1 t2 : K) (y x : Fin 5) :
    chiK A t1 t2 y x = ∑ p : Fin 8 × Fin 2 × Fin 2,
      tb (chiMask y x) (pos p) • (A ^ (p.1 : ℕ) * t1 ^ (p.2.1 : ℕ) * t2 ^ (p.2.2 : ℕ)) := by
  have h2 : (2 : K) = 0 := two_eq
  unfold IsAesRoot at hA
  fin_cases y <;> fin_cases x <;>
    simp (config := { decide := true }) [chiK, plane, chiMask, pos, tb, Fintype.sum_prod_type, Fin.sum_univ_eight,
      Fin.sum_univ_two] <;>
    first
      | ring1
      | linear_combination hA - (A ^ 4 + A ^ 3 + A + 1) * h2
      | linear_combination A * hA - A * (A ^ 4 + A ^ 3 + A + 1) * h2

def chiM (j : Fin 2 × Fin 5 × Fin 5) (p : TIdx) : ZMod 2 :=
  if p.2.2.2 = j.1 then tb (chiMask j.2.1 j.2.2) (pos (p.1, p.2.1, p.2.2.1)) else 0
def chiN (p : TIdx) (j : Fin 2 × Fin 5 × Fin 5) : ZMod 2 :=
  if p.2.2.2 = j.1 then tb (chiDual j.2.1 j.2.2) (pos (p.1, p.2.1, p.2.2.1)) else 0

theorem chi_cert2 : ∀ i j, ∑ p : TIdx, chiM i p * chiN p j = if i = j then 1 else 0 := by
  rintro ⟨b, i⟩ ⟨b', j⟩
  have h := chi_cert i j
  simp only [Fintype.sum_prod_type] at h
  by_cases hb : b = b'
  · subst hb
    simp only [chiM, chiN, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, h, Prod.mk.injEq, true_and]
  · have : ∀ p : TIdx, chiM (b, i) p * chiN p (b', j) = 0 := by
      intro p
      simp only [chiM, chiN]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hb
      all_goals simp
    simp [this, hb]

theorem chi_weights_K {A t1 t2 t3 : K} (hA : IsAesRoot A) (hT : LinearIndependent (ZMod 2) (tower A t1 t2 t3)) :
    LinearIndependent (ZMod 2) (fun j : Fin 2 × Fin 5 × Fin 5 => t3 ^ (j.1 : ℕ) * chiK A t1 t2 j.2.1 j.2.2) := by
  have h := li_of_cert hT chiM chiN chi_cert2
  suffices e : (fun j : Fin 2 × Fin 5 × Fin 5 => t3 ^ (j.1 : ℕ) * chiK A t1 t2 j.2.1 j.2.2) =
      fun j => ∑ p, chiM j p • tower A t1 t2 t3 p by rw [e]; exact h
  funext j
  rw [chiK_expand hA]
  simp only [chiM, tower, Fintype.sum_prod_type, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.mul_sum, mul_smul_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  ring

def genIdx (j : Fin 2 × Fin 16 × Fin 2) : TIdx :=
  (⟨2 * ((j.2.1 : ℕ) % 4) + j.2.2, by omega⟩, ⟨(j.2.1 : ℕ) / 4 % 2, by omega⟩, ⟨(j.2.1 : ℕ) / 4 / 2 % 2, by omega⟩, j.1)

theorem genIdx_injective : Function.Injective genIdx := by
  rintro ⟨b, g, j⟩ ⟨b', g', j'⟩ h
  simp only [genIdx, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hg : g = g' := Fin.ext (by omega)
  have hj : j = j' := Fin.ext (by omega)
  rw [h4, hg, hj]

omit [Algebra (ZMod 2) K] [CharP K 2] in
theorem kappa_chi (A t1 t2 : K) (Y : E) (y x : Fin 5) :
    kappa A t1 t2 Y ⟨y, by omega⟩ * algebraMap K E (emb A (GAMMA x)) = algebraMap K E (chiK A t1 t2 y x) := by
  have e1 : emb A 0x20 = A ^ 5 := by simp (config := { decide := true }) [emb_lit, bit]
  have e2 : emb A 0x08 = A ^ 3 := by simp (config := { decide := true }) [emb_lit, bit]
  rw [emb_gamma]
  unfold kappa chiK
  by_cases hy : (y : ℕ) < 4
  · simp only [hy, if_true, map_mul]
  · have : (y : ℕ) = 4 := by omega
    simp only [this, lt_irrefl, if_false, if_true, map_mul, e1, e2]

omit [Algebra (ZMod 2) K] [CharP K 2] in
theorem kappa_gen (A t1 t2 : K) (Y : E) (g : Fin 16) :
    kappa A t1 t2 Y ⟨16 + g, by omega⟩ = Y * algebraMap K E (plane t1 t2 ((g : ℕ) / 4) * A ^ (2 * ((g : ℕ) % 4))) := by
  have e : ∀ m : Fin 4, emb A ((1 : UInt8) <<< UInt8.ofNat (2 * (m : ℕ))) = A ^ (2 * (m : ℕ)) := by
    intro m
    fin_cases m <;> simp (config := { decide := true }) [emb_lit, bit]
  have e' := e ⟨(g : ℕ) % 4, by omega⟩
  unfold kappa
  have h1 : ¬ (16 + (g : ℕ) < 4) := by omega
  have h2 : ¬ (16 + (g : ℕ) = 4) := by omega
  have h3 : 16 ≤ 16 + (g : ℕ) := by omega
  have h4 : (16 + (g : ℕ)) % 4 = (g : ℕ) % 4 := by omega
  simp only [h1, h2, h3, h4, if_false, if_true, Nat.add_sub_cancel_left, e']

omit [Algebra (ZMod 2) K] in
theorem eq0_eq {t3 : K} (h : t3 + 1 ≠ 0) (b : Fin 2) :
    (eq0 t3 b : E) = algebraMap K E (t3 + 1)⁻¹ * algebraMap K E (t3 ^ (b : ℕ)) := by
  have h2 : (2 : K) = 0 := two_eq
  have hi : (t3 + 1) * (t3 + 1)⁻¹ = 1 := mul_inv_cancel₀ h
  rw [← map_mul]
  fin_cases b
  · have : (t3 + 1)⁻¹ * t3 ^ 0 = 1 + t3 * (t3 + 1)⁻¹ := by linear_combination hi - (t3 * (t3 + 1)⁻¹) * h2
    simp only [eq0, rt0, Fin.zero_eta, if_true, this, map_add, map_one]
  · simp [eq0, rt0, mul_comm]

variable [Algebra (ZMod 2) E] [IsScalarTower (ZMod 2) K E]

theorem weights_independent {A t1 t2 t3 : K} {Y : E} (hA : IsAesRoot A)
    (hT : LinearIndependent (ZMod 2) (tower A t1 t2 t3)) (hY : LinearIndependent K ![(1 : E), Y]) :
    LinearIndependent (ZMod 2) (weight A t1 t2 t3 Y) := by
  have h31 : t3 + 1 ≠ 0 := by
    intro h
    have h1 : t3 = 1 := by
      have h2 : (2 : K) = 0 := two_eq
      linear_combination h - h2
    have := hT.injective (a₁ := (0, 0, 0, 1)) (a₂ := (0, 0, 0, 0)) (by simp [tower, h1])
    simp at this
  have hs : algebraMap K E (t3 + 1)⁻¹ ≠ 0 := by exact (_root_.map_ne_zero _).mpr (inv_ne_zero h31)
  have h := (li_scale (li_planes (chi_weights_K hA hT) (hT.comp genIdx genIdx_injective) hY) hs).comp
    (Equiv.prodSumDistrib (Fin 2) (Fin 5 × Fin 5) (Fin 16 × Fin 2)) (Equiv.injective _)
  convert h using 1
  funext ⟨b, w⟩
  rcases w with ⟨y, x⟩ | ⟨g, j⟩
  · simp only [weight, Function.comp, Equiv.prodSumDistrib_apply_left, Sum.elim_inl]
    rw [mul_assoc, kappa_chi, eq0_eq h31, map_mul, mul_assoc]
  · simp only [weight, Function.comp, Equiv.prodSumDistrib_apply_right, Sum.elim_inr]
    rw [kappa_gen, eq0_eq h31, emb_alpha]
    have hj : (if j = 0 then (1 : E) else algebraMap K E A) = algebraMap K E (A ^ (j : ℕ)) := by
      fin_cases j <;> simp
    rw [hj]
    simp only [tower, genIdx, plane, map_mul, map_pow, pow_add]
    ring

end Binprove

end Aggregate.Circuit.Chi
