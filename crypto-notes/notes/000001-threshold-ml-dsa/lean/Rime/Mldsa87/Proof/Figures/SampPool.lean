import Rime.Proof.Lemmas.Sampler.Pool

open scoped BigOperators
open Finset Polynomial

namespace Rime.Mldsa87.Samp.Pool
open Rime.Lemmas.Sampler.Pool (X_pow_sub_ne vander3 poly coeff_poly coeffs_zero cN cN_high)

def iA (t : Fin 60) : Fin 357 := ⟨t, by omega⟩
def iS (g : Fin 60) (t : Fin 60) : Fin 357 := ⟨60 + g + t, by omega⟩
def iT (g : Fin 60) (t : Fin 60) : Fin 357 := ⟨179 + 2 * g + t, by omega⟩

def L (g : Fin 60) : (Fin 357 → ZMod 2) →ₗ[ZMod 2] (Fin 60 → ZMod 2) where
  toFun p t := p (iA t) + p (iS g t) + p (iT g t)
  map_add' p q := by funext t; simp only [Pi.add_apply]; ring
  map_smul' c p := by funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def M3 (gs : Fin 3 → Fin 60) : (Fin 357 → ZMod 2) →ₗ[ZMod 2] (Fin 3 × Fin 60 → ZMod 2) where
  toFun p it := L (gs it.1) p it.2
  map_add' p q := by funext it; simp only [map_add, Pi.add_apply]
  map_smul' c p := by funext it; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

theorem sum_shift (c : Fin 60 → ZMod 2) (k : ℕ) (f : Fin 60 → Fin 357) (hf : ∀ t, (f t : ℕ) = k + t)
    (J : Fin 357) :
    ∑ t, (Pi.single J (1 : ZMod 2) : Fin 357 → ZMod 2) (f t) * c t = if k ≤ J then cN c (J - k) else 0 := by
  by_cases hk : k ≤ (J : ℕ) ∧ (J : ℕ) - k < 60
  · rw [Fintype.sum_eq_single ⟨J - k, hk.2⟩]
    · have hfJ : f ⟨J - k, hk.2⟩ = J := Fin.ext (by rw [hf]; show k + ((J : ℕ) - k) = J; omega)
      rw [hfJ, Pi.single_eq_same, one_mul, if_pos hk.1]
      unfold cN; rw [dif_pos hk.2]
    · intro t ht
      have hne : f t ≠ J := by
        intro e
        apply ht
        apply Fin.ext
        have := congrArg Fin.val e
        rw [hf] at this
        show (t : ℕ) = J - k
        omega
      rw [Pi.single_eq_of_ne hne, zero_mul]
  · rw [Finset.sum_eq_zero]
    · split_ifs with h1
      · rw [cN_high]; omega
      · rfl
    · intro t _
      have hne : f t ≠ J := by
        intro e
        have := congrArg Fin.val e
        rw [hf] at this
        have := t.isLt
        omega
      rw [Pi.single_eq_of_ne hne, zero_mul]

def term (c : Fin 60 → ZMod 2) (g j : ℕ) : ZMod 2 :=
  (if 0 ≤ j then cN c (j - 0) else 0) + (if 60 + g ≤ j then cN c (j - (60 + g)) else 0)
    + (if 179 + 2 * g ≤ j then cN c (j - (179 + 2 * g)) else 0)

theorem L_single (g : Fin 60) (J : Fin 357) (c : Fin 60 → ZMod 2) :
    ∑ t, L g (Pi.single J 1) t * c t = term c g J := by
  have e : ∀ t, L g (Pi.single J 1) t * c t = (Pi.single J (1 : ZMod 2) : Fin 357 → ZMod 2) (iA t) * c t
      + (Pi.single J (1 : ZMod 2) : Fin 357 → ZMod 2) (iS g t) * c t
      + (Pi.single J (1 : ZMod 2) : Fin 357 → ZMod 2) (iT g t) * c t := by
    intro t; simp only [L, LinearMap.coe_mk, AddHom.coe_mk]; ring
  simp only [e, Finset.sum_add_distrib]
  rw [sum_shift c 0 iA (fun t => by simp [iA]) J, sum_shift c (60 + g) (iS g) (fun t => by simp [iS]) J,
    sum_shift c (179 + 2 * g) (iT g) (fun t => by simp [iT]) J]
  rfl

theorem termA (c : Fin 60 → ZMod 2) (g j : ℕ) (hj : j < 60) : term c g j = cN c j := by
  unfold term
  rw [if_pos (Nat.zero_le _), if_neg (by omega), if_neg (by omega), Nat.sub_zero, add_zero, add_zero]

theorem termS (c : Fin 60 → ZMod 2) (g j : ℕ) (hg : g < 60) (h1 : 60 ≤ j) (h2 : j < 179) :
    term c g j = if g ≤ j - 60 then cN c (j - 60 - g) else 0 := by
  unfold term
  rw [if_pos (Nat.zero_le _), Nat.sub_zero, cN_high c j h1, if_neg (show ¬ (179 + 2 * g ≤ j) by omega),
    add_zero, zero_add]
  by_cases h : g ≤ j - 60
  · rw [if_pos (show 60 + g ≤ j by omega), if_pos h, show j - (60 + g) = j - 60 - g by omega]
  · rw [if_neg (show ¬ (60 + g ≤ j) by omega), if_neg h]

theorem termT (c : Fin 60 → ZMod 2) (g j : ℕ) (hg : g < 60) (h1 : 179 ≤ j) :
    term c g j = if 2 * g ≤ j - 179 then cN c (j - 179 - 2 * g) else 0 := by
  unfold term
  rw [if_pos (Nat.zero_le _), Nat.sub_zero, cN_high c j (by omega), if_pos (show 60 + g ≤ j by omega),
    cN_high c (j - (60 + g)) (by omega), zero_add, zero_add]
  by_cases h : 2 * g ≤ j - 179
  · rw [if_pos (show 179 + 2 * g ≤ j by omega), if_pos h, show j - (179 + 2 * g) = j - 179 - 2 * g by omega]
  · rw [if_neg (show ¬ (179 + 2 * g ≤ j) by omega), if_neg h]

theorem M3_surjective (gs : Fin 3 → Fin 60) (hg : Function.Injective gs) : Function.Surjective (M3 gs) := by
  by_contra hns
  have hlt : LinearMap.range (M3 gs) < ⊤ :=
    lt_top_iff_ne_top.2 fun h => hns (LinearMap.range_eq_top.1 h)
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  have hz : ∀ p, φ (M3 gs p) = 0 := fun p => by
    have h1 : φ (M3 gs p) ∈ (LinearMap.range (M3 gs)).map φ :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self _ p)
    rw [hφ] at h1
    exact (Submodule.mem_bot _).1 h1
  let c : Fin 3 × Fin 60 → ZMod 2 := fun it => φ fun j => if it = j then 1 else 0
  have hrep : ∀ w, φ w = ∑ it, w it * c it := fun w => by
    rw [LinearMap.pi_apply_eq_sum_univ φ w]; rfl
  have heq : ∀ J : Fin 357, ∑ i : Fin 3, term (fun t => c (i, t)) (gs i) J = 0 := by
    intro J
    have h0 := hz (Pi.single J 1)
    rw [hrep, Fintype.sum_prod_type] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← L_single]
    rfl
  have heqN : ∀ j (hj : j < 357), ∑ i : Fin 3, term (fun t => c (i, t)) (gs i) j = 0 :=
    fun j hj => heq ⟨j, hj⟩
  set c0 := cN fun t => c (0, t)
  set c1 := cN fun t => c (1, t)
  set c2 := cN fun t => c (2, t)
  have g01 : ((gs 0 : Fin 60) : ℕ) ≠ gs 1 := fun e => absurd (hg (Fin.ext e)) (by decide)
  have g02 : ((gs 0 : Fin 60) : ℕ) ≠ gs 2 := fun e => absurd (hg (Fin.ext e)) (by decide)
  have g12 : ((gs 1 : Fin 60) : ℕ) ≠ gs 2 := fun e => absurd (hg (Fin.ext e)) (by decide)
  have lt0 := (gs 0).isLt
  have lt1 := (gs 1).isLt
  have lt2 := (gs 2).isLt
  have hA : ∀ n, c0 n + c1 n + c2 n = 0 := by
    intro n
    by_cases hn : n < 60
    · have := heqN n (by omega)
      simp only [Fin.sum_univ_three] at this
      rwa [termA _ _ _ hn, termA _ _ _ hn, termA _ _ _ hn] at this
    · simp [c0, c1, c2, cN_high _ n (by omega)]
  have hS : ∀ s, (if (gs 0 : ℕ) ≤ s then c0 (s - gs 0) else 0) + (if (gs 1 : ℕ) ≤ s then c1 (s - gs 1) else 0)
      + (if (gs 2 : ℕ) ≤ s then c2 (s - gs 2) else 0) = 0 := by
    intro s
    by_cases hs : s ≤ 118
    · have := heqN (60 + s) (by omega)
      simp only [Fin.sum_univ_three] at this
      rw [termS _ _ (60 + s) lt0 (by omega) (by omega), termS _ _ (60 + s) lt1 (by omega) (by omega),
        termS _ _ (60 + s) lt2 (by omega) (by omega)] at this
      simp only [Nat.add_sub_cancel_left] at this
      exact this
    · have e0 : c0 (s - gs 0) = 0 := cN_high _ _ (by omega)
      have e1 : c1 (s - gs 1) = 0 := cN_high _ _ (by omega)
      have e2 : c2 (s - gs 2) = 0 := cN_high _ _ (by omega)
      simp [e0, e1, e2]
  have hT : ∀ u, (if 2 * (gs 0 : ℕ) ≤ u then c0 (u - 2 * gs 0) else 0)
      + (if 2 * (gs 1 : ℕ) ≤ u then c1 (u - 2 * gs 1) else 0)
      + (if 2 * (gs 2 : ℕ) ≤ u then c2 (u - 2 * gs 2) else 0) = 0 := by
    intro u
    by_cases hu : u ≤ 177
    · have := heqN (179 + u) (by omega)
      simp only [Fin.sum_univ_three] at this
      rw [termT _ _ (179 + u) lt0 (by omega), termT _ _ (179 + u) lt1 (by omega),
        termT _ _ (179 + u) lt2 (by omega)] at this
      simp only [Nat.add_sub_cancel_left] at this
      exact this
    · have e0 : c0 (u - 2 * gs 0) = 0 := cN_high _ _ (by omega)
      have e1 : c1 (u - 2 * gs 1) = 0 := cN_high _ _ (by omega)
      have e2 : c2 (u - 2 * gs 2) = 0 := cN_high _ _ (by omega)
      simp [e0, e1, e2]
  obtain ⟨z0, z1, z2⟩ := Lemmas.Sampler.Pool.coeffs_zero c0 c1 c2 (cN_high _) (cN_high _) (cN_high _) g01 g02 g12 hA hS hT
  apply hφ0
  refine LinearMap.ext fun w => ?_
  rw [hrep, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun it _ => ?_
  have hc : c it = 0 := by
    obtain ⟨i, t⟩ := it
    have key : cN (fun t => c (i, t)) t = 0 := by
      fin_cases i
      · exact z0 t
      · exact z1 t
      · exact z2 t
    simpa [cN, t.isLt] using key
  rw [hc, mul_zero]

def LT (T : Finset (Fin 60)) : (Fin 357 → ZMod 2) →ₗ[ZMod 2] (T → Fin 60 → ZMod 2) :=
  LinearMap.pi fun g => L g.1

theorem LT_surjective (T : Finset (Fin 60)) (hT : T.card ≤ 3) : Function.Surjective (LT T) := by
  obtain ⟨T', hTT', hT'⟩ := Finset.exists_superset_card_eq hT (by rw [Fintype.card_fin]; omega)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT'
  let gs : Fin 3 → Fin 60 := ![a, b, c]
  have hgs : Function.Injective gs := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [gs]
  intro w
  let z : Fin 3 × Fin 60 → ZMod 2 := fun it => if h : gs it.1 ∈ T then w ⟨gs it.1, h⟩ it.2 else 0
  obtain ⟨p, hp⟩ := M3_surjective gs hgs z
  refine ⟨p, ?_⟩
  funext g t
  have hg : g.1 ∈ ({a, b, c} : Finset (Fin 60)) := hTT' g.2
  have key : ∃ i, gs i = g.1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
  obtain ⟨i, hi⟩ := key
  have := congrFun hp (i, t)
  simp only [M3, LinearMap.coe_mk, AddHom.coe_mk] at this
  simp only [LT, LinearMap.pi_apply]
  rw [← hi, this]
  simp only [z, hi, dif_pos g.2]

set_option maxRecDepth 20000 in
theorem LT_fiber (T : Finset (Fin 60)) (hT : T.card ≤ 3) (y : T → Fin 60 → ZMod 2) :
    (univ.filter fun q => LT T q = y).card = 2 ^ (357 - 60 * T.card) := by
  classical
  have hsurj := LT_surjective T hT
  have hall : ∀ y' : T → Fin 60 → ZMod 2,
      (univ.filter fun q => LT T q = y').card = (univ.filter fun q => LT T q = y).card := by
    intro y'
    exact AddMonoidHom.card_fiber_eq_of_mem_range (LT T).toAddMonoidHom (hsurj y') (hsurj y)
  have htot : (univ : Finset (Fin 357 → ZMod 2)).card =
      ∑ y' : T → Fin 60 → ZMod 2, (univ.filter fun q => LT T q = y').card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := LT T) (t := univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.sum_congr rfl (fun y' _ => hall y'), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.card_univ] at htot
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_coe] at htot
  have h60 : 60 * T.card ≤ 357 := by omega
  have e : (2 : ℕ) ^ 357 = 2 ^ (357 - 60 * T.card) * (2 ^ 60) ^ T.card := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [e] at htot
  have hpos : 0 < (2 ^ 60 : ℕ) ^ T.card := by positivity
  exact Nat.eq_of_mul_eq_mul_left hpos (htot.symm.trans (mul_comm _ _))

end Rime.Mldsa87.Samp.Pool
