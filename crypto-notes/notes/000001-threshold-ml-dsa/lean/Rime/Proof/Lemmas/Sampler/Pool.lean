import Rime.Proof.Lemmas.Sampler.Stmt

open scoped BigOperators
open Finset Polynomial

namespace Rime.Lemmas.Sampler.Pool

theorem X_pow_sub_ne {g h : ℕ} (hgh : g ≠ h) : (X ^ g - X ^ h : (ZMod 2)[X]) ≠ 0 := by
  intro e
  have := congrArg (fun p : (ZMod 2)[X] => p.coeff g) e
  simp [coeff_X_pow, hgh] at this

theorem vander3 {P1 P2 P3 : (ZMod 2)[X]} {g1 g2 g3 : ℕ} (h12 : g1 ≠ g2) (h13 : g1 ≠ g3) (h23 : g2 ≠ g3)
    (e0 : P1 + P2 + P3 = 0) (e1 : X ^ g1 * P1 + X ^ g2 * P2 + X ^ g3 * P3 = 0)
    (e2 : X ^ (2 * g1) * P1 + X ^ (2 * g2) * P2 + X ^ (2 * g3) * P3 = 0) :
    P1 = 0 ∧ P2 = 0 ∧ P3 = 0 := by
  have q1 : (X ^ g1 : (ZMod 2)[X]) ^ 2 = X ^ (2 * g1) := by rw [← pow_mul, mul_comm]
  have q2 : (X ^ g2 : (ZMod 2)[X]) ^ 2 = X ^ (2 * g2) := by rw [← pow_mul, mul_comm]
  have q3 : (X ^ g3 : (ZMod 2)[X]) ^ 2 = X ^ (2 * g3) := by rw [← pow_mul, mul_comm]
  rw [← q1, ← q2, ← q3] at e2
  set a : (ZMod 2)[X] := X ^ g1
  set b : (ZMod 2)[X] := X ^ g2
  set c : (ZMod 2)[X] := X ^ g3
  have f1 : (a - b) * (a - c) * P1 = 0 := by linear_combination e2 - (b + c) * e1 + b * c * e0
  have f2 : (b - a) * (b - c) * P2 = 0 := by linear_combination e2 - (a + c) * e1 + a * c * e0
  have f3 : (c - a) * (c - b) * P3 = 0 := by linear_combination e2 - (a + b) * e1 + a * b * e0
  have nab := X_pow_sub_ne h12
  have nac := X_pow_sub_ne h13
  have nbc := X_pow_sub_ne h23
  have nba := X_pow_sub_ne h12.symm
  have nca := X_pow_sub_ne h13.symm
  have ncb := X_pow_sub_ne h23.symm
  refine ⟨?_, ?_, ?_⟩
  · rcases mul_eq_zero.1 f1 with h | h
    · rcases mul_eq_zero.1 h with h | h <;> contradiction
    · exact h
  · rcases mul_eq_zero.1 f2 with h | h
    · rcases mul_eq_zero.1 h with h | h <;> contradiction
    · exact h
  · rcases mul_eq_zero.1 f3 with h | h
    · rcases mul_eq_zero.1 h with h | h <;> contradiction
    · exact h

noncomputable def poly (c : ℕ → ZMod 2) : (ZMod 2)[X] := ∑ n ∈ range 60, C (c n) * X ^ n

theorem coeff_poly (c : ℕ → ZMod 2) (hc : ∀ n, 60 ≤ n → c n = 0) (n : ℕ) : (poly c).coeff n = c n := by
  unfold poly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < 60
  · rw [Finset.sum_eq_single n (fun b _ hb => by rw [if_neg (Ne.symm hb)]) (fun h => absurd (mem_range.2 hn) h),
      if_pos rfl]
  · rw [hc n (by omega), Finset.sum_eq_zero]
    intro b hb
    rw [if_neg]
    have := mem_range.1 hb
    omega

theorem coeffs_zero (c0 c1 c2 : ℕ → ZMod 2) (z0 : ∀ n, 60 ≤ n → c0 n = 0) (z1 : ∀ n, 60 ≤ n → c1 n = 0)
    (z2 : ∀ n, 60 ≤ n → c2 n = 0) {g1 g2 g3 : ℕ} (h12 : g1 ≠ g2) (h13 : g1 ≠ g3) (h23 : g2 ≠ g3)
    (hA : ∀ n, c0 n + c1 n + c2 n = 0)
    (hS : ∀ s, (if g1 ≤ s then c0 (s - g1) else 0) + (if g2 ≤ s then c1 (s - g2) else 0)
      + (if g3 ≤ s then c2 (s - g3) else 0) = 0)
    (hT : ∀ u, (if 2 * g1 ≤ u then c0 (u - 2 * g1) else 0) + (if 2 * g2 ≤ u then c1 (u - 2 * g2) else 0)
      + (if 2 * g3 ≤ u then c2 (u - 2 * g3) else 0) = 0) :
    (∀ n, c0 n = 0) ∧ (∀ n, c1 n = 0) ∧ (∀ n, c2 n = 0) := by
  have e0 : poly c0 + poly c1 + poly c2 = 0 := by
    ext n; simp only [coeff_add, coeff_poly _ z0, coeff_poly _ z1, coeff_poly _ z2, coeff_zero, hA]
  have e1 : X ^ g1 * poly c0 + X ^ g2 * poly c1 + X ^ g3 * poly c2 = 0 := by
    ext n; simp only [coeff_add, coeff_X_pow_mul', coeff_poly _ z0, coeff_poly _ z1, coeff_poly _ z2,
      coeff_zero, hS]
  have e2 : X ^ (2 * g1) * poly c0 + X ^ (2 * g2) * poly c1 + X ^ (2 * g3) * poly c2 = 0 := by
    ext n; simp only [coeff_add, coeff_X_pow_mul', coeff_poly _ z0, coeff_poly _ z1, coeff_poly _ z2,
      coeff_zero, hT]
  obtain ⟨p0, p1, p2⟩ := vander3 h12 h13 h23 e0 e1 e2
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [← coeff_poly c0 z0 n, p0, coeff_zero]
  · rw [← coeff_poly c1 z1 n, p1, coeff_zero]
  · rw [← coeff_poly c2 z2 n, p2, coeff_zero]

def iA (t : Fin 60) : Fin 309 := ⟨t, by omega⟩
def iS (g : Fin 44) (t : Fin 60) : Fin 309 := ⟨60 + g + t, by omega⟩
def iT (g : Fin 44) (t : Fin 60) : Fin 309 := ⟨163 + 2 * g + t, by omega⟩

def L (g : Fin 44) : (Fin 309 → ZMod 2) →ₗ[ZMod 2] (Fin 60 → ZMod 2) where
  toFun p t := p (iA t) + p (iS g t) + p (iT g t)
  map_add' p q := by funext t; simp only [Pi.add_apply]; ring
  map_smul' c p := by funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def M3 (gs : Fin 3 → Fin 44) : (Fin 309 → ZMod 2) →ₗ[ZMod 2] (Fin 3 × Fin 60 → ZMod 2) where
  toFun p it := L (gs it.1) p it.2
  map_add' p q := by funext it; simp only [map_add, Pi.add_apply]
  map_smul' c p := by funext it; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

def cN (c : Fin 60 → ZMod 2) (n : ℕ) : ZMod 2 := if h : n < 60 then c ⟨n, h⟩ else 0

theorem cN_high (c : Fin 60 → ZMod 2) (n : ℕ) (h : 60 ≤ n) : cN c n = 0 := by
  unfold cN; rw [dif_neg (by omega)]

theorem sum_shift (c : Fin 60 → ZMod 2) (k : ℕ) (f : Fin 60 → Fin 309) (hf : ∀ t, (f t : ℕ) = k + t)
    (J : Fin 309) :
    ∑ t, (Pi.single J (1 : ZMod 2) : Fin 309 → ZMod 2) (f t) * c t = if k ≤ J then cN c (J - k) else 0 := by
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
    + (if 163 + 2 * g ≤ j then cN c (j - (163 + 2 * g)) else 0)

theorem L_single (g : Fin 44) (J : Fin 309) (c : Fin 60 → ZMod 2) :
    ∑ t, L g (Pi.single J 1) t * c t = term c g J := by
  have e : ∀ t, L g (Pi.single J 1) t * c t = (Pi.single J (1 : ZMod 2) : Fin 309 → ZMod 2) (iA t) * c t
      + (Pi.single J (1 : ZMod 2) : Fin 309 → ZMod 2) (iS g t) * c t
      + (Pi.single J (1 : ZMod 2) : Fin 309 → ZMod 2) (iT g t) * c t := by
    intro t; simp only [L, LinearMap.coe_mk, AddHom.coe_mk]; ring
  simp only [e, Finset.sum_add_distrib]
  rw [sum_shift c 0 iA (fun t => by simp [iA]) J, sum_shift c (60 + g) (iS g) (fun t => by simp [iS]) J,
    sum_shift c (163 + 2 * g) (iT g) (fun t => by simp [iT]) J]
  rfl

theorem termA (c : Fin 60 → ZMod 2) (g j : ℕ) (hj : j < 60) : term c g j = cN c j := by
  unfold term
  rw [if_pos (Nat.zero_le _), if_neg (by omega), if_neg (by omega), Nat.sub_zero, add_zero, add_zero]

theorem termS (c : Fin 60 → ZMod 2) (g j : ℕ) (hg : g < 44) (h1 : 60 ≤ j) (h2 : j < 163) :
    term c g j = if g ≤ j - 60 then cN c (j - 60 - g) else 0 := by
  unfold term
  rw [if_pos (Nat.zero_le _), Nat.sub_zero, cN_high c j h1, if_neg (show ¬ (163 + 2 * g ≤ j) by omega),
    add_zero, zero_add]
  by_cases h : g ≤ j - 60
  · rw [if_pos (show 60 + g ≤ j by omega), if_pos h, show j - (60 + g) = j - 60 - g by omega]
  · rw [if_neg (show ¬ (60 + g ≤ j) by omega), if_neg h]

theorem termT (c : Fin 60 → ZMod 2) (g j : ℕ) (hg : g < 44) (h1 : 163 ≤ j) :
    term c g j = if 2 * g ≤ j - 163 then cN c (j - 163 - 2 * g) else 0 := by
  unfold term
  rw [if_pos (Nat.zero_le _), Nat.sub_zero, cN_high c j (by omega), if_pos (show 60 + g ≤ j by omega),
    cN_high c (j - (60 + g)) (by omega), zero_add, zero_add]
  by_cases h : 2 * g ≤ j - 163
  · rw [if_pos (show 163 + 2 * g ≤ j by omega), if_pos h, show j - (163 + 2 * g) = j - 163 - 2 * g by omega]
  · rw [if_neg (show ¬ (163 + 2 * g ≤ j) by omega), if_neg h]

theorem M3_surjective (gs : Fin 3 → Fin 44) (hg : Function.Injective gs) : Function.Surjective (M3 gs) := by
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
  have heq : ∀ J : Fin 309, ∑ i : Fin 3, term (fun t => c (i, t)) (gs i) J = 0 := by
    intro J
    have h0 := hz (Pi.single J 1)
    rw [hrep, Fintype.sum_prod_type] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← L_single]
    rfl
  have heqN : ∀ j (hj : j < 309), ∑ i : Fin 3, term (fun t => c (i, t)) (gs i) j = 0 :=
    fun j hj => heq ⟨j, hj⟩
  set c0 := cN fun t => c (0, t)
  set c1 := cN fun t => c (1, t)
  set c2 := cN fun t => c (2, t)
  have g01 : ((gs 0 : Fin 44) : ℕ) ≠ gs 1 := fun e => absurd (hg (Fin.ext e)) (by decide)
  have g02 : ((gs 0 : Fin 44) : ℕ) ≠ gs 2 := fun e => absurd (hg (Fin.ext e)) (by decide)
  have g12 : ((gs 1 : Fin 44) : ℕ) ≠ gs 2 := fun e => absurd (hg (Fin.ext e)) (by decide)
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
    by_cases hs : s ≤ 102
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
    by_cases hu : u ≤ 145
    · have := heqN (163 + u) (by omega)
      simp only [Fin.sum_univ_three] at this
      rw [termT _ _ (163 + u) lt0 (by omega), termT _ _ (163 + u) lt1 (by omega),
        termT _ _ (163 + u) lt2 (by omega)] at this
      simp only [Nat.add_sub_cancel_left] at this
      exact this
    · have e0 : c0 (u - 2 * gs 0) = 0 := cN_high _ _ (by omega)
      have e1 : c1 (u - 2 * gs 1) = 0 := cN_high _ _ (by omega)
      have e2 : c2 (u - 2 * gs 2) = 0 := cN_high _ _ (by omega)
      simp [e0, e1, e2]
  obtain ⟨z0, z1, z2⟩ := coeffs_zero c0 c1 c2 (cN_high _) (cN_high _) (cN_high _) g01 g02 g12 hA hS hT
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

def LT (T : Finset (Fin 44)) : (Fin 309 → ZMod 2) →ₗ[ZMod 2] (T → Fin 60 → ZMod 2) :=
  LinearMap.pi fun g => L g.1

theorem LT_surjective (T : Finset (Fin 44)) (hT : T.card ≤ 3) : Function.Surjective (LT T) := by
  obtain ⟨T', hTT', hT'⟩ := Finset.exists_superset_card_eq hT (by rw [Fintype.card_fin]; omega)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT'
  let gs : Fin 3 → Fin 44 := ![a, b, c]
  have hgs : Function.Injective gs := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [gs]
  intro w
  let z : Fin 3 × Fin 60 → ZMod 2 := fun it => if h : gs it.1 ∈ T then w ⟨gs it.1, h⟩ it.2 else 0
  obtain ⟨p, hp⟩ := M3_surjective gs hgs z
  refine ⟨p, ?_⟩
  funext g t
  have hg : g.1 ∈ ({a, b, c} : Finset (Fin 44)) := hTT' g.2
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
theorem LT_fiber (T : Finset (Fin 44)) (hT : T.card ≤ 3) (y : T → Fin 60 → ZMod 2) :
    (univ.filter fun q => LT T q = y).card = 2 ^ (309 - 60 * T.card) := by
  classical
  have hsurj := LT_surjective T hT
  have hall : ∀ y' : T → Fin 60 → ZMod 2,
      (univ.filter fun q => LT T q = y').card = (univ.filter fun q => LT T q = y).card := by
    intro y'
    exact AddMonoidHom.card_fiber_eq_of_mem_range (LT T).toAddMonoidHom (hsurj y') (hsurj y)
  have htot : (univ : Finset (Fin 309 → ZMod 2)).card =
      ∑ y' : T → Fin 60 → ZMod 2, (univ.filter fun q => LT T q = y').card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := LT T) (t := univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.sum_congr rfl (fun y' _ => hall y'), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.card_univ] at htot
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_coe] at htot
  have h60 : 60 * T.card ≤ 309 := by omega
  have e : (2 : ℕ) ^ 309 = 2 ^ (309 - 60 * T.card) * (2 ^ 60) ^ T.card := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [e] at htot
  have hpos : 0 < (2 ^ 60 : ℕ) ^ T.card := by positivity
  exact Nat.eq_of_mul_eq_mul_left hpos (htot.symm.trans (mul_comm _ _))

def bz (b : Bool) : ZMod 2 := if b then 1 else 0

def boolZ : Bool ≃ ZMod 2 where
  toFun := bz
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by fin_cases z <;> rfl

theorem bz_xor (a b : Bool) : bz (xor a b) = bz a + bz b := by cases a <;> cases b <;> decide

theorem bz_inj {a b : Bool} (h : bz a = bz b) : a = b := boolZ.injective h

def loV (g : Fin 44) (p : Fin 309 → Bool) : Fin 60 → Bool :=
  fun t => xor (xor (p (iA t)) (p (iS g t))) (p (iT g t))

theorem bz_loV (g : Fin 44) (p : Fin 309 → Bool) (t : Fin 60) :
    bz (loV g p t) = L g (fun j => bz (p j)) t := by
  simp only [loV, bz_xor, L, LinearMap.coe_mk, AddHom.coe_mk]

theorem pool_uniform (T : Finset (Fin 44)) (hT : T.card ≤ 3) (y : Fin 44 → Fin 60 → Bool) :
    (univ.filter fun p : Fin 309 → Bool => ∀ g ∈ T, loV g p = y g).card = 2 ^ (309 - 60 * T.card) := by
  classical
  let e : (Fin 309 → Bool) ≃ (Fin 309 → ZMod 2) := Equiv.arrowCongr (Equiv.refl _) boolZ
  let yz : T → Fin 60 → ZMod 2 := fun g t => bz (y g.1 t)
  rw [← LT_fiber T hT yz]
  apply Finset.card_equiv e
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    funext g t
    simp only [LT, LinearMap.pi_apply, yz]
    rw [← h g.1 g.2]
    exact (bz_loV g.1 p t).symm
  · intro h g hg
    funext t
    apply bz_inj
    have := congrFun (congrFun h ⟨g, hg⟩) t
    simp only [LT, LinearMap.pi_apply, yz] at this
    rw [bz_loV]
    exact this

set_option maxRecDepth 20000 in
theorem pool_sets (T : Finset (Fin 44)) (hT : T.card ≤ 3) (S : Fin 44 → Finset (Fin 60 → Bool)) :
    (univ.filter fun p : Fin 309 → Bool => ∀ g ∈ T, loV g p ∈ S g).card =
      2 ^ (309 - 60 * T.card) * ∏ g ∈ T, (S g).card := by
  classical
  let F : (Fin 309 → Bool) → (T → Fin 60 → Bool) := fun p g => loV g.1 p
  let PF : Finset (T → Fin 60 → Bool) := Fintype.piFinset fun g : T => S g.1
  have hset : (univ.filter fun p : Fin 309 → Bool => ∀ g ∈ T, loV g p ∈ S g) = univ.filter fun p => F p ∈ PF := by
    ext p; simp [F, PF, Fintype.mem_piFinset]
  rw [hset, Finset.card_eq_sum_card_fiberwise (s := univ.filter fun p => F p ∈ PF) (f := F) (t := PF)
    (fun p hp => Finset.mem_coe.2 (Finset.mem_filter.1 hp).2)]
  have hfib : ∀ yv ∈ PF, ((univ.filter fun p => F p ∈ PF).filter fun p => F p = yv).card = 2 ^ (309 - 60 * T.card) := by
    intro yv hyv
    let y : Fin 44 → Fin 60 → Bool := fun g => if h : g ∈ T then yv ⟨g, h⟩ else fun _ => false
    rw [← pool_uniform T hT y]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩ g hg
      show loV g p = (if h : g ∈ T then yv ⟨g, h⟩ else fun _ => false)
      rw [dif_pos hg, ← h]
    · intro h
      have hF : F p = yv := by
        funext g t
        have := congrFun (h g.1 g.2) t
        simpa [y, g.2, F] using this
      exact ⟨hF ▸ hyv, hF⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Fintype.card_piFinset, mul_comm]
  congr 1
  exact Finset.prod_coe_sort T fun g => (S g).card

end Rime.Lemmas.Sampler.Pool

namespace Rime.Lemmas.Sampler
open Rime.Lemmas.Sampler.Pool

theorem bitsum_lt (f : ℕ → Bool) (k : ℕ) :
    ((List.range k).map fun t => if f t then 2 ^ t else 0).sum < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have : (if f k then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> simp
    rw [pow_succ]; omega

theorem loOf_lt (X : ℕ → Bool) (g : ℕ) : loOf X g < 2 ^ 60 :=
  bitsum_lt (fun t => xor (xor (X (1980 + t)) (X (2040 + g + t))) (X (2143 + 2 * g + t))) 60

theorem div_split {hi lo : ℕ} (h : lo < 2 ^ 60) : (hi * 2 ^ 60 + lo) / 2 ^ 60 = hi := by
  rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]

theorem mod_split {hi lo : ℕ} (h : lo < 2 ^ 60) : (hi * 2 ^ 60 + lo) % 2 ^ 60 = lo := by
  rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem value_eq : ValueEq := by
  intro X b1 b2 g
  have hlo := loOf_lt X g
  simp only [value, val1, div_split hlo, mod_split hlo]

end Rime.Lemmas.Sampler
