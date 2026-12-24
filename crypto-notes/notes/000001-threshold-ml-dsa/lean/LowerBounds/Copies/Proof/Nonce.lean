import LowerBounds.Copies.Statement.Nonce
import Fips204.Proof.Ring
/-! # Proofs for one nonce under two challenges -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common Matrix Finset Polynomial
variable {S L : Type} [CommRing S] [CommRing L] {n : ℕ}

theorem scale_apply (a : Fin 256 → ℤ) (v : Vec n S) (j : Fin n) :
    (fun k => scale a v (finProdFinEquiv (j, k))) = negacyclic a *ᵥ fun e => v (finProdFinEquiv (j, e)) := by
  funext k
  have h1 : (finProdFinEquiv (j, k) : Fin (n * 256)).divNat = j :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, k))
  have h2 : (finProdFinEquiv (j, k) : Fin (n * 256)).modNat = k :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, k))
  simp only [scale, ringMul, h1, h2, mulVec, dotProduct, negacyclic]

theorem place (i : Fin (n * 256)) : finProdFinEquiv (i.divNat, i.modNat) = i := finProdFinEquiv.apply_symm_apply i

theorem scale_sub (c c' : Fin 256 → ℤ) (v : Vec n S) : scale c v - scale c' v = scale (c - c') v := by
  funext i
  simp only [scale, ringMul, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> push_cast <;> ring

theorem divide_scale {a : Fin 256 → ℤ} (h : IsUnit (negacyclic (S := S) a).det) (v : Vec n S) :
    divide a (scale a v) = v := by
  funext i
  simp only [divide, scale_apply, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec, place]

theorem cast_scale (a : Fin 256 → ℤ) (v : Vec n ℤ) : (fun i => ((scale a v i : ℤ) : S)) = scale a fun i => (v i : S) := by
  funext i
  simp only [scale, ringMul, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg, Int.cast_id]

/-- The value of a vector of coefficients at the point `r`. -/
def ev (f : S →+* L) (r : L) (v : Fin 256 → S) : L := ∑ k, f (v k) * r ^ k.val

/-- At a root of `X^256 + 1`, the value of a product is the product of the values. -/
theorem ev_mul (f : S →+* L) {r : L} (hr : r ^ 256 = -1) (a : Fin 256 → ℤ) (v : Fin 256 → S) :
    ev f r (negacyclic a *ᵥ v) = ev f r (fun k => (a k : S)) * ev f r v := by
  have col : ∀ e : Fin 256, ∑ k, f (negacyclic a k e) * r ^ k.val = ev f r (fun k => (a k : S)) * r ^ e.val := by
    intro e
    rw [ev, sum_mul, ← (Equiv.subRight e).sum_comp fun k => f (a k : S) * r ^ k.val * r ^ e.val]
    refine sum_congr rfl fun k _ => ?_
    simp only [negacyclic, Equiv.subRight_apply, mul_assoc, ← pow_add]
    split_ifs with h
    · rw [Fin.sub_val_of_le h, Nat.sub_add_cancel h]
    · have : (k - e).val + e.val = 256 + k.val := by
        have := k.isLt; have := e.isLt; have : k.val < e.val := not_le.1 h
        rw [Fin.sub_def]; simp only []; omega
      rw [this, pow_add, hr]; simp
  calc ev f r (negacyclic a *ᵥ v) = ∑ e, (∑ k, f (negacyclic a k e) * r ^ k.val) * f (v e) := by
        simp only [ev, mulVec, dotProduct, map_sum, map_mul, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun e _ => sum_congr rfl fun k _ => by ring
    _ = _ := by
        simp only [col]
        rw [ev.eq_def f r v, mul_sum]
        exact sum_congr rfl fun e _ => by ring

theorem ev_eq_eval (f : S →+* L) (r : L) (v : Fin 256 → S) :
    ev f r v = eval₂ f r (∑ k : Fin 256, monomial k.val (v k)) := by
  simp [ev, eval₂_finsetSum]

theorem poly_degree (v : Fin 256 → S) : (∑ k : Fin 256, monomial k.val (v k)).degree < 256 := by
  simpa [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt v

theorem poly_eq_zero {v : Fin 256 → S} (h : ∑ k : Fin 256, monomial k.val (v k) = 0) : v = 0 := by
  funext k
  have := congrArg (fun p => coeff p k.val) h
  simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using this

/-- A rational vector that vanishes at a primitive root of unity of order 512 is zero. -/
theorem eq_zero_of_ev {r : ℂ} (hr : IsPrimitiveRoot r 512) {v : Fin 256 → ℚ} (h : ev (algebraMap ℚ ℂ) r v = 0) :
    v = 0 := by
  by_contra hv
  have h1 := minpoly.degree_le_of_ne_zero ℚ r (p := ∑ k : Fin 256, monomial k.val (v k))
    (fun h0 => hv (poly_eq_zero h0)) (by rw [aeval_def, ← ev_eq_eval, h])
  rw [← cyclotomic_eq_minpoly_rat hr (by norm_num), degree_cyclotomic] at h1
  have h2 : Nat.totient 512 = 256 := by
    rw [show 512 = 2 ^ (8 + 1) by norm_num, Nat.totient_prime_pow_succ Nat.prime_two]; norm_num
  rw [h2] at h1
  exact absurd (poly_degree v) (not_lt.2 (by exact_mod_cast h1))

theorem det_ne_zero {a : Fin 256 → ℤ} (ha : a ≠ 0) : (negacyclic (S := ℚ) a).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  have hr := Complex.isPrimitiveRoot_exp 512 (by norm_num)
  have h1 : _ ^ 256 = (-1 : ℂ) := (hr.pow (by norm_num) (show 512 = 256 * 2 by norm_num)).eq_neg_one_of_two_right
  have h2 := ev_mul (algebraMap ℚ ℂ) h1 a v
  rw [h0, show ev (algebraMap ℚ ℂ) _ 0 = 0 by simp [ev]] at h2
  rcases mul_eq_zero.1 h2.symm with h3 | h3
  · exact ha (funext fun k => by simpa using congrFun (eq_zero_of_ev hr h3) k)
  · exact hv (eq_zero_of_ev hr h3)

theorem divide_cast {a : Fin 256 → ℤ} (ha : a ≠ 0) (s : Vec n ℤ) :
    divide a (fun i => ((scale a s i : ℤ) : ℚ)) = fun i => (s i : ℚ) := by
  rw [cast_scale, divide_scale (det_ne_zero ha).isUnit]

theorem nonceInt : NonceInt := fun n c c' y s h => by
  rw [extract, ← divide_cast (sub_ne_zero.2 h) s, ← scale_sub]
  simp

theorem abs_scale_le (a : Fin 256 → ℤ) (s : Vec n ℤ) (i : Fin (n * 256)) :
    |scale a s i| ≤ (∑ k, |a k|) * size s := by
  rw [sum_mul, ← (Equiv.subLeft i.modNat).sum_comp, scale, ringMul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  have : |s (finProdFinEquiv (i.divNat, e))| ≤ size s := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast le_sup (f := fun i => (s i).natAbs) (mem_univ _)
  rw [abs_mul]
  refine mul_le_mul ?_ this (abs_nonneg _) (abs_nonneg _)
  split_ifs <;> simp

theorem nonceShort : NonceShort := fun n c c' y s h hc hc' hs => by
  rw [extractMod, ← divide_cast (sub_ne_zero.2 h) s, add_sub_add_left_eq_sub, scale_sub]
  refine congrArg (divide (c - c')) (funext fun i => ?_)
  have h1 : scale (c - c') (modq s) i = ((scale (c - c') s i : ℤ) : Fq) := (congrFun (cast_scale _ s) i).symm
  have h2 : ∑ k, |(c - c') k| ≤ 98 :=
    (sum_le_sum fun k _ => abs_sub (c k) (c' k)).trans (by rw [sum_add_distrib]; omega)
  have h3 : |scale (c - c') s i| ≤ 98 * 42757 :=
    (abs_scale_le _ s i).trans (mul_le_mul h2 (by exact_mod_cast hs) (by positivity) (by norm_num))
  have h4 := abs_le.1 h3
  have h5 : ∀ x : ℤ, -(98 * 42757) ≤ x → x ≤ 98 * 42757 → (x : Fq).valMinAbs = x := fun x a b =>
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by simp only [q, Set.mem_Ioc]; omega⟩
  rw [centred, h1, h5 _ h4.1 h4.2]

theorem det_ne_zero_iff {F : Type} [Field F] {rt : Fin 256 → F} (hi : Function.Injective rt)
    (hp : ∀ m, rt m ^ 256 = -1) (a : Fin 256 → ℤ) : (negacyclic (S := F) a).det ≠ 0 ↔
    ∀ m, ev (RingHom.id F) (rt m) (fun k => (a k : F)) ≠ 0 := by
  constructor
  · intro h m h0
    have h1 := ev_mul (RingHom.id F) (hp m) a ((negacyclic a)⁻¹ *ᵥ Pi.single 0 1)
    rw [h0, mulVec_mulVec, mul_nonsing_inv _ h.isUnit, one_mulVec, zero_mul, ev, sum_eq_single 0] at h1
    · simp at h1
    · intro b _ hb; simp [hb]
    · simp
  · intro h h0
    obtain ⟨v, hv, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine hv (poly_eq_zero (eq_zero_of_degree_lt_of_eval_index_eq_zero univ (v := rt) hi.injOn
      (by simpa using poly_degree v) fun m _ => ?_))
    have h2 := ev_mul (RingHom.id F) (hp m) a v
    rw [h1, show ev (RingHom.id F) (rt m) 0 = 0 by simp [ev]] at h2
    have h3 := (mul_eq_zero.1 h2.symm).resolve_left (h m)
    rwa [ev_eq_eval, eval₂_id] at h3

theorem det_of_injective {F : Type} [Field F] (hn : 0 < n) {a : Fin 256 → ℤ}
    (h : Function.Injective fun s : Vec n F => scale a s) : (negacyclic (S := F) a).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h2 : scale a (fun i : Fin (n * 256) => v i.modNat) = scale a (0 : Vec n F) := by
    funext i
    have e1 := congrFun (scale_apply a (fun i : Fin (n * 256) => v i.modNat) i.divNat) i.modNat
    have e2 := congrFun (scale_apply a (0 : Vec n F) i.divNat) i.modNat
    simp only [place, Fips204.Ntt.modNat_pair] at e1 e2
    rw [e1, e2, h1]
    simp [mulVec, dotProduct]
  refine hv (funext fun k => ?_)
  simpa only [Fips204.Ntt.modNat_pair, Pi.zero_apply] using congrFun (h h2) (finProdFinEquiv (⟨0, hn⟩, k))

open Fips204.Ntt in
theorem nonceShare : NonceShare := fun n c c' hn => by
  intro free
  have hf : free ↔ (negacyclic (S := Fq) (c - c')).det ≠ 0 := by
    rw [det_ne_zero_iff rt_injective rt_pow]
    refine forall_congr' fun m => not_congr (Eq.congr_left (sum_congr rfl fun k _ => ?_))
    rw [rt, ← pow_mul]; rfl
  have hd : free → ∀ s : Vec n Fq, divide (c - c') (scale c s - scale c' s) = s := fun h s => by
    rw [scale_sub, divide_scale (hf.1 h).isUnit]
  refine ⟨⟨fun h s s' e => ?_, fun h => hf.2 (det_of_injective hn ?_)⟩,
    fun h y s => by rw [add_sub_add_left_eq_sub, hd h]⟩
  · rw [← hd h s, ← hd h s']; exact congrArg _ e
  · simpa only [scale_sub] using h
end LowerBounds.Copies
