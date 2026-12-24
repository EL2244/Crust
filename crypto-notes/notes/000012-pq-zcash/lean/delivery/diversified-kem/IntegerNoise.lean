/- The noise as an integer vector; the halves; the signed four-set threshold. -/
import Scheme
set_option linter.deprecated false
namespace DiversifiedKem
open Finset

def sgn (n i j k : ℕ) : ℤ := if i + j = k then 1 else if i + j = k + n then -1 else 0
/-- negacyclic product over the integers -/
def nc {n : ℕ} (a b : Fin n → ℤ) : Fin n → ℤ := fun k => ∑ i : Fin n, ∑ j : Fin n, sgn n i j k * (a i * b j)
def l1 {n : ℕ} (a : Fin n → ℤ) : ℤ := ∑ i, |a i|

theorem sgn_pow {R : Type} [CommRing R] {n : ℕ} (x : R) (hx : x ^ n = -1) (i j : Fin n) :
    ∑ k : Fin n, (sgn n i j k : R) * x ^ (k : ℕ) = x ^ (i : ℕ) * x ^ (j : ℕ) := by
  have hi := i.2
  have hj := j.2
  rw [← pow_add]
  by_cases h : (i : ℕ) + j < n
  · rw [Finset.sum_eq_single (⟨i + j, h⟩ : Fin n)]
    · simp [sgn]
    · intro k _ hk
      have : (i : ℕ) + j ≠ k := fun e => hk (Fin.ext e.symm)
      unfold sgn; rw [if_neg this, if_neg (by omega)]; simp
    · simp
  · obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) + j = m + n := ⟨i + j - n, by omega⟩
    rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin n)]
    · unfold sgn; rw [if_neg (by simp only; omega), if_pos hm, hm, pow_add, hx]; simp
    · intro k _ hk
      have h1 : m ≠ k := fun e => hk (Fin.ext e.symm)
      have := k.2
      unfold sgn; rw [if_neg (by omega), if_neg (by omega)]; simp
    · simp

theorem ev_nc {R : Type} [CommRing R] {n : ℕ} (x : R) (hx : x ^ n = -1) (a b : Fin n → ℤ) :
    ∑ k, (nc a b k : R) * x ^ (k : ℕ) = (∑ i, (a i : R) * x ^ (i : ℕ)) * ∑ j, (b j : R) * x ^ (j : ℕ) := by
  rw [Finset.sum_mul_sum]
  simp only [nc, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, ← sgn_pow x hx i j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem root_pow (n : ℕ) : AdjoinRoot.root (phi n) ^ n = -1 := by
  have h := AdjoinRoot.eval₂_root (phi n)
  have e : phi n = Polynomial.X ^ n + Polynomial.C 1 := rfl
  generalize AdjoinRoot.root (phi n) = x at h ⊢
  generalize AdjoinRoot.of (phi n) = f at h
  have h2 : Polynomial.eval₂ f x (Polynomial.X ^ n + Polynomial.C 1) = 0 := h
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_one] at h2
  exact eq_neg_of_add_eq_zero_left h2

theorem con_nc {n : ℕ} (hn : n ≠ 0) (a b : Fin n → ℤ) :
    (con hn).symm (fun i => (nc a b i : Zq)) =
      (con hn).symm (fun i => (a i : Zq)) * (con hn).symm (fun i => (b i : Zq)) := by
  simp only [con_symm, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  exact ev_nc _ (root_pow n) a b

theorem ofZ_nc (a b : P) : ofZ coq (nc a b) = ofZ coq a * ofZ coq b := con_nc (n := 256) _ a b

section
variable {R : Type} [CommRing R] (co : R ≃+ (Fin 256 → Zq))
theorem ofZ_add (a b : P) : ofZ co (a + b) = ofZ co a + ofZ co b := by
  apply co.injective; funext i; simp only [map_add, Pi.add_apply, co_ofZ, Int.cast_add]
theorem ofZ_sub (a b : P) : ofZ co (a - b) = ofZ co a - ofZ co b := by
  apply co.injective; funext i; simp only [map_sub, Pi.sub_apply, co_ofZ, Int.cast_sub]
/-- the rounding error D/2 - ((y + t) mod D) over the integers -/
def epsZ (B : ℕ) (x : R) (t : P) : P := fun i => 2 ^ (31 - B) - (toZ co x i + t i) % 2 ^ (32 - B)
theorem eps_eq (B : ℕ) (x : R) (t : P) : eps co B x t = ofZ co (epsZ co B x t) := rfl

/-- r . a - b . s + c over the integers -/
def form {n : ℕ} (r s a b : Fin 4 → Fin n → ℤ) (c : Fin n → ℤ) : Fin n → ℤ :=
  ∑ j, nc (r j) (a j) - ∑ k, nc (b k) (s k) + c

variable (O : Ora R)
def ebZ (dk : W) (d : Ix) (j : Fin 4) : P :=
  epsZ co 12 (∑ k, (O.X d (O.F dk d)).1 j k * O.S dk k + O.E dk d (O.F dk d) j) ((O.X d (O.F dk d)).2 j)
def euZ (dk : W) (d : Ix) (G : (Fin 4 → R) × (Fin 4 → R) × R) (k : Fin 4) : P :=
  epsZ co 11 (∑ j, G.1 j * (O.X d (O.F dk d)).1 j k + G.2.1 k) (O.Tu k)
def evZ (dk : W) (d : Ix) (G : (Fin 4 → R) × (Fin 4 → R) × R) : P :=
  epsZ co 5 (∑ j, G.1 j * LfR co 12 ((Addr co O dk d).b j) ((O.X d (O.F dk d)).2 j) + G.2.2) O.Tv
def xiZ (dk : W) (d : Ix) (G : (Fin 4 → R) × (Fin 4 → R) × R) (r s e e1 : Fin 4 → P) (e2 : P) : P :=
  form r s (e + ebZ co O dk d) (e1 + euZ co O dk d G) (e2 + evZ co O dk d G)

theorem xiZ_lifts (hnc : ∀ a b : P, ofZ co (nc a b) = ofZ co a * ofZ co b)
    (dk : W) (d : Ix) (G : (Fin 4 → R) × (Fin 4 → R) × R) (r s e e1 : Fin 4 → P) (e2 : P)
    (hs : ∀ k, ofZ co (s k) = O.S dk k) (he : ∀ j, ofZ co (e j) = O.E dk d (O.F dk d) j)
    (hr : ∀ j, ofZ co (r j) = G.1 j) (h1 : ∀ k, ofZ co (e1 k) = G.2.1 k) (h2 : ofZ co e2 = G.2.2) :
    ofZ co (xiZ co O dk d G r s e e1 e2) = xi co O dk d G := by
  have hx : xi co O dk d G = ∑ j, G.1 j * (O.E dk d (O.F dk d) j + ofZ co (ebZ co O dk d j))
      - ∑ k, (G.2.1 k + ofZ co (euZ co O dk d G k)) * O.S dk k + G.2.2 + ofZ co (evZ co O dk d G) := rfl
  rw [hx, add_assoc]
  simp only [xiZ, form, Fin.sum_univ_four, Pi.add_apply, ofZ_add, ofZ_sub, hnc, hs, he, hr, h1, h2]
end

def ext0 (p : P) (i : ℕ) : ℤ := if h : i < 256 then p ⟨i, h⟩ else 0

/-- good coins, read on the integer noise, are accepted -/
theorem good_accepts_Z (O : Ora Rq) (dk : W) (d : Ix) (mu : Seed) (ad : W) (cx : Ix → Option W)
    (hmu : ∀ j, 247 ≤ j → mu j = false) (r s e e1 : Fin 4 → P) (e2 : P)
    (hs : ∀ k, ofZ coq (s k) = O.S dk k) (he : ∀ j, ofZ coq (e j) = O.E dk d (O.F dk d) j)
    (hr : ∀ j, ofZ coq (r j) = (coins coq O dk d mu ad).1 j)
    (h1 : ∀ k, ofZ coq (e1 k) = (coins coq O dk d mu ad).2.1 k)
    (h2 : ofZ coq e2 = (coins coq O dk d mu ad).2.2)
    (hN : Small4 256 (2 ^ 32 - 2 ^ 12) (ext0 (xiZ coq O dk d (coins coq O dk d mu ad) r s e e1 e2))) :
    Dec coq O dk (Enc coq O (Addr coq O dk d) mu ad (cx d)).1 ad cx
      = some (d, mu, (Enc coq O (Addr coq O dk d) mu ad (cx d)).2) := by
  refine good_accepts coq O dk d mu ad cx hmu _ (fun i => ?_) hN
  rw [← xiZ_lifts coq O ofZ_nc dk d _ r s e e1 e2 hs he hr h1 h2, co_ofZ, ext0, dif_pos i.2]

theorem nc_comm {n : ℕ} (a b : Fin n → ℤ) : nc a b = nc b a := by
  funext k; unfold nc; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold sgn; rw [Nat.add_comm j i, mul_comm (a j)]
theorem nc_half {n : ℕ} (r a b : Fin n → ℤ) (k : Fin n) :
    2 * nc r (a + b) k = nc r (fun i => 2 * a i + (2 * b i - 1)) k + nc r (fun _ => 1) k := by
  simp only [nc, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem nc_one_le {n : ℕ} (r : Fin n → ℤ) (k : Fin n) : |nc r (fun _ => 1) k| ≤ l1 r := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  have hi := i.2
  have hk := k.2
  obtain ⟨m, hm, hm2⟩ : ∃ m, m < n ∧ ((i : ℕ) + m = k ∨ (i : ℕ) + m = k + n) := by
    by_cases h : (i : ℕ) ≤ k
    · exact ⟨k - i, by omega, by omega⟩
    · exact ⟨k + n - i, by omega, by omega⟩
  rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin n)]
  · unfold sgn; split_ifs <;> simp
  · intro j _ hj
    have h1 : m ≠ j := fun e => hj (Fin.ext e.symm)
    have := j.2
    unfold sgn; rw [if_neg (by omega), if_neg (by omega)]; simp
  · simp

/-- twice the offset o -/
def o2 {n : ℕ} (r s : Fin 4 → Fin n → ℤ) : Fin n → ℤ := form r s (fun _ _ => 1) (fun _ _ => 1) (fun _ => 1)
/-- 2 xi = (the form on doubled errors and doubled centred roundings) + 2 o -/
theorem halves {n : ℕ} (r s e eb e1 eu : Fin 4 → Fin n → ℤ) (e2 ev : Fin n → ℤ) (i : Fin n) :
    2 * form r s (e + eb) (e1 + eu) (e2 + ev) i =
      form r s (fun j i => 2 * e j i + (2 * eb j i - 1)) (fun k i => 2 * e1 k i + (2 * eu k i - 1))
        (fun i => 2 * e2 i + (2 * ev i - 1)) i + o2 r s i := by
  have a := fun j => nc_half (r j) (e j) (eb j) i
  have b := fun k => nc_half (s k) (e1 k) (eu k) i
  simp only [nc_comm (s _)] at b
  simp only [o2, form, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply]
  linarith [a 0, a 1, a 2, a 3, b 0, b 1, b 2, b 3]
theorem o2_le {n : ℕ} (r s : Fin 4 → Fin n → ℤ) (i : Fin n) :
    |o2 r s i| ≤ ∑ j, l1 (r j) + ∑ k, l1 (s k) + 1 := by
  have a := fun j => abs_le.mp (nc_one_le (r j) i)
  have b := fun k => abs_le.mp (nc_one_le (s k) i)
  simp only [nc_comm (s _)] at b
  simp only [o2, form, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply]
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3
  rw [abs_le]; omega

/-- bad noise gives a signed four-set; m = 2 is the scale of halves, m = 1 the plain form -/
theorem threshold (n : ℕ) (m B c : ℤ) (hm : 0 < m) (N N' o : ℕ → ℤ)
    (h : ∀ i, i < n → m * N i = N' i + o i ∧ |o i| ≤ c) (hb : ¬ Small4 n B N) :
    ∃ i j k l, i < n ∧ j < n ∧ k < n ∧ l < n ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      ∃ a b d e : Bool, m * B - 4 * c < sg a (N' i) + sg b (N' j) + sg d (N' k) + sg e (N' l) := by
  have v : ∀ i, i < n → m * |N i| - c ≤ sg (decide (N' i < 0)) (N' i) := fun i hi => by
    obtain ⟨p, q⟩ := h i hi
    rw [← abs_of_pos hm, ← abs_mul, p, abs_eq_max_neg]
    rw [abs_le] at q
    by_cases e : N' i < 0 <;> simp only [sg, e, decide_true, decide_false, Bool.false_eq_true,
      if_true, if_false] <;> omega
  unfold Small4 at hb
  push Not at hb
  obtain ⟨i, j, k, l, hi, hj, hk, hl, h1, h2, h3, h4, h5, h6, hs⟩ := hb
  refine ⟨i, j, k, l, hi, hj, hk, hl, h1, h2, h3, h4, h5, h6, decide (N' i < 0), decide (N' j < 0),
    decide (N' k < 0), decide (N' l < 0), ?_⟩
  have := mul_lt_mul_of_pos_left hs hm
  linarith [v i hi, v j hj, v k hk, v l hl]

#print axioms ofZ_nc
#print axioms good_accepts_Z
#print axioms halves
#print axioms o2_le
#print axioms threshold
end DiversifiedKem
