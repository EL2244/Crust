import RecursiveVerifier.NarrowKnowledge
/-! Closed forms of tables, points and sums, as the verifier computes them. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.HiddenFolds Fr
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
/-- k_b r_b = 1 + r_b -/
def Kap (k r : List K) : Prop := List.Forall₂ (fun k r => k * r = 1 + r) k r
/-- the product of s_b + k_b -/
def kp : List K → (ℕ → K) → K
  | [], _ => 1
  | k :: l, s => (s 0 + k) * kp l fun b => s (b + 1)
theorem kp_eq : ∀ (k : List K) s, kp k s = ∏ b ∈ range k.length, (s b + k.getD b 0)
  | [], _ => rfl
  | k :: l, s => by rw [kp, kp_eq l, List.length_cons, prod_range_succ', mul_comm]; rfl
theorem kp_zip : ∀ (k s : List K), k.length = s.length → kp k (s.getD · 0) = (List.zipWith (· + ·) s k).prod
  | [], [], _ => rfl
  | k :: l, x :: s, h => by rw [kp, List.zipWith_cons_cons, List.prod_cons, ← kp_zip l s (Nat.succ.inj h)]; rfl
theorem kp_cg {k : List K} {s t : ℕ → K} (h : ∀ b < k.length, s b = t b) : kp k s = kp k t := by rw [kp_eq, kp_eq]; exact prod_congr rfl fun b m => by rw [h b (mem_range.1 m)]
theorem mle_mul (T : K → ℕ → K) (τ : K → K) (h0 : ∀ x, T x 0 = 1) (h : ∀ x i, T x (2 * i) = T (τ x) i ∧ T x (2 * i + 1) = x * T (τ x) i) {k r : List K} (a : Kap k r) : ∀ x, mle r (T x) = r.prod * kp k fun b => τ^[b] x := by
  induction a with
  | nil => intro x; simp [mle, kp, h0]
  | @cons k r _ l e _ ih =>
    intro x
    rw [show mle (r :: l) (T x) = mle l fun i => r * (x + k) * T (τ x) i from congrArg (mle l) (funext fun i => by show T x (2 * i) + r * (T x (2 * i + 1) - T x (2 * i)) = _; rw [(h x i).1, (h x i).2]; linear_combination -T (τ x) i * e - r * T (τ x) i * two0 (K := K)), mle_m, ih, List.prod_cons, kp]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]; ring
theorem xw_zero (x : K) : xw x 0 = 1 := by rw [xw, XP]; simp
theorem mle_xw {k r : List K} (a : Kap k r) (x) : mle r (xw x) = r.prod * kp k fun b => σ^[b] x := mle_mul xw σ xw_zero xw_two a x
theorem sq_it : ∀ b (x : K), (fun y => y * y)^[b] x = x ^ 2 ^ b
  | 0, x => (pow_one x).symm
  | b + 1, x => by rw [Function.iterate_succ_apply, sq_it b, pow_succ', pow_mul, sq]
theorem mle_pow {k r : List K} (a : Kap k r) (x : K) : mle r (x ^ ·) = r.prod * kp k fun b => x ^ 2 ^ b := by
  simpa only [sq_it] using mle_mul (fun x i => x ^ i) (fun y => y * y) pow_zero (fun x i => ⟨by ring, by ring⟩) a x
theorem xw_mul : ∀ n (x : K) a, xw x (2 ^ n * a) = xw (σ^[n] x) a
  | 0, _, _ => by simp
  | n + 1, x, a => by rw [pow_succ', mul_assoc, (xw_two x _).1, xw_mul n]; rfl
/-- xw as a tensor: for i < 2^n, xw x (i + 2^n) = xw x i * σ^[n] x -/
theorem xw_top (x : K) {n i} (h : i < 2 ^ n) : xw x (i + 2 ^ n) = xw x i * σ^[n] x := by simpa [xw_pow] using xw_split x h 1
theorem xw_sum (x : K) (n m) (v : ℕ → K) : ∑ y ∈ range (2 ^ n * m), v y * xw x y = ∑ j ∈ range m, (∑ i ∈ range (2 ^ n), v (i + 2 ^ n * j) * xw x i) * xw (σ^[n] x) j := by
  rw [sum_split]; exact sum_congr rfl fun j _ => by rw [sum_mul]; exact sum_congr rfl fun i m => by rw [xw_split x (mem_range.1 m), xw_mul, mul_assoc]
/-- the eq table, eq at a point, multilinear extension -/
theorem eqT_two (x : K) (r i) : eqT (x :: r) (2 * i) = eqT r i + eqT r i * x ∧ eqT (x :: r) (2 * i + 1) = eqT r i * x := by
  rw [eqT, eqT, if_pos (by omega), if_neg (by omega), show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega, CharTwo.sub_eq_add]; constructor <;> ring
theorem eqT_prod : ∀ (r : List K) i, i < 2 ^ r.length → eqT r i = ∏ b ∈ range r.length, if i.testBit b then r.getD b 0 else 1 + r.getD b 0
  | [], i, h => by simp_all [eqT]
  | x :: r, i, h => by
    rw [eqT, eqT_prod r _ (by rw [List.length_cons, pow_succ] at h; omega), List.length_cons, prod_range_succ', mul_comm, CharTwo.sub_eq_add]
    refine congrArg₂ _ (prod_congr rfl fun b _ => by simp [Nat.testBit_succ]) ?_
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [e]
theorem eqT_zero : ∀ r : List K, eqT r 0 = (r.map (1 + ·)).prod
  | [] => rfl
  | x :: r => by simp [eqT, eqT_zero r, CharTwo.sub_eq_add]
theorem eqT_cut (r : List K) {k i} (l : k ≤ r.length) (h : i < 2 ^ k) (j) : eqT r (i + 2 ^ k * j) = eqT (r.take k) i * eqT (r.drop k) j := by
  rw [← eqT_add (r.take k) (r.drop k) (by simp [l]) h, List.take_append_drop]
theorem mle_grp (a b : List K) (f) : mle (a ++ b) f = mle b fun y => ∑ x ∈ range (2 ^ a.length), eqT a x * f (x + 2 ^ a.length * y) := by rw [OracleLayers.mle_app]; simp only [mle_eq a, ip]
theorem mle_dot (r : List K) {n} (l : n ≤ 2 ^ r.length) (f) : mle r (trunc n f) = ∑ i ∈ range n, eqT r i * f i := by simp only [mle_eq, ip, mul_comm (eqT _ _), sum_trunc l]
theorem mle_sup (r : List K) {n} (l : n ≤ 2 ^ r.length) {f} (z : ∀ i, n ≤ i → f i = 0) : mle r f = ∑ i ∈ range n, eqT r i * f i := by
  rw [← mle_dot r l]; exact mle_cg fun i _ => by unfold trunc; split; exacts [rfl, z i (by omega)]
theorem mle_trunc (r : List K) {m} (l : m ≤ r.length) (f) : mle r (trunc (2 ^ m) f) = mle (r.take m) f * ((r.drop m).map (1 + ·)).prod := by
  rw [mle_dot r (Nat.pow_le_pow_right two_pos l), mle_eq, ip, ← eqT_zero, sum_mul, show (r.take m).length = m by simp [l]]
  exact sum_congr rfl fun i h => by rw [mul_right_comm, ← eqT_cut r l (mem_range.1 h)]; rfl
theorem eqp_cut : ∀ k (a b : List K), eqp a b = eqp (a.take k) (b.take k) * eqp (a.drop k) (b.drop k)
  | 0, _, _ => by simp [eqp]
  | k + 1, [], _ => by simp [eqp]
  | k + 1, _ :: a, [] => by cases a.drop k <;> simp [eqp]
  | k + 1, x :: a, y :: b => by simp only [List.take_succ_cons, List.drop_succ_cons, eqp]; rw [eqp_cut k a b, mul_assoc]
theorem eqp_zip : ∀ a b : List K, eqp a b = (List.zipWith (fun x y => 1 + x + y) a b).prod
  | [], _ => by simp [eqp]
  | _ :: _, [] => by simp [eqp]
  | x :: a, y :: b => by rw [eqp, eqp_zip a b]; rfl
theorem horner_eq (g : K) : ∀ v : List K, v.foldr (fun x a => a * g + x) 0 = ∑ i ∈ range v.length, g ^ i * v.getD i 0
  | [] => rfl
  | x :: v => by rw [List.foldr_cons, horner_eq g v, List.length_cons, sum_range_succ', sum_mul]; simp [pow_succ, mul_right_comm]
/-- the ring sum; du j b = the 2^j-th root of be b -/
theorem ring_eq (sg s be : ℕ → K) (du : ℕ → ℕ → K) (h : ∀ j < 64, ∀ b < 64, du j b ^ 2 ^ j = be b) :
    ∑ j ∈ range 64, sg j ^ 2 ^ j * ∑ b ∈ range 64, be b * s b ^ 2 ^ j = (List.range 64).foldr (fun j c => sg j * (∑ b ∈ range 64, du j b * s b) + c * c) 0 := by
  have := horner (1 : K) 64 fun j => sg j * ∑ b ∈ range 64, du j b * s b
  simp only [mul_one, one_pow, one_mul, add_comm (_ * _) (sg _ * _)] at this
  rw [this]; exact sum_congr rfl fun j m => by rw [mul_pow, fr_sum]; exact congrArg _ (sum_congr rfl fun b n => by rw [mul_pow, h j (mem_range.1 m) b (mem_range.1 n)])
/-- the pads of the skip round; the others by pdot_two, pdot_app, pdot_pl -/
theorem pdot_skip (n) (u s : K) (e : ℕ → K) : pdot ((List.range n).map fun j => u ^ j * s) e = (∑ j ∈ range n, u ^ j * e j) * s := by
  have := pdot_app [] n (fun j => u ^ j * s) e
  rw [List.nil_append, pdot_nil, zero_add] at this; rw [this, sum_mul]; exact sum_congr rfl fun _ _ => by simp [mul_right_comm]
theorem nx_eq (c a b y : K) : nx c a b y = y * (y * b + (c + b)) + a := by rw [nx]; ring
/-- a column of level 0 under its coset mask -/
theorem col_eq (rr : List K) {R} (l : R ≤ 2 ^ rr.length) (ns) (l3 χ : K) (e c : ℕ → K) : let un := fun a => c (ns + a) + ∑ i ∈ range ns, e (a + i) * c i
    mle rr (trunc R un) + l3 * ∑ i ∈ range 3, χ ^ i * un (R + i) = ∑ k ∈ range ns, (∑ a ∈ range R, eqT rr a * e (a + k) + ∑ i ∈ range 3, l3 * χ ^ i * e (R + i + k)) * c k +
      ∑ a ∈ range R, eqT rr a * c (ns + a) + l3 * ∑ i ∈ range 3, χ ^ i * c (ns + (R + i)) := by
  simp only [mle_dot rr l, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul, mul_assoc, sum_comm (s := range ns)]; ring
/-- io_b (1 + r_b) = 1 -/
theorem uv_eq {io rb : List K} (h : List.Forall₂ (fun q r => q * (1 + r) = 1) io rb) : (rb.map (1 + ·)).prod ≠ 0 ∧ ∀ x, uv rb x = kp io fun b => σ^[b] x := by
  induction h with
  | nil => exact ⟨one_ne_zero, fun _ => rfl⟩
  | cons e _ ih => exact ⟨by rw [List.map_cons, List.prod_cons]; exact mul_ne_zero (right_ne_zero_of_mul_eq_one e) ih.1, fun x => by rw [uv, kp, ih.2, ← eq_inv_of_mul_eq_one_left e, add_comm]; rfl⟩
theorem σ_map {L : Type} [Field L] (φ : K →+* L) : ∀ b x, φ (σ^[b] x) = σ^[b] (φ x)
  | 0, _ => rfl
  | b + 1, x => by rw [Function.iterate_succ_apply, σ_map φ b, σ, map_add, map_mul]; rfl
theorem σ2 (y : K) : σ (σ y) = y ^ 4 + y := by simp only [σ]; linear_combination (y ^ 3 + y ^ 2) * two0 (K := K)
theorem σ6 (y : K) : σ^[6] y = y ^ 64 + y ^ 16 + y ^ 4 + y := by
  have p : ∀ a b : K, (a + b) ^ 4 = a ^ 4 + b ^ 4 := fun a b => add_pow_char_pow a b 2 2
  show σ (σ (σ (σ (σ (σ y))))) = _
  simp only [σ2, p, ← pow_mul]; linear_combination (y ^ 16 + y ^ 4) * two0 (K := K)
theorem prod_two (n : ℕ) (f : ℕ → K) : ∏ i ∈ range (2 * n), f i = ∏ i ∈ range n, (f (2 * i) * f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, prod_range_succ, prod_range_succ, ih, prod_range_succ, mul_assoc]
variable {cb : ℕ → K} (hC : Cantor cb)
include hC
theorem σ_om : ∀ b x, x < 2 ^ 32 → σ^[b] (TowerProofs.om cb x) = TowerProofs.om cb (x / 2 ^ b)
  | 0, _, _ => by simp
  | b + 1, x, h => by rw [Function.iterate_succ_apply, σ, om_shift hC h, σ_om b _ (by omega), Nat.div_div_eq_div_mul, pow_succ']
theorem om_odd (i) : TowerProofs.om cb (2 * i + 1) = TowerProofs.om cb (2 * i) + 1 := by
  simp only [TowerProofs.om, sum_range_succ' _ 31, Nat.testBit_succ, show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega]; simp [hC.1]
theorem om_pair (u) {i} (h : i < 2 ^ 31) : (u + TowerProofs.om cb (2 * i)) * (u + TowerProofs.om cb (2 * i + 1)) = σ u + TowerProofs.om cb i := by
  have := om_shift hC (x := 2 * i) (by omega); rw [show 2 * i / 2 = i by omega] at this
  rw [om_odd hC, σ, ← this]; linear_combination u * TowerProofs.om cb (2 * i) * two0 (K := K)
theorem om_prod : ∀ n ≤ 31, ∀ u, ∏ j ∈ range (2 ^ n), (u + TowerProofs.om cb j) = σ^[n] u
  | 0, _, u => by simp [TowerProofs.om]
  | n + 1, l, u => by
    have : 2 ^ n ≤ 2 ^ 31 := Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_succ', prod_two, prod_congr rfl fun i m => om_pair hC u ((mem_range.1 m).trans_le this), om_prod n (by omega)]; rfl
theorem om_der : ∀ n ≤ 31, ∀ i < 2 ^ 32, ∏ j ∈ range (2 ^ n), (if j = i then 1 else TowerProofs.om cb i + TowerProofs.om cb j) = if i < 2 ^ n then 1 else σ^[n] (TowerProofs.om cb i)
  | 0, _, i, _ => by by_cases z : i = 0 <;> simp [z, eq_comm, show TowerProofs.om cb 0 = 0 by simp [TowerProofs.om]]
  | n + 1, l, i, h => by
    have : 2 ^ n ≤ 2 ^ 31 := Nat.pow_le_pow_right two_pos (by omega)
    have s : σ (TowerProofs.om cb i) = TowerProofs.om cb (i / 2) := om_shift hC h
    rw [Function.iterate_succ_apply, s, pow_succ', prod_two, if_congr (show i < 2 * 2 ^ n ↔ i / 2 < 2 ^ n by omega) rfl rfl, ← om_der n (by omega) _ (by omega)]
    refine prod_congr rfl fun k m => ?_
    by_cases a : 2 * k = i
    · rw [if_pos a, if_neg (by omega), if_pos (by omega), om_odd hC, a, ← add_assoc, CharTwo.add_self_eq_zero]; simp
    by_cases b : 2 * k + 1 = i
    · rw [if_neg a, if_pos b, if_pos (by omega), ← b, om_odd hC, add_right_comm, CharTwo.add_self_eq_zero]; simp
    rw [if_neg a, if_neg b, if_neg (by omega), om_pair hC _ ((mem_range.1 m).trans_le this), s]
variable {Cell : Type} {N : Fr K Cell} (e : ∀ j < 64, N.om j = TowerProofs.om cb j)
include e
/-- s6 as a sum of four powers -/
theorem s6_eq (u) : N.s6 u = u ^ 64 + u ^ 16 + u ^ 4 + u := by rw [← σ6, ← om_prod hC 6 (by omega), s6]; exact prod_congr rfl fun j m => by rw [e j (mem_range.1 m)]
theorem lag_mul (u) {i} (l : i < 64) : N.lag u i * (u + N.om i) = N.s6 u := by
  have d := om_der hC 6 (by omega) i (by omega)
  rw [if_pos (by omega), ← prod_erase_mul _ _ (mem_range.2 (show i < 2 ^ 6 from l)), if_pos rfl, mul_one, prod_congr rfl (g := fun j => N.om j + N.om i) fun j m => by
    rw [if_neg (ne_of_mem_erase m), e i l, e j (mem_range.1 (mem_of_mem_erase m)), add_comm]] at d
  rw [lag, prod_mul_distrib, prod_inv_distrib, show ∏ j ∈ (range 64).erase i, (N.om j + N.om i) = 1 from d, inv_one, mul_one, s6, prod_erase_mul _ _ (mem_range.2 l)]
theorem lag_div {u q i} (l : i < 64) (n : N.s6 u ≠ 0) (h : q * (u + N.om i) = N.s6 u) : q = N.lag u i :=
  mul_right_cancel₀ (right_ne_zero_of_mul (h ▸ n)) (h.trans (lag_mul hC e u l).symm)
#print axioms lag_div
#print axioms ring_eq
end RecursiveVerifier
