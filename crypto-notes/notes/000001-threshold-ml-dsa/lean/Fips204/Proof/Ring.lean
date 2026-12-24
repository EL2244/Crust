import Common.MLDSA
import Fips204.Statement.Algorithms
/-! # The ring, evaluation at the roots of X^256 + 1, and layers of butterflies

NTT(w) is the list of the values of w at the 256 roots of X^256 + 1, in the order of equation (7.1) of FIPS 204. A layer of
butterflies is given in closed form on arrays read as functions on ℕ. blockEval s w i is the value at root i of the block of
length s that holds place i. A forward layer halves the blocks and keeps these values, and an inverse layer doubles the blocks
and the values. -/
noncomputable section
namespace Fips204.Ntt
open Finset Function Common
variable {n : ℕ}

/-- BitRev8 (Algorithm 43): the low eight bits of m in the opposite order. -/
def brv (m : ℕ) : ℕ := ((List.range 8).map fun j => m / 2 ^ j % 2 * 2 ^ (7 - j)).sum
/-- The root zeta^(2 BitRev8(i) + 1), with zeta = 1753. -/
def root (i : ℕ) : Fq := 1753 ^ (2 * brv i + 1)
def ntt (w : Fin 256 → Fq) : Fin 256 → Fq := fun i => ∑ k, w k * root i ^ (k : ℕ)
def intt : (Fin 256 → Fq) → Fin 256 → Fq := invFun ntt
/-- Element j of a vector of ring elements. -/
def elt {n : ℕ} {S : Type} (v : Vec n S) (j : Fin n) : Fin 256 → S := fun k => v (finProdFinEquiv (j, k))


instance primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
/-- The value at x of the polynomial with coefficients a. -/
def ev (x : Fq) (a : Fin 256 → Fq) : Fq := ∑ k, a k * x ^ (k : ℕ)
/-- Root i of X^256 + 1. -/
def rt (i : Fin 256) : Fq := 1753 ^ (2 * (i : ℕ) + 1)

theorem zeta_pow : (1753 : Fq) ^ 256 = -1 := by decide +kernel

theorem rt_pow (i : Fin 256) : rt i ^ 256 = -1 := by
  rw [rt, ← pow_mul, mul_comm, pow_mul, zeta_pow]
  exact Odd.neg_one_pow ⟨i, rfl⟩

theorem zeta_order : orderOf (1753 : Fq) = 512 := by
  have h := orderOf_eq_prime_pow (p := 2) (n := 8) (x := (1753 : Fq))
    (by rw [show 2 ^ 8 = 256 from rfl, zeta_pow]; decide +kernel)
    (by rw [show 2 ^ (8 + 1) = 256 * 2 from rfl, pow_mul, zeta_pow]; simp)
  simpa using h

theorem rt_injective : Function.Injective rt := by
  intro i j h
  have hp : IsPrimitiveRoot (1753 : Fq) 512 := zeta_order ▸ IsPrimitiveRoot.orderOf (1753 : Fq)
  have := hp.pow_inj (i := 2 * (i : ℕ) + 1) (j := 2 * (j : ℕ) + 1) (by omega) (by omega) h
  exact Fin.ext (by omega)

theorem divNat_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).divNat = j :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, e))
theorem modNat_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).modNat = e :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, e))
theorem pair_div_mod (i : Fin (n * 256)) : finProdFinEquiv (i.divNat, i.modNat) = i :=
  finProdFinEquiv.apply_symm_apply i

theorem shift_pow {x : Fq} (hx : x ^ 256 = -1) (y : Fq) (m e : Fin 256) :
    (if e ≤ m + e then y else -y) * x ^ ((m + e : Fin 256) : ℕ) = y * x ^ (m : ℕ) * x ^ (e : ℕ) := by
  have hm := m.isLt
  have he := e.isLt
  rw [mul_assoc, ← pow_add]
  by_cases h : (m : ℕ) + e < 256
  · have h1 : ((m + e : Fin 256) : ℕ) = m + e := by rw [Fin.val_add]; omega
    rw [if_pos (by rw [Fin.le_def]; omega), h1]
  · have h1 : ((m + e : Fin 256) : ℕ) + 256 = m + e := by rw [Fin.val_add]; omega
    rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, hx]
    ring

/-- Evaluation at a root turns the ring product into a product. -/
theorem ev_ringMul {x : Fq} (hx : x ^ 256 = -1) (a : Fin 256 → Fq) (v : Vec n Fq) (j : Fin n) :
    ev x (fun k => ringMul a v j k) = ev x a * ev x (elt v j) := by
  simp only [ev, ringMul, sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun m e : Fin 256 => a m * x ^ (m : ℕ) * (elt v j e * x ^ (e : ℕ)))]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, elt]
  rw [mul_right_comm, shift_pow hx]
  ring

theorem ev_sum {ι : Type} (s : Finset ι) (x : Fq) (f : ι → Fin 256 → Fq) :
    ev x (fun k => ∑ j ∈ s, f j k) = ∑ j ∈ s, ev x (f j) := by
  simp only [ev, sum_mul]
  exact sum_comm

theorem ev_elt_app {x : Fq} (hx : x ^ 256 = -1) (A : Mat) (v : Vec 5 Fq) (r : Fin 6) :
    ev x (elt (A.app v) r) = ∑ j, ev x (A r j) * ev x (elt v j) := by
  have : elt (A.app v) r = fun k => ∑ j, ringMul (A r j) v j k := by
    funext k; simp only [elt, Mat.app, divNat_pair, modNat_pair]
  rw [this, ev_sum]
  exact sum_congr rfl fun j _ => ev_ringMul hx _ v j

theorem ev_injective : Function.Injective fun (a : Fin 256 → Fq) (i : Fin 256) => ev (rt i) a := by
  intro a b h
  rw [← sub_eq_zero]
  refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero rt_injective fun i => ?_
  have hi : ev (rt i) a = ev (rt i) b := congrFun h i
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.2 hi

theorem zeta_256 : (1753 : Fq) ^ 256 = -1 := zeta_pow
theorem zeta_512 : (1753 : Fq) ^ 512 = 1 := by
  rw [show 512 = 256 * 2 from rfl, pow_mul, zeta_256]; ring
theorem brv_lt : ∀ i < 256, brv i < 256 := by decide +kernel
theorem brv_brv : ∀ i < 256, brv (brv i) = i := by decide +kernel
theorem root_eq (i : Fin 256) : root i = rt ⟨brv i, brv_lt i i.isLt⟩ := rfl
theorem root_pow (i : Fin 256) : root i ^ 256 = -1 := by rw [root_eq]; exact rt_pow _
theorem ntt_ev (w : Fin 256 → Fq) (i : Fin 256) : ntt w i = ev (root i) w := rfl

theorem ntt_injective : Injective ntt := fun a b h => ev_injective (funext fun i => by
  have := congrFun h ⟨brv i, brv_lt i i.isLt⟩
  rw [ntt_ev, ntt_ev, root_eq] at this
  simpa only [brv_brv i i.isLt] using this)
theorem ntt_bijective : Bijective ntt := Finite.injective_iff_bijective.1 ntt_injective
theorem intt_ntt (w : Fin 256 → Fq) : intt (ntt w) = w := leftInverse_invFun ntt_injective w
theorem ntt_intt (w : Fin 256 → Fq) : ntt (intt w) = w := rightInverse_invFun ntt_bijective.2 w
theorem intt_eq {w v : Fin 256 → Fq} (h : ntt v = w) : intt w = v := h ▸ intt_ntt v
/-- The transform carries the ring's product to the product by entries. -/
theorem carries (n : ℕ) (a : Fin 256 → Fq) (v : Vec n Fq) (j : Fin n) : ntt (ringMul a v j) = ntt a * ntt (elt v j) :=
  funext fun i => ev_ringMul (root_pow i) a v j
theorem ntt_app (A : Mat) (v : Vec 5 Fq) (r : Fin 6) : ntt (elt (A.app v) r) = ∑ j, ntt (A r j) * ntt (elt v j) :=
  funext fun i => by rw [Finset.sum_apply]; exact ev_elt_app (root_pow i) A v r
theorem ntt_smul (c : Fq) (w : Fin 256 → Fq) (i : Fin 256) : ntt (fun k => c * w k) i = c * ntt w i := by
  simp only [ntt, mul_sum, mul_assoc]

/-! ## Layers -/
/-- zetas[m] of FIPS 204. -/
def zetas (m : ℕ) : Fq := 1753 ^ brv m
/-- The values that len takes. -/
def lens : List ℕ := [128, 64, 32, 16, 8, 4, 2, 1]
/-- A forward layer. Block b reads zetas[128/len + b], since the code's k is 128/len - 1 when the layer starts. -/
def fwd (len : ℕ) (w : ℕ → Fq) (x : ℕ) : Fq :=
  if x % (2 * len) < len then w x + zetas (128 / len + x / (2 * len)) * w (x + len)
  else w (x - len) - zetas (128 / len + x / (2 * len)) * w x
/-- An inverse layer. Block b reads zetas[256/len - 1 - b], since the code's k is 256/len when the layer starts. -/
def inv (len : ℕ) (w : ℕ → Fq) (x : ℕ) : Fq :=
  if x % (2 * len) < len then w x + w (x + len)
  else -zetas (256 / len - 1 - x / (2 * len)) * (w (x - len) - w x)
def blockEval (s : ℕ) (w : ℕ → Fq) (i : ℕ) : Fq := ∑ j ∈ range s, w (s * (i / s) + j) * root i ^ j

theorem mem_lens {len : ℕ} (h : len ∈ lens) :
    len = 128 ∨ len = 64 ∨ len = 32 ∨ len = 16 ∨ len = 8 ∨ len = 4 ∨ len = 2 ∨ len = 1 := by
  simpa only [lens, List.mem_cons, List.not_mem_nil, or_false] using h
theorem brv_pair : ∀ len ∈ lens, ∀ b < 128 / len, brv (128 / len + b) + brv (256 / len - 1 - b) = 256 := by
  decide +kernel
theorem brv_root : ∀ len ∈ lens, ∀ i < 256, ((2 * brv i + 1) * len) % 512 =
    brv (128 / len + i / (2 * len)) + (if i / len % 2 = 0 then 0 else 256) := by decide +kernel
theorem idx_lo {len : ℕ} (h : len ∈ lens) (x : ℕ) : x < 256 → x % (2 * len) < len →
    x + len < 256 ∧ ¬ (x + len) % (2 * len) < len ∧ (x + len) / (2 * len) = x / (2 * len) ∧ x / (2 * len) < 128 / len := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem idx_hi {len : ℕ} (h : len ∈ lens) (x : ℕ) : x < 256 → ¬ x % (2 * len) < len →
    x - len + len = x ∧ (x - len) % (2 * len) < len ∧ (x - len) / (2 * len) = x / (2 * len) ∧
    x / (2 * len) < 128 / len := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem idx_even {len : ℕ} (h : len ∈ lens) (i j : ℕ) : i < 256 → j < len → i / len % 2 = 0 →
    (len * (i / len) + j) % (2 * len) < len ∧ (len * (i / len) + j) / (2 * len) = i / (2 * len) ∧
    2 * len * (i / (2 * len)) + j = len * (i / len) + j ∧
    2 * len * (i / (2 * len)) + (len + j) = len * (i / len) + j + len := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem idx_odd {len : ℕ} (h : len ∈ lens) (i j : ℕ) : i < 256 → j < len → ¬ i / len % 2 = 0 →
    ¬ (len * (i / len) + j) % (2 * len) < len ∧ (len * (i / len) + j) / (2 * len) = i / (2 * len) ∧
    2 * len * (i / (2 * len)) + j = len * (i / len) + j - len ∧
    2 * len * (i / (2 * len)) + (len + j) = len * (i / len) + j := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem idx_block {s : ℕ} (h : s ∈ 256 :: lens) (i j : ℕ) : i < 256 → j < s → s * (i / s) + j < 256 := by
  rcases List.mem_cons.1 h with rfl | h
  · omega
  · rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- blockEval reads the places below 256 alone. -/
theorem blockEval_congr {s : ℕ} (h : s ∈ 256 :: lens) {w w' : ℕ → Fq} (e : ∀ x < 256, w x = w' x) {i : ℕ} (hi : i < 256) :
    blockEval s w i = blockEval s w' i :=
  sum_congr rfl fun j hj => by rw [e _ (idx_block h i j hi (mem_range.1 hj))]
theorem blockEval_one (w : ℕ → Fq) (i : ℕ) : blockEval 1 w i = w i := by simp [blockEval]
theorem blockEval_all (w : ℕ → Fq) (i : Fin 256) : blockEval 256 w i = ntt (fun k => w k) i := by
  rw [blockEval, Nat.div_eq_of_lt i.isLt, Nat.mul_zero, Finset.sum_range]
  exact sum_congr rfl fun j _ => by rw [Nat.zero_add]
/-- A forward layer halves the blocks and keeps their values. -/
theorem blockEval_fwd {len : ℕ} (h : len ∈ lens) (w : ℕ → Fq) {i : ℕ} (hi : i < 256) :
    blockEval len (fwd len w) i = blockEval (2 * len) w i := by
  have hz : root i ^ len = (if i / len % 2 = 0 then 1 else -1) * zetas (128 / len + i / (2 * len)) := by
    rw [root, ← pow_mul, pow_eq_pow_mod _ zeta_512, brv_root len h i hi, zetas, pow_add]
    split_ifs
    · ring
    · rw [zeta_256]; ring
  have hs : blockEval (2 * len) w i = ∑ j ∈ range len,
      (w (2 * len * (i / (2 * len)) + j) * root i ^ j + w (2 * len * (i / (2 * len)) + (len + j)) * root i ^ (len + j)) := by
    rw [sum_add_distrib, ← sum_range_add (fun j => w (2 * len * (i / (2 * len)) + j) * root i ^ j), ← two_mul]
    rfl
  rw [hs, blockEval]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [pow_add, hz, fwd]
  by_cases hc : i / len % 2 = 0
  · obtain ⟨a2, a3, a4, a5⟩ := idx_even h i j hi hj hc
    rw [if_pos a2, if_pos hc, a3, a4, a5]
    ring
  · obtain ⟨a2, a3, a4, a5⟩ := idx_odd h i j hi hj hc
    rw [if_neg a2, if_neg hc, a3, a4, a5]
    ring
/-- A forward layer undoes an inverse layer up to the factor 2. -/
theorem fwd_inv {len : ℕ} (h : len ∈ lens) (w : ℕ → Fq) {x : ℕ} (hx : x < 256) : fwd len (inv len w) x = 2 * w x := by
  have hz (b : ℕ) (hb : b < 128 / len) : zetas (128 / len + b) * zetas (256 / len - 1 - b) = -1 := by
    rw [zetas, zetas, ← pow_add, brv_pair len h _ hb, zeta_256]
  rw [fwd]
  by_cases hc : x % (2 * len) < len
  · obtain ⟨_, a2, a3, a4⟩ := idx_lo h x hx hc
    rw [if_pos hc, inv, inv, if_pos hc, if_neg a2, a3, Nat.add_sub_cancel]
    linear_combination (w (x + len) - w x) * hz _ a4
  · obtain ⟨a1, a2, _, a4⟩ := idx_hi h x hx hc
    rw [if_neg hc, inv, inv, if_neg hc, if_pos a2, a1]
    linear_combination (w (x - len) - w x) * hz _ a4
/-- An inverse layer doubles the blocks and their values. -/
theorem blockEval_inv {len : ℕ} (h : len ∈ lens) (w : ℕ → Fq) {i : ℕ} (hi : i < 256) :
    blockEval (2 * len) (inv len w) i = 2 * blockEval len w i := by
  rw [← blockEval_fwd h _ hi, blockEval_congr (List.mem_cons_of_mem _ h) (fun x hx => fwd_inv h w hx) hi]
  simp only [blockEval, mul_sum, mul_assoc]
/-- The end of the inverse transform: blocks of 256 that hold 256 times v, scaled by the inverse of 256. -/
theorem intt_of_blocks {w : ℕ → Fq} {v : Fin 256 → Fq} {c f : Fq} (h : ∀ i : Fin 256, blockEval 256 w i = c * v i)
    (hf : f * c = 1) : (fun k : Fin 256 => f * w k) = intt v :=
  (intt_eq (funext fun i => by rw [ntt_smul, ← blockEval_all, h, ← mul_assoc, hf, one_mul])).symm
/-- Controls: entries 1, 2 and 255 of the table in Appendix B of FIPS 204, and the reversal is not the identity. -/
theorem zetas_appendix : zetas 1 = 4808194 ∧ zetas 2 = 3765607 ∧ zetas 255 = 7648983 ∧ zetas 1 ≠ 1753 := by
  decide +kernel
end Fips204.Ntt

namespace Fips204
open Finset Common
variable {S : Type} [CommRing S] {n : ℕ}

/-- The product of a and f in S[X]/(X^256 + 1). -/
def mul1 (a f : Fin 256 → S) : Fin 256 → S := fun k => ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * f e
theorem ringMul_eq (a : Fin 256 → S) (v : Vec n S) (j : Fin n) : ringMul a v j = mul1 a (Ntt.elt v j) := rfl
theorem elt_scale (c : Fin 256 → ℤ) (v : Vec n S) (j : Fin n) :
    Ntt.elt (scale c v) j = mul1 (fun k => (c k : S)) (Ntt.elt v j) := by
  funext k
  have h := finProdFinEquiv.symm_apply_apply (j, k)
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [Ntt.elt, scale, h.1, h.2]; rfl
theorem elt_scale_int (c : Fin 256 → ℤ) (v : Vec n ℤ) (j : Fin n) : Ntt.elt (scale c v) j = mul1 c (Ntt.elt v j) :=
  elt_scale c v j
theorem sub_le_iff (k e : Fin 256) : k - e ≤ k ↔ e ≤ k := by
  simp only [Fin.le_def, Fin.sub_def]; omega
theorem mul1_comm (a f : Fin 256 → S) : mul1 a f = mul1 f a := by
  funext k
  refine Fintype.sum_equiv (Equiv.subLeft k) _ _ fun e => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, sub_le_iff]
  split_ifs <;> ring
theorem map_mul1 {S' : Type} [CommRing S'] (φ : S →+* S') (a f : Fin 256 → S) (k : Fin 256) :
    φ (mul1 a f k) = mul1 (fun i => φ (a i)) (fun i => φ (f i)) k := by
  simp only [mul1, map_sum, map_mul, apply_ite φ, map_neg]
end Fips204
