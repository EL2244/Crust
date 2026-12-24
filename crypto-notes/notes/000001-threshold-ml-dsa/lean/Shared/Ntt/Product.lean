import Common.Tools.RingSlots
import Shared.Ntt.Spec
open Common Common.Slots
noncomputable section
namespace Shared.Games.Rust.Ntt
open Finset Function

theorem zeta_256 : (1753 : Fq) ^ 256 = -1 := zeta_pow
theorem zeta_512 : (1753 : Fq) ^ 512 = 1 := by
  rw [show 512 = 256 * 2 from rfl, pow_mul, zeta_256]; ring
theorem brv_lt : ∀ i < 256, brv i < 256 := by rewrite [brv_fun]; decide +kernel
theorem brv_brv : ∀ i < 256, brv (brv i) = i := by rewrite [brv_fun]; decide +kernel
theorem root_eq (i : Fin 256) : root i = rt ⟨brv i, brv_lt i i.isLt⟩ := rfl
theorem root_pow (i : Fin 256) : root i ^ 256 = -1 := by rw [root_eq]; exact rt_pow _
theorem ntt_ev (w : Fin 256 → Fq) (i : Fin 256) : ntt w i = ev (root i) w := ntt_form w i

theorem ntt_injective : Injective ntt := fun a b h => ev_injective (funext fun i => by
  have := congrFun h ⟨brv i, brv_lt i i.isLt⟩
  rw [ntt_ev, ntt_ev, root_eq] at this
  simpa only [brv_brv i i.isLt] using this)
theorem ntt_bijective : Bijective ntt := Finite.injective_iff_bijective.1 ntt_injective
theorem intt_ntt (w : Fin 256 → Fq) : intt (ntt w) = w := intt_form ▸ leftInverse_invFun ntt_injective w
theorem ntt_intt (w : Fin 256 → Fq) : ntt (intt w) = w := intt_form ▸ rightInverse_invFun ntt_bijective.2 w
theorem intt_eq {w v : Fin 256 → Fq} (h : ntt v = w) : intt w = v := h ▸ intt_ntt v
theorem carries : Carries := fun _ a v j => funext fun i => by
  simp only [Pi.mul_apply, ntt_ev]; exact ev_ringMul (root_pow i) a v j
theorem ntt_app (A : Mat) (v : Vec 5 Fq) (r : Fin 6) : ntt (elt (A.app v) r) = ∑ j, ntt (A r j) * ntt (elt v j) :=
  funext fun i => by simp only [Finset.sum_apply, Pi.mul_apply, ntt_ev]; exact ev_elt_app (root_pow i) A v r
theorem applies : Applies := fun A v r => intt_eq (ntt_app A v r)
theorem ntt_smul (c : Fq) (w : Fin 256 → Fq) (i : Fin 256) : ntt (fun k => c * w k) i = c * ntt w i := by
  simp only [ntt_form, mul_sum, mul_assoc]

def zetas (m : ℕ) : Fq := 1753 ^ brv m
def lens : List ℕ := [128, 64, 32, 16, 8, 4, 2, 1]
def fwd (len : ℕ) (w : ℕ → Fq) (x : ℕ) : Fq :=
  if x % (2 * len) < len then w x + zetas (128 / len + x / (2 * len)) * w (x + len)
  else w (x - len) - zetas (128 / len + x / (2 * len)) * w x
def inv (len : ℕ) (w : ℕ → Fq) (x : ℕ) : Fq :=
  if x % (2 * len) < len then w x + w (x + len)
  else -zetas (256 / len - 1 - x / (2 * len)) * (w (x - len) - w x)
def blockEval (s : ℕ) (w : ℕ → Fq) (i : ℕ) : Fq := ∑ j ∈ range s, w (s * (i / s) + j) * root i ^ j

theorem mem_lens {len : ℕ} (h : len ∈ lens) :
    len = 128 ∨ len = 64 ∨ len = 32 ∨ len = 16 ∨ len = 8 ∨ len = 4 ∨ len = 2 ∨ len = 1 := by
  simpa only [lens, List.mem_cons, List.not_mem_nil, or_false] using h
theorem brv_pair : ∀ len ∈ lens, ∀ b < 128 / len, brv (128 / len + b) + brv (256 / len - 1 - b) = 256 := by
  rewrite [brv_fun]; decide +kernel
theorem brv_root : ∀ len ∈ lens, ∀ i < 256, ((2 * brv i + 1) * len) % 512 =
    brv (128 / len + i / (2 * len)) + (if i / len % 2 = 0 then 0 else 256) := by
  rewrite [brv_fun]; decide +kernel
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

theorem blockEval_congr {s : ℕ} (h : s ∈ 256 :: lens) {w w' : ℕ → Fq} (e : ∀ x < 256, w x = w' x) {i : ℕ} (hi : i < 256) :
    blockEval s w i = blockEval s w' i :=
  sum_congr rfl fun j hj => by rw [e _ (idx_block h i j hi (mem_range.1 hj))]
theorem blockEval_one (w : ℕ → Fq) (i : ℕ) : blockEval 1 w i = w i := by simp [blockEval]
theorem blockEval_all (w : ℕ → Fq) (i : Fin 256) : blockEval 256 w i = ntt (fun k => w k) i := by
  rw [blockEval, Nat.div_eq_of_lt i.isLt, Nat.mul_zero, Finset.sum_range, ntt_form]
  exact sum_congr rfl fun j _ => by rw [Nat.zero_add]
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
theorem blockEval_inv {len : ℕ} (h : len ∈ lens) (w : ℕ → Fq) {i : ℕ} (hi : i < 256) :
    blockEval (2 * len) (inv len w) i = 2 * blockEval len w i := by
  rw [← blockEval_fwd h _ hi, blockEval_congr (List.mem_cons_of_mem _ h) (fun x hx => fwd_inv h w hx) hi]
  simp only [blockEval, mul_sum, mul_assoc]
theorem intt_of_blocks {w : ℕ → Fq} {v : Fin 256 → Fq} {c f : Fq} (h : ∀ i : Fin 256, blockEval 256 w i = c * v i)
    (hf : f * c = 1) : (fun k : Fin 256 => f * w k) = intt v :=
  (intt_eq (funext fun i => by rw [ntt_smul, ← blockEval_all, h, ← mul_assoc, hf, one_mul])).symm
end Shared.Games.Rust.Ntt
