import Refine.MoulinMajorityFull.Proof.PointsMix
open MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Finset

variable {K : Type} [Field K]

theorem pts_mixApart (count width : ℕ) : MixApart count width width 1 := by
  intro g r g' r' _ hr _ hr' e
  simp only [one_mul] at e
  have h1 := congr_arg (· % width) e
  have h2 := congr_arg (· / width) e
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h1
  have w : 0 < width := by omega
  simp only [Nat.mul_add_div w, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr', add_zero] at h2
  exact ⟨h2, h1⟩

theorem pts_points_sum (D count width N : ℕ) (hw : 0 < width) (pt : ℕ → K) (row : ℕ → ℕ → K) (rows : List K)
    (hlen : rows.length = count * D) (hrows : ∀ k < D, ∀ g < count, rows.getD (count * k + g) 0 = row k g)
    (ws : List (List K)) (hws : ws = (List.range width).map fun r => (List.range D).map fun k => pt k ^ r)
    (out : List K) (hout : out.length = N) (hN : N ≤ width * count) :
    mixL rows count ws out width 1 = (List.range N).map fun n =>
      ∑ k ∈ range D, pt k ^ (n % width) * row k (n / width) := by
  have hwl : ws.length = width := by simp [hws]
  apply List.ext_getElem (by simp [mixL_length, hout])
  intro n h1 h2
  have hn : n < N := by simpa using h2
  have hg : n / width < count := by
    rw [Nat.div_lt_iff_lt_mul hw]; rw [Nat.mul_comm] at hN; omega
  have hr : n % width < width := Nat.mod_lt _ hw
  have hc : 0 < count := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hN; omega
  have e : width * (n / width) + 1 * (n % width) = n := by rw [one_mul]; exact Nat.div_add_mod n width
  have hat := mixL_getD_at rows count ws out width 1 (hwl ▸ pts_mixApart count width) hg (by rw [hwl]; exact hr)
    (by rw [e, hout]; exact hn)
  rw [e] at hat
  rw [← List.getD_eq_getElem _ 0, hat, List.getElem_map, List.getElem_range, weighL_eq]
  have hcl : (colL rows count (n / width)).length = D := by
    rw [colL_length, hlen, Nat.mul_div_cancel_left _ hc]
  have hwr : (ws.getD (n % width) []).length = D := by simp [hws, hr]
  rw [hwr, hcl, min_self]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < D := Finset.mem_range.1 hk
  rw [colL_getD _ _ _ _ (by rw [hlen, Nat.mul_div_cancel_left _ hc]; exact hk'), hrows k hk' _ hg]
  simp [hws, hr, hk']

theorem pts_le_mul_per (n c : ℕ) (hc : 0 < c) : n ≤ c * ceilDiv n c := by
  unfold ceilDiv
  have := Nat.div_add_mod (n + c - 1) c
  have := Nat.mod_lt (n + c - 1) hc
  omega
end Refine.MoulinMajorityFull
