import Refine.GlazeLevers.Statement.Weighed
import Refine.GlazeLevers.Proof.Lanes.Reduced
/-! # The forms complete the squares -/
noncomputable section
namespace Refine.GlazeLevers.Lanes
open Finset
open Glaze (F)
open GlazeLasting.Layout (value)

def Ordered (l : List (ℕ × ℕ × ℕ)) : Prop := l.Pairwise fun k j => ¬ (j.1 < k.1 ∧ (j.2.1 = k.1 ∨ j.2.1 = k.2.1))
def Closed (l : List (ℕ × ℕ × ℕ)) : Prop := ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 ∧ x.2.1 < y.2.1 → ∃ z ∈ l, z.1 = x.2.1 ∧ z.2.1 = y.2.1
instance (l) : Decidable (Ordered l) := by unfold Ordered; infer_instance
instance (l) : Decidable (Closed l) := by unfold Closed; infer_instance
theorem order_all : ∀ n < 24, 4 ≤ n → ∀ d ∈ [6, 7], ∀ tree, Ordered (Coin.crossList n d tree) ∧ Closed (Coin.crossList n d tree) := by decide +kernel
open Classical
variable {L : Layout} (g w ω : ℕ → F)
/-- The facts on crosses do not read the masks. -/
theorem real (h : L.Fits) : L.crosses.length ≤ 31 ∧ (L.crosses.map fun x => (x.1, x.2.1)).Nodup ∧ ∀ x ∈ L.crosses, x.1 < x.2.1 ∧ x.2.1 < L.sources ∧ x.2.2 < 55 := by
  obtain ⟨-, -, -, -, a, b, c, -⟩ := h
  rw [Layout.crosses_eq]; exact Coin.cross_all _ (by omega) a _ (by simpa using c) _
theorem order (h : L.Fits) : Ordered L.crosses ∧ Closed L.crosses := by
  obtain ⟨-, -, -, -, a, b, c, -⟩ := h
  rw [Layout.crosses_eq]; exact order_all _ (by omega) a _ (by simpa using c) _
theorem stable {k m} (hk : k ≤ m) (hm : m ≤ L.crosses.length) {y} (hy : ∀ j, (hj : j < m) → k ≤ j → (L.crosses[j].1, L.crosses[j].2.1) ≠ y) :
    upTo L g w ω m y = upTo L g w ω k y := by
  induction m with
  | zero => rw [Nat.le_zero.1 hk]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | c
    · rfl
    · rw [upTo_succ L g w ω hm, Function.update_of_ne (hy m (by omega) (by omega)).symm, ih (by omega) (by omega) fun j hj => hy j (by omega)]
theorem off (y) (hy : ∀ x ∈ L.crosses, (x.1, x.2.1) ≠ y) : L.factors g w ω y = 0 := upTo_all L g w ω ▸ upTo_zero L g w ω le_rfl fun _ _ => hy _ (List.getElem_mem _)
theorem apart (h : L.Fits) {j k} (hj : j < L.crosses.length) (hk : k < L.crosses.length) (e : (L.crosses[j].1, L.crosses[j].2.1) = (L.crosses[k].1, L.crosses[k].2.1)) : j = k :=
  (List.Nodup.getElem_inj_iff (real h).2.1 (i := j) (j := k) (hi := by simpa using hj) (hj := by simpa using hk)).1 (by simpa using e)
theorem on (h : L.Fits) {k} (hk : k < L.crosses.length) : let c := L.factors g w ω; let s := L.crosses[k].1; let t := L.crosses[k].2.1
    c (s, t) = (g k - 2 * ∑ r ∈ range s, w r * c (r, s) * c (r, t)) / (2 * (w s * ω s)) := by
  intro c s t
  have old (r u) (hr : r < s) (hu : u = s ∨ u = t) : c (r, u) = upTo L g w ω k (r, u) := by
    refine (congrFun (upTo_all L g w ω) _).symm.trans (stable g w ω hk.le le_rfl fun j hj kj e => ?_)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rcases Nat.eq_or_lt_of_le kj with rfl | lt
    · omega
    · exact List.pairwise_iff_getElem.1 (order h).1 k j hk hj lt ⟨e1 ▸ hr, e2 ▸ hu⟩
  rw [sum_congr rfl fun r m => by rw [old r s (mem_range.1 m) (.inl rfl), old r t (mem_range.1 m) (.inr rfl)]]
  refine ((congrFun (upTo_all L g w ω) _).symm.trans (stable g w ω (k := k + 1) hk le_rfl fun j hj kj e => by have := apart h hj hk e; omega)).trans ?_
  rw [upTo_succ L g w ω hk, Function.update_self]
/-- A sum over the crosses as a sum over pairs of sources. -/
theorem over_pairs (h : L.Fits) (φ : ℕ × ℕ → F) (z : ∀ y, (∀ x ∈ L.crosses, (x.1, x.2.1) ≠ y) → φ y = 0) :
    ∑ s ∈ range L.sources, ∑ t ∈ range L.sources, φ (s, t) = ∑ x ∈ range L.crosses.length, φ (L.crosses[x]!.1, L.crosses[x]!.2.1) := by
  rw [← sum_product', ← sum_image (f := φ) (s := range L.crosses.length) (g := fun x : ℕ => (L.crosses[x]!.1, L.crosses[x]!.2.1)) fun j hj k hk e => by
    have hj := mem_range.1 hj; have hk := mem_range.1 hk
    exact apart h hj hk (by simpa [hj, hk] using e)]
  refine (sum_subset (fun y m => ?_) fun y _ n => z y fun x m e => n ?_).symm
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 m
    have hx := mem_range.1 hx
    have := (real h).2.2 _ (List.getElem_mem hx)
    rw [getElem!_pos _ x hx]; simp; omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact mem_image.2 ⟨i, mem_range.2 hi, by rw [getElem!_pos _ i hi, e]⟩
theorem form_value (h : L.Fits) (a : ℕ → F) {s} (hs : s < L.sources) :
    value a (L.form g w ω s) = ω s * a s + ∑ t ∈ range L.sources, L.factors g w ω (s, t) * a t := by
  have := over_pairs h (fun y => if y.1 = s then L.factors g w ω y * a y.2 else 0) fun y hy => by rw [off g w ω y hy]; simp
  rw [sum_eq_single_of_mem s (mem_range.2 hs) fun r _ n => by simp [n]] at this
  simp only [if_true] at this
  rw [this, Layout.form, value, List.map_cons, List.sum_cons, List.map_map]
  congr 1
  generalize L.factors g w ω = c
  generalize L.crosses = l
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.filter_append, List.map_append, List.sum_append, ih, List.length_append, List.length_singleton, sum_range_succ]
    congr 1
    · exact sum_congr rfl fun i m => by rw [List.getElem!_append_left _ _ _ (mem_range.1 m)]
    · by_cases e : x.1 = s <;> simp [e]
theorem squared : Squared := by
  intro L g w ω a h nz
  set c := L.factors g w ω with hc
  have low (s t) (e : t ≤ s) : c (s, t) = 0 := off g w ω _ fun x m q => by have := ((real h).2.2 x m).1; cases q; omega
  have cut (φ : ℕ → F) (t) (ht : t < L.sources) (z : ∀ r, t ≤ r → φ r = 0) : ∑ r ∈ range L.sources, φ r = ∑ r ∈ range t, φ r :=
    (sum_subset (range_subset_range.2 ht.le) fun r _ n => z r (by simpa using n)).symm
  -- the factor of a_t a_u for t below u, and zero else
  let M (y : ℕ × ℕ) : F := if y.1 < y.2 then 2 * (w y.1 * ω y.1) * c y + 2 * ∑ r ∈ range y.1, w r * c (r, y.1) * c (r, y.2) else 0
  have pairs : ∑ x ∈ range L.crosses.length, g x * (a L.crosses[x]!.1 * a L.crosses[x]!.2.1) = ∑ s ∈ range L.sources, ∑ t ∈ range L.sources, M (s, t) * (a s * a t) := by
    rw [over_pairs h (fun y => M y * (a y.1 * a y.2)) fun y hy => ?_]
    · refine sum_congr rfl fun x m => ?_
      have hx := mem_range.1 m
      obtain ⟨b1, b2, -⟩ := (real h).2.2 _ (List.getElem_mem hx)
      have := on g w ω h hx
      have two : (2 : F) ≠ 0 := by decide
      simp only [M, getElem!_pos L.crosses x hx, if_pos b1]
      rw [show c (L.crosses[x].1, L.crosses[x].2.1) = _ from this, mul_div_cancel₀ _ (mul_ne_zero two (nz _ (by omega)))]
      ring
    · simp only [M]
      split
      · rw [show c y = 0 from off g w ω y hy, sum_eq_zero fun r _ => ?_]
        · ring
        · by_contra n
          obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 n
          have e1 := mt (off g w ω (r, y.1)) (mul_ne_zero_iff.1 n1).2; have e2 := mt (off g w ω (r, y.2)) n2
          push Not at e1 e2
          obtain ⟨u, mu, eu⟩ := e1; obtain ⟨v, mv, ev⟩ := e2
          obtain ⟨z, mz, z1, z2⟩ := (order h).2 u mu v mv ⟨(Prod.mk.inj eu).1.trans (Prod.mk.inj ev).1.symm, by rwa [(Prod.mk.inj eu).2, (Prod.mk.inj ev).2]⟩
          exact hy z mz (by rw [z1, z2, (Prod.mk.inj eu).2, (Prod.mk.inj ev).2])
      · ring
  let N (t u : ℕ) : F := ∑ r ∈ range L.sources, w r * c (r, t) * c (r, u)
  have sym (t u) : N t u = N u t := sum_congr rfl fun _ _ => by ring
  have square : ∑ s ∈ range L.sources, w s * (∑ t ∈ range L.sources, c (s, t) * a t) ^ 2 = ∑ t ∈ range L.sources, ∑ u ∈ range L.sources, N t u * (a t * a u) := by
    simp only [N, sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun r _ => by ring
  have halves : ∑ t ∈ range L.sources, ∑ u ∈ range L.sources, N t u * (a t * a u) =
      ∑ t ∈ range L.sources, N t t * a t ^ 2 + ∑ t ∈ range L.sources, ∑ u ∈ range L.sources, (if t < u then 2 * N t u else 0) * (a t * a u) := by
    have split (t u) : N t u * (a t * a u) = (if t = u then N t t * a t ^ 2 else 0) + (if t < u then N t u else 0) * (a t * a u) + (if u < t then N u t else 0) * (a u * a t) := by
      rcases lt_trichotomy t u with q | rfl | q
      · rw [if_neg q.ne, if_pos q, if_neg q.not_gt]; ring
      · simp [sq]
      · rw [if_neg q.ne', if_neg q.not_gt, if_pos q, sym]; ring
    simp only [split, sum_add_distrib, sum_ite_eq]
    rw [sum_comm (f := fun t u => (if u < t then N u t else 0) * (a u * a t)), add_assoc, ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun t m => if_pos m
    · refine sum_congr rfl fun t _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ => by split <;> ring
  rw [pairs, sum_congr rfl fun s m => by rw [form_value g w ω h a (mem_range.1 m), ← hc, add_sq, mul_add, mul_add], sum_add_distrib, sum_add_distrib, square, halves]
  simp only [Layout.reduced, ← hc, ← sum_add_distrib]
  refine sum_congr rfl fun t m => ?_
  have ht := mem_range.1 m
  have n (u) : N t u = ∑ r ∈ range t, w r * c (r, t) * c (r, u) := cut _ t ht fun r hr => by rw [low r t hr]; ring
  have e : ∑ u ∈ range L.sources, M (t, u) * (a t * a u) = w t * (2 * (ω t * a t) * ∑ u ∈ range L.sources, c (t, u) * a u) +
      ∑ u ∈ range L.sources, (if t < u then 2 * N t u else 0) * (a t * a u) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    simp only [M, n]
    split
    · ring
    · rw [low t u (by omega)]; ring
  rw [e, n t, sum_congr rfl (f := fun r => w r * c (r, t) ^ 2) (g := fun r => w r * c (r, t) * c (r, t)) fun _ _ => by ring]
  ring
end Refine.GlazeLevers.Lanes
