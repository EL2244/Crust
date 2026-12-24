import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Words in order, spread evenly over an interval -/
namespace Glaze.Game.Fixed.Radius
open Finset
variable {N : ℕ}

theorem card_le {S : Finset (Fin N)} {x y : ℝ} (xy : x ≤ y) (h : ∀ u ∈ S, x ≤ u.val ∧ u.val < y) : (#S : ℝ) ≤ y - x + 1 := by
  have a : #S ≤ #(Ico ⌈x⌉ ⌈y⌉) := card_le_card_of_injOn (fun u => (u.val : ℤ))
    (fun u hu => mem_coe.2 (mem_Ico.2 ⟨Int.ceil_le.2 (by exact_mod_cast (h u hu).1), Int.lt_ceil.2 (by exact_mod_cast (h u hu).2)⟩))
    fun u _ v _ e => Fin.ext (Int.ofNat_inj.1 e)
  have b := Int.card_Ico_of_le _ _ (Int.ceil_mono xy)
  have c : (#S : ℝ) ≤ ⌈y⌉ - ⌈x⌉ := by exact_mod_cast b ▸ (Int.ofNat_le.2 a)
  linarith [Int.le_ceil x, Int.ceil_lt_add_one y]

theorem le_card {S : Finset (Fin N)} {x y : ℝ} (x0 : 0 ≤ x) (yN : y ≤ N) (h : ∀ u : Fin N, x ≤ u.val → u.val < y → u ∈ S) :
    y - x - 1 ≤ #S := by
  have a : Ico ⌈x⌉₊ ⌈y⌉₊ ⊆ S.map Fin.valEmbedding := fun n hn => by
    obtain ⟨p, q⟩ := mem_Ico.1 hn
    have q := Nat.lt_ceil.1 q
    exact mem_map.2 ⟨⟨n, by exact_mod_cast q.trans_le yN⟩, h _ (Nat.ceil_le.1 p) q, rfl⟩
  have b := card_le_card a
  rw [card_map, Nat.card_Ico, tsub_le_iff_right] at b
  have c : (⌈y⌉₊ : ℝ) ≤ #S + ⌈x⌉₊ := by exact_mod_cast b
  linarith [Nat.le_ceil y, Nat.ceil_lt_add_one x0]

theorem spread_le {lo hi v ε A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (e0 : 0 < ε) (big : 100000 * ε ≤ hi - lo) (n : hi - lo - 2 * ε ≤ A + B)
    (hA : A ≤ v - lo + ε) (hB : lo + ε ≤ v → hi - v - ε ≤ B) : lo + A / (A + B) * (hi - lo) - v ≤ 1.0001 * ε := by
  have p : 0 < A + B := by linarith
  rw [sub_le_iff_le_add, ← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ p]
  rcases le_total (lo + ε) v with c | c
  · have := hB c
    rcases le_total (hi - v - ε) 0 with d | d
    · nlinarith [mul_nonneg A0 (neg_nonneg.2 d), mul_nonneg B0 (A0.trans hA), mul_pos e0 p]
    · nlinarith [mul_le_mul_of_nonneg_right hA d, mul_le_mul_of_nonneg_left this (A0.trans hA), mul_pos e0 p]
  · have f : hi - lo ≤ 1.00003 * (A + B) := by linarith
    have := mul_le_mul hA f (by linarith) (A0.trans hA)
    nlinarith [mul_le_mul_of_nonneg_right (show v - lo + ε ≤ 2 * ε by linarith) p.le, mul_pos e0 p]

/-- The place of a word among the words of a set. -/
def rank (U : Finset (Fin N)) (u : Fin N) : ℕ := #(U.filter (· < u))

theorem rank_lt {U : Finset (Fin N)} {u : Fin N} (h : u ∈ U) : rank U u + 1 ≤ #U :=
  card_lt_card (filter_ssubset.2 ⟨u, h, lt_irrefl u⟩)
theorem rank_lt_rank {U : Finset (Fin N)} {u v : Fin N} (h : u ∈ U) (l : u < v) : rank U u + 1 ≤ rank U v :=
  card_lt_card ((ssubset_iff_of_subset (monotone_filter_right _ fun _ _ c => c.trans l)).2
    ⟨u, mem_filter.2 ⟨h, l⟩, fun c => lt_irrefl u (mem_filter.1 c).2⟩)

/-- A set of words that fills an interval up to `e` at both ends has about the length of the interval, and an even spread over the
interval moves each word by little more than `e`. -/
theorem spread {U : Finset (Fin N)} {lo hi e : ℝ} (l0 : 0 ≤ lo) (h1 : hi ≤ N) (e0 : 0 ≤ e) (big : 100000 * (e + 2) ≤ hi - lo)
    (sub : ∀ u ∈ U, lo - e ≤ u.val ∧ u.val < hi + e) (sup : ∀ u : Fin N, lo + e ≤ u.val → u.val < hi - e → u ∈ U) :
    0 < #U ∧ |#U - (hi - lo)| ≤ 2 * e + 1 ∧ ∀ u ∈ U, ∀ A : ℝ, rank U u ≤ A → A ≤ rank U u + 1 →
      |lo + A / #U * (hi - lo) - u.val| ≤ 1.0001 * (e + 2) := by
  have n1 := card_le (by linarith) sub
  have n2 := le_card (by linarith) (by linarith) sup
  refine ⟨by exact_mod_cast (show (0 : ℝ) < #U by linarith), abs_le.2 ⟨by linarith, by linarith⟩, fun u hu A a1 a2 => ?_⟩
  obtain ⟨u1, u2⟩ := sub u hu
  have s : (rank U u : ℝ) + #(U.filter (¬ · < u)) = #U := by exact_mod_cast card_filter_add_card_filter_not _
  have r : (rank U u : ℝ) + 1 ≤ #U := by exact_mod_cast rank_lt hu
  have j0 : (0 : ℝ) ≤ rank U u := Nat.cast_nonneg _
  have j1 : (rank U u : ℝ) ≤ _ := card_le (S := U.filter (· < u)) u1 fun v hv =>
    ⟨(sub v (mem_filter.1 hv).1).1, by exact_mod_cast (mem_filter.1 hv).2⟩
  have k1 := card_le (S := U.filter (¬ · < u)) u2.le fun v hv =>
    ⟨by exact_mod_cast not_lt.1 (mem_filter.1 hv).2, (sub v (mem_filter.1 hv).1).2⟩
  have j2 (c : u.val ≤ hi - e) : _ ≤ (rank U u : ℝ) := le_card (S := U.filter (· < u)) (x := lo + e) (y := u.val) (by linarith)
    (by exact_mod_cast u.2.le) fun v p q => mem_filter.2 ⟨sup v p (q.trans_le c), by exact_mod_cast q⟩
  have k2 (c : lo + e ≤ u.val) := le_card (S := U.filter (¬ · < u)) (x := u.val) (y := hi - e) (Nat.cast_nonneg _) (by linarith)
    fun v p q => mem_filter.2 ⟨sup v (c.trans p) q, not_lt.2 (by exact_mod_cast p)⟩
  have up := spread_le (lo := lo) (hi := hi) (v := u.val) (ε := e + 2) (A := A) (B := #U - A) (by linarith) (by linarith) (by linarith)
    big (by linarith) (by linarith) fun c => by linarith [k2 (by linarith)]
  have down := spread_le (lo := -hi) (hi := -lo) (v := -u.val) (ε := e + 2) (A := #U - A) (B := A) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) fun c => by linarith [j2 (by linarith)]
  rw [add_sub_cancel] at up
  rw [sub_add_cancel, sub_div, div_self (by linarith)] at down
  exact abs_le.2 ⟨by linarith, up⟩

end Glaze.Game.Fixed.Radius
