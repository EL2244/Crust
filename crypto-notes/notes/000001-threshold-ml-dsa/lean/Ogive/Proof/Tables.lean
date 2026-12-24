import Ogive.Statement
import Common.Tools.Ring
/-! # The tables of a stage sum to the word, and the shares sum to the key -/
noncomputable section
namespace Ogive
open Classical Function Common
open Finset hiding image
open Three
variable {Γ : Setting}

theorem two_zero (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a
theorem below_lt {α : Type} [Zero α] {m n : ℕ} (x : Fin m → α) {k : Fin m} (h : k.val < n) : below n x k = x k := if_pos h
theorem clip_self {s : ℕ} {k : Fin 64} (h : k.val < s) (w : Word) : clip s k w k = w k := if_pos ⟨le_rfl, h⟩
theorem veiled_self (g : Fin 3) (x : Masks Γ) (k : Fin 64) : veiled g x k k = if g = 0 then 1 else 0 := by simp [veiled]
theorem cancel_sum (x : Masks Γ) (e : Fin 64) : ∑ k with k ≤ e, cancel x k e = 0 := by
  have : (univ.filter (· ≤ e)) = insert e (univ.filter (· < e)) := by ext k; simp [le_iff_eq_or_lt]
  rw [this, sum_insert (by simp), sum_congr rfl fun k hk => show cancel x k e = x.2.1 k e from if_pos (mem_filter.1 hk).2]
  simp only [cancel, lt_irrefl, if_false, if_true]; exact two_zero _
section
variable {s : ℕ} (o : Fin 3 → Counts Γ) (b : Fin 3 → Fin 64 → Γ.ρ.Circle → ZMod 2) (x : Fin 3 → Masks Γ) {k e : Fin 64}
theorem two : (2 : ZMod 2) = 0 := rfl
/-- The rows of all places at one value. -/
theorem rows_sum (hk : k.val < s) (he : k ≤ e ∧ e.val < s) (v : Γ.ρ.Circle) (y : Fin 3 → Γ.ρ.Circle) (hy : ∀ p, o p k + o (p + 2) k + y p + Γ.ρ.lo = v) :
    ∑ p, (tables s p o b x).1 k (y p) e = (∑ g, b g k v) * (∑ g, veiled g (x g) k e) + ∑ p, (cancel (x p) k e + (x p).2.2.2 k (y p) e) := by
  simp only [tables, below_lt _ hk, clip, if_pos he, hy, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  linear_combination ((x 0).2.2.1 k (some v) e + (x 1).2.2.1 k (some v) e + (x 2).2.2.1 k (some v) e) * two
theorem pads_sum (hk : k.val < s) (he : k ≤ e ∧ e.val < s) : ∑ p, (tables s p o b x).2 k e = ∑ p, (x p).2.2.2 k (o (p + 1) k) e := by
  simp only [tables, below_lt _ hk, clip, if_pos he, Fin.sum_univ_three, Pi.add_apply, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl]
  linear_combination ((x 0).2.2.1 k none e + (x 1).2.2.1 k none e + (x 2).2.2.1 k none e) * two
theorem three_sum {M : Type} [AddCommMonoid M] (a : Fin 3 → M) (p : Fin 3) : a p + a (p + 2) + a (p + 1) = ∑ g, a g := by
  fin_cases p <;> simp [Fin.sum_univ_three] <;> abel
theorem place_sum (hk : k.val < s) (he : k ≤ e ∧ e.val < s) :
    ∑ p, ((tables s p o b x).1 k (o (p + 1) k) e + (tables s p o b x).2 k e) =
      (∑ g, b g k (∑ g, o g k + Γ.ρ.lo)) * (∑ g, veiled g (x g) k e) + ∑ p, cancel (x p) k e := by
  rw [sum_add_distrib, rows_sum o b x hk he _ _ fun p => congrArg (· + _) (three_sum (o · k) p), pads_sum o b x hk he, sum_add_distrib,
    add_assoc, add_assoc, two_zero, add_zero]
theorem veiled_sum : ∑ g, veiled g (x g) k k = 1 := by simp [veiled_self]
end
theorem triple_sum (s : Γ.Party → Pair) {S : Three.Seats Γ} (h : Seated .three S) : ∑ g, triple s S g = 3 • ∑ v, s v := by
  have inj : Injective S := StrictMono.injective h
  rw [← sum_add_sum_compl (univ.image S) s, sum_image fun a _ b _ e => inj e]
  simp only [triple, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_add, ← smul_sum, Fin.sum_univ_three]
  show 3 • s (S 2) + 3 • s (S 0) + 3 • s (S 1) + _ = _; abel
theorem word_apply {s : ℕ} (o : Fin 3 → Counts Γ) b (x : Fin 3 → Masks Γ) {e : Fin 64} (he : e.val < s) :
    (∑ p, Front.share p o (tables s p o b x)) e = ∑ k with k ≤ e, (∑ g, b g k (∑ g, o g k + Γ.ρ.lo)) * ∑ g, veiled g (x g) k e := by
  simp only [Front.share, Finset.sum_apply, Pi.add_apply]
  rw [sum_comm, ← sum_filter_add_sum_filter_not univ (· ≤ e), sum_eq_zero (s := filter (¬ · ≤ e) _) fun k hk => by
    have := (mem_filter.1 hk).2
    refine sum_eq_zero fun p _ => ?_
    by_cases hs : k.val < s <;> simp [tables, below, clip, hs, this], add_zero,
    sum_congr (s₁ := filter (· ≤ e) univ) rfl fun k hk => place_sum o b x (k := k) (e := e) (lt_of_le_of_lt (mem_filter.1 hk).2 he) ⟨(mem_filter.1 hk).2, he⟩,
    sum_add_distrib, sum_comm (s := filter _ _) (f := fun k p => cancel (x p) k e), sum_eq_zero fun p _ => cancel_sum (x p) e, add_zero]
theorem words : Words := by
  intro Γ s o b x _ bit word
  refine ⟨funext fun e => ?_, fun e he h => ?_⟩
  · by_cases he : e.val < s
    · rw [show word e = _ from word_apply o b x he, Finset.sum_apply, sum_filter, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ≤ e
      · simp [hk, lt_of_le_of_lt (show k.val ≤ e.val from hk) he, clip, he, bit]
      · simp [hk, clip]
    · simp only [word, Front.share, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, clip, he, and_false, if_false, smul_zero, sum_const_zero]
      refine sum_eq_zero fun p _ => sum_eq_zero fun k _ => ?_
      by_cases hs : k.val < s <;> simp [tables, below, clip, hs, he]
  · rw [show word e = _ from word_apply o b x he, sum_eq_single e]
    · rw [veiled_sum, mul_one]
    · intro k hk ne; rw [show ∑ g, b g k _ = 0 from h k (lt_of_le_of_ne (mem_filter.1 hk).2 ne), zero_mul]
    · simp
end Ogive
