import MoulinHelped.Witness.PackedCoordinator.CoinJoin
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Coin
open Classical Finset MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.Halt
open MoulinHelped.Packed.CoordinatorWitness.Show
variable {G : Setup} {t : Task G}
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem card_zeroes : #((univ : Finset Kp) ×ˢ {(0 : Kp)}) = Fintype.card Kp :=
  (card_product _ _).trans ((congrArg₂ (· * ·) card_univ (card_singleton (0 : Kp))).trans (Nat.mul_one _))

theorem arith_pair {N s : ℕ} (hN : 2 ^ 22 + 1 < N) (hs : s ≤ 2 ^ 22 * N) : s + N < N * N := by nlinarith

theorem choose_pair (S : Finset (Kp × Kp)) (h : #S ≤ 2 ^ 22 * Fintype.card Kp) : ∃ p, p ∉ S ∧ p.2 ≠ 0 := by
  have hc : #(S ∪ (univ : Finset Kp) ×ˢ {(0 : Kp)}) < Fintype.card Kp * Fintype.card Kp :=
    lt_of_le_of_lt ((card_union_le _ _).trans (le_of_eq (congrArg (#S + ·) card_zeroes)))
      (arith_pair (card_lt_F4 (by norm_num)) h)
  obtain ⟨p, hp⟩ := avoid (S ∪ ((univ : Finset Kp) ×ˢ {(0 : Kp)})) (lt_of_lt_of_eq hc (Fintype.card_prod Kp Kp).symm)
  rw [mem_union, not_or, mem_product, not_and] at hp
  exact ⟨p, hp.1, fun e => hp.2 (mem_univ _) (mem_singleton.2 e)⟩

theorem choose_one (S : Finset Kp) (h : #S ≤ 2 ^ 23) : ∃ a, a ∉ S := avoid S (card_lt_F4 h)

theorem choose_two (S : Finset Kp) (k : ℕ) (h : #S ≤ 2 * k) (hk : k ≤ 3880) :
    ∃ a, a ∉ S ∧ ∀ e ∈ Icc 1 k, a ≠ (e : Kp) := by
  have hi : #((Icc 1 k).image (fun e : ℕ => (e : Kp))) ≤ k := card_image_le.trans (by simp)
  obtain ⟨a, ha⟩ := avoid (S ∪ (Icc 1 k).image (fun e : ℕ => (e : Kp))) (card_lt_F4 ((card_union_le _ _).trans (by omega)))
  rw [mem_union, not_or] at ha
  exact ⟨a, ha.1, fun e he h => ha.2 (mem_image.2 ⟨e, he, h.symm⟩)⟩

theorem choose_q (S : Finset Kq) (h : #S ≤ 2 ^ 18) : ∃ a, a ∉ S :=
  avoid S (by rw [card_F8]; exact lt_of_le_of_lt h (by norm_num [q]))

theorem unlucky_step (ht : Ok t) {x : Bool → Party G → Vals} {E : Vals} (hx : ¬ Unlucky t (values t x)) {b d : Kp}
    (h4 : ∀ c : Fin 8, (E (top t true + 8 + c)).1 = coords b c) (h12 : ∀ c : Fin 8, (E (top t true + 24 + c)).1 = coords d c)
    (hb : ch t (values t x) true 8 + b ≠ 0) (hd : ∀ e ∈ Icc 1 (plan t).k2, ch t (values t x) true 24 + d ≠ (e : Kp)) :
    ¬ Unlucky t (values t (Halt.moved t x E)) := by
  refine not_unlucky hx ?_ ?_ ?_
  · rw [values_moved ht]; funext n; simp
  · rw [ch_moved ht 8 h4]; exact hb
  · intro e he; rw [ch_moved ht 24 h12]; exact hd e he
end MoulinHelped.Packed.CoordinatorWitness.Coin
