import Nunatak.Statement.Adder
/-! # The count of bits sent by the adder

The dealer sends one bit at each dealt slot and nothing elsewhere, and each evaluator sends one bit at each place from the
end of the first digit on. For a first digit of two or three places this is `4b - 6 + 3κ` bits in all. -/
noncomputable section
namespace Nunatak.Adder
open Classical Finset

/-- The slots, as four blocks: carries, first products, masks and step products. -/
def slotEquiv (n : ℕ) : Slot n ≃ Fin n ⊕ Fin 4 ⊕ Fin n ⊕ Fin n where
  toFun
    | .carry i => .inl i
    | .first j => .inr (.inl j)
    | .mask i => .inr (.inr (.inl i))
    | .prod i => .inr (.inr (.inr i))
  invFun
    | .inl i => .carry i
    | .inr (.inl j) => .first j
    | .inr (.inr (.inl i)) => .mask i
    | .inr (.inr (.inr i)) => .prod i
  left_inv l := by cases l <;> rfl
  right_inv x := by rcases x with i | j | i | i <;> rfl

theorem sum_fin_ite (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i : Fin n, if P i.val then (1 : ℕ) else 0) = #{i ∈ range n | P i} := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if P i then (1 : ℕ) else 0), ← card_filter]

theorem card_dealt (S : Shape) (hS : S.Ok) :
    #{l : Slot S.n | Dealt S l} = (S.n - 1) + firstCount S.w + (S.b - S.w) := by
  obtain ⟨hw, hwb, hbn⟩ := hS
  rw [card_filter, ← (slotEquiv S.n).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have h1 : (∑ i : Fin S.n, if Dealt S ((slotEquiv S.n).symm (.inl i)) then (1 : ℕ) else 0) = S.n - 1 := by
    rw [show (∑ i : Fin S.n, if Dealt S ((slotEquiv S.n).symm (.inl i)) then (1 : ℕ) else 0) =
        ∑ i : Fin S.n, if 0 < i.val then (1 : ℕ) else 0 from
      sum_congr rfl fun i _ => by split_ifs <;> simp_all [slotEquiv, Dealt]]
    rw [sum_fin_ite S.n (fun i => 0 < i),
      show (range S.n).filter (fun i => 0 < i) = Ico 1 S.n by ext i; simp; omega, Nat.card_Ico]
  have h2 : (∑ j : Fin 4, if Dealt S ((slotEquiv S.n).symm (.inr (.inl j))) then (1 : ℕ) else 0) =
      firstCount S.w := by
    rw [show (∑ j : Fin 4, if Dealt S ((slotEquiv S.n).symm (.inr (.inl j))) then (1 : ℕ) else 0) =
        ∑ j : Fin 4, if j.val < firstCount S.w then (1 : ℕ) else 0 from
      sum_congr rfl fun i _ => by split_ifs <;> simp_all [slotEquiv, Dealt]]
    rcases hw with h | h <;> simp [h, firstCount]
  have h3 : (∑ i : Fin S.n, if Dealt S ((slotEquiv S.n).symm (.inr (.inr (.inl i)))) then (1 : ℕ) else 0) = 0 :=
    sum_eq_zero fun i _ => by simp [slotEquiv, Dealt]
  have h4 : (∑ i : Fin S.n, if Dealt S ((slotEquiv S.n).symm (.inr (.inr (.inr i)))) then (1 : ℕ) else 0) =
      S.b - S.w := by
    rw [show (∑ i : Fin S.n, if Dealt S ((slotEquiv S.n).symm (.inr (.inr (.inr i)))) then (1 : ℕ) else 0) =
        ∑ i : Fin S.n, if S.w ≤ i.val ∧ i.val < S.b then (1 : ℕ) else 0 from
      sum_congr rfl fun i _ => by split_ifs <;> simp_all [slotEquiv, Dealt]]
    rw [sum_fin_ite S.n (fun i => S.w ≤ i ∧ i < S.b),
      show (range S.n).filter (fun i => S.w ≤ i ∧ i < S.b) = Ico S.w S.b by ext i; simp; omega, Nat.card_Ico]
  rw [h1, h2, h3, h4]; ring

theorem card_sends (S : Shape) (hS : S.Ok) : #{p : Fin S.n | S.w ≤ p.val} = S.n - S.w := by
  obtain ⟨_, hwb, hbn⟩ := hS
  have h : #{p : Fin S.n | S.w ≤ p.val} = ∑ i : Fin S.n, if S.w ≤ i.val then (1 : ℕ) else 0 := by
    rw [card_filter]
  rw [h, sum_fin_ite S.n (fun i => S.w ≤ i),
    show (range S.n).filter (fun i => S.w ≤ i) = Ico S.w S.n by ext i; simp; omega, Nat.card_Ico]

theorem count : Count := by
  intro S hS
  refine ⟨fun iA iB iC sA sB => ⟨fun l hl => ?_, fun p hp => ?_⟩, ?_⟩
  · simp [run, hl]
  · have h1 : ¬ (S.w ≤ p.val ∧ p.val < S.b) := fun h => by omega
    have h2 : ¬ S.b ≤ p.val := fun h => by have := hS.2.1; omega
    simp [run, Local.sends, h1, h2]
  · rw [card_dealt S hS, card_sends S hS]
    obtain ⟨hw, hwb, hbn⟩ := hS
    rcases hw with h | h <;> rw [h] at hwb ⊢ <;> simp [firstCount] <;> omega
end Nunatak.Adder
