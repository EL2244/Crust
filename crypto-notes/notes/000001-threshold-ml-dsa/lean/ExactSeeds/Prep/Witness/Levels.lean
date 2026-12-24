import ExactSeeds.Prep.Proof.Exists
/-! # The number of places of the table of indicators

With `m` entered bits the table has about `2^(2m + 1)` places, so `m + 1` levels of eight hold all its rows. -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset

theorem card_place (n : ℕ) (ι Node : Type) [Fintype ι] [Fintype Node] : Fintype.card (In n ι) ≤ Nat.card (Place n ι Node) ∧
    Nat.card (Place n ι Node) ≤ Fintype.card (In n ι) + Fintype.card Node + 6 * 6 * n * 64 := by
  rw [Nat.card_eq_fintype_card]
  refine ⟨Fintype.card_le_of_injective .enter fun _ _ h => Place.enter.inj h, ?_⟩
  let code : Place n ι Node → In n ι ⊕ Node ⊕ Fin 6 × Batch.Use × Fin n × Fin 64
    | .enter x => .inl x
    | .node x => .inr (.inl x)
    | .opens (.top l e) => .inr (.inr (0, (.low, false), l, e.castLE (by decide)))
    | .opens (.high u l e) => .inr (.inr (1, u, l, e.castLE (by decide)))
    | .opens (.mid u l e) => .inr (.inr (2, u, l, e.castLE (by decide)))
    | .opens (.theta u l e) => .inr (.inr (3, u, l, e.castLE (by decide)))
    | .diff l => .inr (.inr (4, (.low, false), l, 0))
    | .sum l => .inr (.inr (4, (.low, true), l, 0))
    | .power u l e => .inr (.inr (5, u, l, e))
  have use : Fintype.card Batch.Use = 6 := by decide
  refine (Fintype.card_le_of_injective code fun a b h => ?_).trans_eq ?_
  · rcases a with _ | _ | (_ | _ | _ | _) | _ | _ | _ <;> rcases b with _ | _ | (_ | _ | _ | _) | _ | _ | _ <;> simp_all [code]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, use]
    ring
theorem card_cell (n : ℕ) (ι : Type) [Fintype ι] :
    Fintype.card (Proof.Table.Cell n ι) = 2 * (2 ^ Fintype.card (In n ι) * 2 ^ Fintype.card (In n ι)) := by
  refine (Fintype.ofEquiv_card _).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, Fintype.card_fun, ZMod.card]
theorem room (n : ℕ) (ι : Type) [Fintype ι] (m a : ℕ) (hm : Fintype.card (In n ι) = m) (large : 25 ≤ m) (pos : 1 ≤ a)
    (small : m + 6 * 6 * n * 64 + a ≤ 2 ^ 25) : m + 1 ≤ Nat.card (Place n ι (Proof.Table.Cell n ι)) + a ∧
      Nat.card (Place n ι (Proof.Table.Cell n ι)) + a < 8 ^ (m + 1) := by
  obtain ⟨h₁, h₂⟩ := card_place n ι (Proof.Table.Cell n ι)
  rw [card_cell, hm] at h₂
  rw [hm] at h₁
  refine ⟨by omega, ?_⟩
  have le : 2 ^ 25 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos large
  rw [show (8 : ℕ) = 2 * 2 * 2 from rfl, pow_succ, mul_pow, mul_pow]
  generalize 2 ^ m = x at *
  have : 1 ≤ x := by omega
  nlinarith [Nat.mul_le_mul this this, Nat.mul_le_mul_left (x * x) this, Nat.mul_le_mul_left x this]
end ExactSeeds.Prep.Witness
