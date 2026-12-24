import Nunatak.Band.Statement.Protocol
import Mathlib.FieldTheory.Finite.GaloisField
/-! # The MAC on 26 blocks exists -/
noncomputable section
namespace Nunatak.Band.Witness
open Classical Common Protocol
open Nunatak.Protocol (Eta)

theorem card_opened : Nat.card (Eta × Omega) ≤ (2 ^ 256) ^ 26 := by
  have e1 : Nat.card Eta = 16 ^ 1536 := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have e2 : Nat.card Omega = 256 ^ 48 := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
  rw [Nat.card_prod, e1, e2]
  decide +kernel

/-- The MAC on `(η, ω)` that `Total` takes exists: the field with `2^256` elements and an injective encoding in 26 blocks (any injection,
found by counting). So the premises of `Total` on the MAC can be met. Its number `26/2^256` is at most `2^-251`, and `Reduces` is the
claim that makes this number the chance of a false value for a request. -/
theorem designMac : ∃ M : Mac, M.blocks = 26 ∧ Fintype.card M.F = 2 ^ 256 ∧ M.loss 1 0 ≤ 1 / 2 ^ 251 := by
  let _ : Fintype (GaloisField 2 256) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 256) = 2 ^ 256 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 256 (by norm_num)
  have hle : Fintype.card (Eta × Omega) ≤ Fintype.card (Fin 26 → GaloisField 2 256) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fun, hc, Fintype.card_fin]
    exact card_opened
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨⟨GaloisField 2 256, 26, f, f.injective⟩, rfl, hc, ?_⟩
  simp only [Mac.loss, hc]
  rw [Nat.cast_zero, zero_div, add_zero]
  norm_num
end Nunatak.Band.Witness
