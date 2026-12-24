import Cost.Proof.Control.Size
import MoulinMajority.Counted.CombinedNumbers
import MoulinMajority.Witness.Runs.RestQuad
/-! # The example prices and sizes can be met -/
namespace MoulinMajority.Counted.Witness
/-- The largest example prices at g = 2^e. -/
def prices (e : ℕ) : Cheaters.Prices := ⟨⟨2 ^ 24, 2 ^ 20, 2 ^ e / 2, 2 ^ e, 2 ^ 24⟩, 2 ^ 24⟩
/-- These prices meet Priced, and a fit setup meets Within at each count of messages. At both values of g in the rows, the library charges a key generation
of ML-KEM as much as 257 permutations. No claim says that the prices are true of a setup, kit, sampler or search. -/
def PricesMet : Prop := (∀ e, Forgery.Numbers.Priced e (prices e).toPrices ∧ Combined.Numbers.Priced e (prices e)) ∧
  (∃ G : Setup, G.Ok ∧ ∀ m ε, Forgery.Numbers.Within G ⟨2 ^ m, 2 ^ 30, ε⟩ m ∧ Combined.Numbers.Within G ⟨2 ^ m, 2 ^ 33, ε⟩ m) ∧
  ∀ e ∈ [13, 18], ∀ G (k : Kit G) D (d : Shared.Gauss.Dig), (library k D (prices e).toPrices).fee 9 (Cost.Data.code d) = 257 * (prices e).g
theorem dig_size (d : Shared.Gauss.Dig) : (Cost.Data.code d).size = 514 := (Cost.bytes_size (List.ofFn d)).trans (by rw [List.length_ofFn])
theorem fee_nine {G} (k : Kit G) (D y v) : (library k D y).fee 9 v = y.κ * v.size := rfl
theorem kem_price : ∀ e ∈ [13, 18], (prices e).κ * 514 = 257 * (prices e).g := by decide +kernel
theorem prices_met : PricesMet :=
  ⟨fun _ => ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩,
    ⟨MoulinMajority.Witness.quad, MoulinMajority.Witness.quad_ok, fun _ _ => ⟨⟨by decide, le_rfl, le_rfl⟩, by decide, le_rfl, le_rfl⟩⟩, fun e he _ k D d => by
      rw [fee_nine, dig_size, kem_price e he]⟩
end MoulinMajority.Counted.Witness
