import Pingo.Engine.Proof.CircuitSum
import Common.Tools.Mean
/-! Lemma C1 for the circuit for the coin. -/
noncomputable section
namespace Pingo.Engine.Proof.Wires
open Common Function Classical
variable {T' nE far : ℕ}

/-- The fair bits of an attempt in the two forms. -/
def bitsEquiv (nE : ℕ) : (FairBit nE → Bit) ≃ Coin.CoinBits nE where
  toFun := coinBits
  invFun b
    | .inl (t, .inl i) => tb ((if t = 0 then b.1.1 else b.1.2).1 i)
    | .inl (t, .inr i) => tb ((if t = 0 then b.1.1 else b.1.2).2 i)
    | .inr s => tb (b.2 s)
  left_inv r := by
    funext i
    rcases i with ⟨t, i | i⟩ | s
    · fin_cases t <;> exact tb_decide _
    · fin_cases t <;> exact tb_decide _
    · exact tb_decide _
  right_inv b := by
    have k : ∀ c : Bool, decide (tb c = 1) = c := by decide
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) ?_ <;> funext i <;> exact k _

theorem coin_law : (coinCircuit T' nE far).law = Coin.coinLaw nE far := by
  unfold Circuit.law Coin.coinLaw
  rw [← unif_map_equiv (α := (coinCircuit T' nE far).Fair → Bit) (bitsEquiv nE), PMF.map_comp]
  rfl

theorem coinCircuit_claim : CoinCircuit := fun _ _ _ hn hK =>
  ⟨⟨coin_reads hn, coin_ordered, coin_computes hn hK⟩, coin_law, order_length hn, products_length hn⟩

end Pingo.Engine.Proof.Wires
