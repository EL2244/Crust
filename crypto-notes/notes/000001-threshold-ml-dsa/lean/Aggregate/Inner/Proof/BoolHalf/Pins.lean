import Aggregate.Circuit.Proof.Chi.Top
import Aggregate.Inner.Proof.BoolHalf.Tie
import Aggregate.Outer.Proof.Fields.IrreducibleTower
import Aggregate.Outer.Statement.FieldInstances

open Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Iop.Fields
open Aggregate.Circuit.Rounds.Circ.Slot.Each (eachCirc)

namespace Aggregate.Iop.Inner.BoolProof

theorem word_A : word 0x033ce8beddc8a656 = aK := word_eq_ev (by norm_num)

theorem cb_eq_cantor : ∀ j ≤ 63, cb (63 - j) = cantorK (63 - j)
  | 0, _ => by
    rw [cb, cantorK, show cantorLit.getD (63 - 0) 0 = 0x9dc338f8399031b4 by decide +kernel]
    exact word_eq_ev (by norm_num)
  | j + 1, h => by
    have e := cb_eq_cantor j (by omega)
    rw [show 63 - j = 63 - (j + 1) + 1 by omega] at e
    rw [← cb_succ (by omega), e, cantor_chain.2.1 _ (by omega)]

theorem cb_cantor {i : ℕ} (hi : i ≤ 63) : cb i = cantorK i := by
  have := cb_eq_cantor (63 - i) (by omega)
  rwa [show 63 - (63 - i) = i by omega] at this

theorem cb_8 : cb 8 = t1K := by rw [cb_cantor (by norm_num), cantor_chain.2.2.1]
theorem cb_16 : cb 16 = t2K := by rw [cb_cantor (by norm_num), cantor_chain.2.2.2.1]
theorem cb_32 : cb 32 = t3K := by rw [cb_cantor (by norm_num), cantor_chain.2.2.2.2]

theorem pinned_ok (s : ℕ) (msg : ℕ → ℕ → W) :
    Bool8.Ok (⟨xK, word 0x033ce8beddc8a656, cb 8, cb 16, cb 32, Y, s, eachCirc, msg⟩ : Bool8 K E4) Fields.β := by
  refine ⟨?_, ?_, ?_, β_apply, form_each⟩
  · show word 0x033ce8beddc8a656 ^ 8 + word 0x033ce8beddc8a656 ^ 4 + word 0x033ce8beddc8a656 ^ 3 +
      word 0x033ce8beddc8a656 + 1 = 0
    rw [word_A]; exact aK_root
  · show LinearIndependent (ZMod 2) fun p : Fin 8 × Fin 2 × Fin 2 × Fin 2 =>
      word 0x033ce8beddc8a656 ^ (p.1 : ℕ) * cb 8 ^ (p.2.1 : ℕ) * cb 16 ^ (p.2.2.1 : ℕ) *
        cb 32 ^ (p.2.2.2 : ℕ)
    rw [word_A, cb_8, cb_16, cb_32]; exact tower_linearIndependent
  · exact Chi.pair_of_powers (by norm_num) (Chi.root_powers mod4 mod4_monic mod4_natDegree)

end Aggregate.Iop.Inner.BoolProof
