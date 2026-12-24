import Common.Hops.Proof.Eval
import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Proof.Library.Absorb.Find
import Rime.Counted.Proof.Library.Absorb.Span
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.Game.Answer
import Rime.Counted.Proof.Library.Game.Open
import Rime.Counted.Proof.Library.MainLow
import Rime.Counted.Proof.Library.Potential.Kept
import Rime.Counted.Proof.Library.Replies.Answer
import Rime.Counted.Proof.Library.Replies.Lead
import Rime.Counted.Proof.Library.Stream.LazyOps
import Rime.Counted.Proof.Library.Stream.Ops
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Library.Tables.Ans
open Cost.Val Cost.Circuit Cost.Circuit.Ab Cost.Circuit.Lazy
variable {L : Lent} {a g : ℕ} {i k m m' p r s w w' z : ℕ} {f q h : ℕ → ℕ} {low : Bool}

theorem lz_shlReg : Lz L a g (.op .shl) (node (reg p) (kn (num k))) (Ab.nat (p + k) 0)
    (fun D => 0 + (k.size + 1 + (p + k.size + (p + k)) / 2 ^ 64)) fun D => .two (D.cut (p + k + 1)) (.low (D.cut (p + k + 1) - k)) .none := ⟨fun t u => by
  have := (reg_facts u.2.1).2.2
  rw [lay_live u, show t.right = .known (num k) from u.2.2]
  have : (t.left.width + k.size + (t.left.width + k)) / 2 ^ 64 ≤ (p + k.size + (p + k)) / 2 ^ 64 := Nat.div_le_div_right (by omega)
  exact good_rule (C := fun _ => 0) (A₁ := fun n => .low (n - k)) (A₂ := fun _ => .none) (w := t.left.width + k)
    (m := k.size + (t.left.width + k.size + (t.left.width + k)) / 2 ^ 64) (f := fun n => (0, .low (n - k), .none)) (by omega) (by omega)
    fun n n' e => ⟨le_rfl, low_le (Nat.sub_le_sub_right e k), trivial⟩⟩
end Rime.Counted.Library.Tables.Ans
