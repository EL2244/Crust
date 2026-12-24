import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Rust.MoulinMajorityFull.Types.Batch
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog

def Unmasks (m : Prog) (kv : ℕ → Fp) (nk : ℕ) (g : program.Masked) (n : ℕ) (v : ℕ → Fp) : Prop := ∃ a b,
  g.masks.start.val = a ∧ g.masks.end.val = a + n ∧ g.revealed.start.val = b ∧ g.revealed.end.val = b + n ∧ a + n ≤ nk ∧
    b + n ≤ m.values.length ∧ ∀ k < n, v k = kv (a + k) + m.path 0 (b + k)
structure AttemptAt (m : Prog) (kv : ℕ → Fp) (nk K : ℕ) (live : ℕ → ℕ) (s : batch.Revealed) (o : Outputs Fp) : Prop where
  number : s.number.val < K
  nx : s.nx.val + 2816 ≤ m.values.length ∧ ∃ x, o.revealed s.number.val = some x ∧ ∀ g < 2816, x g = m.path 0 (s.nx.val + g) ∧
    o.shared (.nonce s.number.val) g = kv (2816 * live s.number.val + g) + x g
  u : Unmasks m kv nk s.u 256 (o.shared (.cross s.number.val))
  coin : Unmasks m kv nk s.coin 121 (o.shared (.noise s.number.val))
end Refine.MoulinMajorityFull.Batch
