import Sponge.FullSpend
import MoulinProg.SEntry
/-! The static count of calls of the permutation, with those of ML-KEM. -/
namespace Threshold.Moulin.Perm
open Lang Sponge.Full

/-- msg and priv have at most 2^32 bytes. -/
def sizes : Sizes := [none, none, none, some (2 ^ 32), some (2 ^ 32), none]
def light (p : Lang.Proc) : Bool := p.head.name != "kem_sha" && p.head.params.length == 6 &&
  (spent5 (p.head.sizes sizes) p.body).any fun y => y.1 + y.2 * (2 ^ 31 / 136) ≤ 2 ^ 33
theorem entry_light (e : Entry) : light (JCode.entry e) = true := by cases e <;> decide +kernel
end Threshold.Moulin.Perm
