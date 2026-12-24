import Refine.MoulinMajorityFull.Proof.LevelStop
import MoulinMajority.Model.Bytes.MixedQueries
/-! # Witnesses and values for levels 1 and 2

PremisesMet gives no quantum attacker and runs no play of the coordinator. Proof.CoordinatorWitnessSpec has such
plays. No theorem bounds Y or Z. The values of BoundValues take Y = Z = 0, so they are no level of security, and a true
Y or Z can only raise them. Stock.Sizes gives the game's bound at stated Y and Z. At level 1 with
2^180 calls and Y = Z = 0 the stop leads the sum. ConcreteOnCoordinator puts no cap on the number n of batches. At
level 2 the bound passes 1 from n = 2^22.88 on, and within the other caps stopBound passes 1 from n near 2^67, which
is computed and not proved. -/
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common

/-- The premises of ConcreteOnCoordinator but the word size hold together, on three parties with one corrupt party on
committee 0, with the caps up to M = 2^72. The proof takes a stand-in for ML-KEM-1024 that has its lengths and sends
its secret in the clear. A program with no oracle call and no message meets the caps on attackers. -/
def PremisesMet : Prop := ∃ (G : Setup) (k : Kit G) (E : Tables → MoulinMajority.Rust.Ext) (_ : Party G) (_ : Rest),
  k.Ok ∧ (∀ M ≤ 2 ^ 72, Caps k M) ∧ (∀ g, (E g).toTables = g) ∧ (∀ g, moulin_majority_full.ring.HeldLaws (E g)) ∧
    G.n = 3 ∧ #(G.members 0 ∩ G.corrupt) = 1 ∧ ∃ A : CombinedAdversary G, (∀ i, Law.Calls Play.isOra (A i) 0) ∧ Common.Sends Play.isOra A 0
/-- stopBound at the pace that ConcreteOnCoordinator takes. -/
abbrev stopAt (v : Gains) (M n : ℕ) : ℝ := stopBound v (2 ^ 35) (33 * 2 ^ 35) M n
/-- Upper values of the bound plus stopBound at Y = Z = 0, 2^23 keys and each M up to 2^73. At level 1 with n below 2^20
they are 2^-37 and 1.01 · 2^-81 for quantum attackers with 2^180 and 2^128 calls of each kind in depth 2^32, and 2^-71
and 1.01 · 2^-81 for classical programs with 2^180 and 2^128 calls. At level 2 with n = 33, which leaves the first
batch 32 signing sessions, and 2^180 calls of each kind, the value is 1.01 · 2^-17. -/
def BoundValues : Prop := ∀ M ≤ 2 ^ 73, (∀ n < 2 ^ 20,
    let big := stopAt (Mix.mixed (2 ^ 180) (2 ^ 32) (2 ^ 180)) M n; let small := stopAt (Mix.mixed (2 ^ 128) (2 ^ 32) (2 ^ 128)) M n
    bound (2 ^ 180) (2 ^ 32) (2 ^ 180) (2 ^ 23) 0 0 0 + big ≤ 1 / 2 ^ 37 ∧
    bound (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 23) 0 0 0 + small ≤ 1.01 / 2 ^ 81 ∧
    bound 0 0 (2 ^ 180) (2 ^ 23) 0 0 0 + stopAt (Gains.counted (2 ^ 180)) M n ≤ 1 / 2 ^ 71 ∧
    bound 0 0 (2 ^ 128) (2 ^ 23) 0 0 0 + stopAt (Gains.counted (2 ^ 128)) M n ≤ 1.01 / 2 ^ 81) ∧
  bound (2 ^ 180) (2 ^ 32) (2 ^ 180) (2 ^ 23) (33 / 2 ^ (22.88 : ℝ)) 0 0 +
    stopAt (Mix.mixed (2 ^ 180) (2 ^ 32) (2 ^ 180)) M 33 ≤ 1.01 / 2 ^ 17
/-- Bounds on stopBound at all counts of calls and messages that ConcreteOnCoordinator allows. For n below 2^20 it is at
most 2^-38 for quantum attackers and 2^-72 for classical programs, and the quantum sum at level 1 with Y = Z = 0 and
up to 2^23 keys is at most 2^-37. For n below 2^60 it is at most 2^-12 for both. -/
def StopCapped : Prop := ∀ (q d h M n : ℕ), q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → M ≤ 2 ^ 73 →
  (n < 2 ^ 20 → stopAt (Mix.mixed q d h) M n ≤ 1 / 2 ^ 38 ∧ stopAt (Gains.counted h) M n ≤ 1 / 2 ^ 72 ∧
    ∀ R : ℕ, R ≤ 2 ^ 23 → bound q d h R 0 0 0 + stopAt (Mix.mixed q d h) M n ≤ 1 / 2 ^ 37) ∧
  (n < 2 ^ 60 → stopAt (Mix.mixed q d h) M n ≤ 1 / 2 ^ 12 ∧ stopAt (Gains.counted h) M n ≤ 1 / 2 ^ 12)
/-- stopBound is 1 or more once d q reaches 2^251 or h reaches 2^253, so in depth 2^32 from q = 2^219 on. Both lie past
the caps. -/
def StopPasses : Prop := ∀ (q d h M n : ℕ), (2 ^ 251 ≤ d * q ∨ 2 ^ 253 ≤ h → 1 ≤ stopAt (Mix.mixed q d h) M n) ∧
  (2 ^ 253 ≤ h → 1 ≤ stopAt (Gains.counted h) M n)
end Refine.MoulinMajorityFull.Level
