import MoulinHelped.Witness.PackedOnBytes.PassHub
import MoulinHelped.Witness.PackedOnBytes.PassPlan
open MoulinMajority MoulinHelped.ByteMove.PkWit.R5
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' Plain)

def dithP (t : Task Tri) (j : Sit) : ℕ → Pair := fun c => if j ∈ t.rounders ∧ c < t.candidates then d₀ t.roundingRow else 0

structure PkScript where
  (g : Oracles) (key : KeyInfo) (T : Table Tri) (B : ℕ → Sit → Message Tri) (given : ℕ → Bool → Sit → Vals) (X : ℕ → Vals)
  (p : ℕ → Sit → PreCommit Tri (PrepResult Tri)) (κ : Sit → PrepResult Tri) (ν : Sit → Bytes) (f : Sit → ℕ) (rid : Dig)
namespace PkScript
variable (S : PkScript)
def got (n : ℕ) : Broadcast Tri :=
  heardP (tP S.key) (at' (tP S.key) n) (S.B n) S.ν (S.X n) (List.ofFn S.rid) (if n = 0 then some S.f else none)
def mine (n : ℕ) (j : Sit) : Private Tri := ⟨fun _ => none, gotAll (tP S.key) (at' (tP S.key) n) (S.given n) j, ∅⟩
def held (j : Sit) : ℕ → Bool → Sit → Vals
  | 0 => fun _ _ => 0
  | n + 1 => (tP S.key).receives n (held j n) (S.mine n j).received
def own (n : ℕ) (j : Sit) : PartyState Tri :=
  ⟨fun i => if 1 ≤ n ∧ i ≠ j then (S.T j i, S.T i j) else 0, S.held j n, if 2 ≤ n then dithP (tP S.key) j else 0⟩
structure Ok : Prop where
  plain : R5.Plain S.T
  first : ∀ j, S.p 0 j = (tP S.key).plan.party (tP S.key) j
  early : ∀ n < 17, ∀ j, ∃ m k, S.p n j = .send m k ∧ m.spread = false ∧ ¬ m.step matches .commit ∧ m.body (S.own n j) = S.B n j ∧
    (m.lists → (S.got n).list j = (S.B n j).entry j) ∧ k (S.got n) (S.got n).list = S.p (n + 1) j
  lock : ∀ j, ∃ m k, S.p 17 j = .send m k ∧ m.spread = false ∧ m.lists = false ∧ m.body (S.own 17 j) = S.B 17 j ∧
    (j ∈ (tP S.key).holders → k (S.got 17) (S.got 17).list = .done (S.κ j))
end PkScript

def PackValues : Prop := ∀ (g : Oracles) (key : KeyInfo) (rid : Dig), key.committee = 0 → ∃ T : Table Tri, R5.Plain T ∧ ∀ ν f,
  ∃ S : PkScript, S.g = g ∧ S.key = key ∧ S.T = T ∧ S.ν = ν ∧ S.f = f ∧ S.rid = rid ∧ S.Ok
end MoulinHelped.ByteMove.PkWit.Pass
