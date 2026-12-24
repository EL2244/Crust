import Refine.RimeWider.Statement.Session
/-! # The coordinator of a session (section 7) -/
noncomputable section
namespace Refine.RimeWider
open Classical Finset Common
open Rust (le)
open Fips204 (part)
open AllLive.Tie (unpackAt Picked hat polys bitsOf)
variable (φ : Fns)

/-- The name and the row of the group, the last step (1 committed, 2 reveal, 3 revealed, 4 flagged, 5 responded), what the steps
keep, and the counts of attempts that all signers accepted and that were tried. -/
structure Desk where
  (gid : Bytes) (ρ : Row) (stage : ℕ) (S : Parties) (digests sum mu seeds : Bytes) (picks : List Picked) (passed tried : ℕ)
/-- The value of signer j among the values v of S. -/
def valueOf (S : Parties) (v : List Bytes) (j : ℕ) : Bytes := v[(members S).idxOf j]!
/-- An empty value names nobody, and a value that fails the test names its sender. -/
def heard (S : Parties) (v : List Bytes) (fits : Bytes → Prop) : Except Why Unit := do
  need ([] ∉ v) .nobody; blame (members S) fun j => fits (valueOf S v j)
/-- Combine on the pick p and the response z. A challenge that lacks a term gives no signature. -/
def Group.combine (g : Group) (p : Picked) (z : Vec 5 Fq) : Option Bytes :=
  if #{k | p.c k ≠ 0} = 49 then
    Refine.Mldsa.assembleOn Fips204.ml65 (hat (g.A φ)) (.ofFn p.c) g.pk p.ct (polys z) (polys fun i => ((p.C.w1 p.j i).val : ℤ))
  else none

namespace Desk
def committed (g : Group) (S : Parties) (v : List Bytes) : Except Why Desk := do
  need (g.ρ.Quorum S ∧ v.length = g.ρ.T) .refused
  heard S v (·.length = 64 + g.sumLen)
  let sum := packed g.ρ.bits (6 * g.ρ.K) fun p => (v.map (unpackAt · 64 g.ρ.bits p)).sum % 2 ^ g.ρ.bits
  pure ⟨g.gid φ, g.ρ, 1, S, v.flatMap (·.take 64), sum, List.replicate 64 0, [], [], 0, 0⟩
variable (d : Desk) (g : Group)
/-- The group is that of the session, the step is due, and each signer has a value. -/
def ready (stage count : ℕ) : Except Why Unit := need (g.gid φ = d.gid ∧ d.stage = stage ∧ count = #d.S) .refused
def reveal (ctx msg : Bytes) : Except Why (Bytes × Desk) := do
  d.ready φ g 1 #d.S
  pure (le 8 (bitset d.S) ++ d.digests ++ d.sum, { d with stage := 2, mu := ← g.mu φ ctx msg })
def revealed (v : List Bytes) : Except Why (Bytes × Desk) := do
  d.ready φ g 2 v.length; heard d.S v (·.length = 48)
  blame (members d.S) (g.Opens φ d.S d.digests v.flatten)
  pure (v.flatten, { d with stage := 3, seeds := v.flatten })
/-- The Respond request for the first two attempts that all signers accept and that have a pick, if there is one. -/
def flagged (v : List Bytes) : Except Why (Option Bytes × Desk) := do
  let K := g.ρ.K; d.ready φ g 3 v.length; heard d.S v fun b => ∃ f, b = bitBytes K f
  let all := (List.range K).filter fun k => ∀ b ∈ v, (b.getD (k / 8) 0).val.testBit (k % 8)
  let asked := (all.filterMap fun k => (g.steer φ d.mu (g.opened φ d.S d.sum d.seeds k)).map (k, ·)).take 2
  pure (if asked = [] then none else some (asked.flatMap (le 2 ·.1)),
    { d with stage := 4, picks := asked.map (·.2), passed := all.length })
/-- The offset plus the responses to the m-th attempt asked for, less c times the fraction. -/
def summed (v : List Bytes) (m : ℕ) (p : Picked) : Vec 5 Fq :=
  Rime.shiftOf p.C.shift + (v.map (unpackQ 5 · (3680 * m) 23)).sum - scale p.c g.fraction
/-- The signature of the first attempt whose sum fits the format, if one does. A value from q on names its sender, in the order
of the attempts and then of the signers. -/
def responded (v : List Bytes) : Except Why (Option Bytes × Desk) := do
  let n := d.picks.length; d.ready φ g 4 v.length; heard d.S v (·.length = 3680 * n)
  (List.range n).forM fun m => blame (members d.S) fun j => ∀ p < 1280, unpackAt (valueOf d.S v j) (3680 * m) 23 p < q
  let made := d.picks.mapIdx fun m p => g.combine φ p (summed g v m p)
  pure (made.findSome? id, { d with stage := 5, tried := min n (made.findIdx (·.isSome) + 1) })
end Desk
end Refine.RimeWider
