import Refine.GlazeProof.Statement.Base
/-! # What the argument reads: the public input of a proof, and the values fixed before the toss -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze_proof
open Common (Bytes)

/-- The public input of one proof (section 10 of specs/glaze.md). -/
structure Input where
  (party content : Bytes)
  attempt : ℕ
  challenge : List ℤ
  /-- The rounded rotation, row by row. -/
  rotation : List ℤ
  shifts : List ℕ
  /-- The ends of the 63 shells. -/
  (low high : List ℕ)
  lambda : List F
  sent : F
  links : List F
  b : ℕ
  halfB2 : F
  m0 : ℕ
  (context block : Bytes)
  opened : List F
def input (s : relation.Statement) : Input where
  party := bytes s.party.val
  content := bytes s.content.val
  attempt := s.attempt.val
  challenge := ints s.challenge.val
  rotation := ints s.rotation.val
  shifts := nats s.shifts.val
  low := nats s.low.val
  high := nats s.high.val
  lambda := s.link_challenge.val.map fp
  sent := fp s.sent
  links := s.links.val.map fp
  b := s.b_scaled.val
  halfB2 := fp s.half_b2
  m0 := s.multiplier.val
  context := bytes s.block_context.val
  block := bytes s.block.val
  opened := s.opened.val.map fp
/-- The words of the field are below P, and no string has 2^30 entries or more. -/
def InputOk (s : relation.Statement) : Prop :=
  (∀ w ∈ s.link_challenge.val ++ s.links.val ++ s.opened.val ++ [s.sent, s.half_b2], Canon w) ∧
  s.party.length < 2 ^ 30 ∧ s.content.length < 2 ^ 30 ∧ s.rotation.length < 2 ^ 30 ∧ s.block_context.length < 2 ^ 30 ∧
  s.opened.length < 2 ^ 30

/-- The witness fixed before the toss: the rounded direction, half of kappa, the two indices, and the shares of E and mu. -/
structure Before where
  (a kappa : List ℤ)
  (j j' : ℕ)
  e : F
  mu : List F
def before (p : relation.Pre) : Before :=
  ⟨ints p.a.val, ints p.kappa.val, p.index.val, p.index_top.val, fp p.e, p.mu.val.map fp⟩
def BeforeOk (p : relation.Pre) : Prop := Canon p.e ∧ ∀ w ∈ p.mu.val, Canon w

end Refine.Glaze
