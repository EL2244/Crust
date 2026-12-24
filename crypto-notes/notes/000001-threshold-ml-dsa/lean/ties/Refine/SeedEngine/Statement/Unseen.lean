import Refine.SeedEngine.Statement.Plan
/-! # Parts of replies: sizes

Section 1 of specs/moulin-on-coverings.md. A place with a nonempty set unseen lies in a part of its round, whose replies these
targets do not see. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- Target v does not see the reply of the place. -/
def Hides (s : Step) (v : ℕ) : Prop := (s.kind = .Kept ∨ s.kind = .Open ∨ s.kind = .Sum) ∧ s.unseen.val.testBit v
/-- The bytes of a place in the reply to v. -/
def seenBytes (s : Step) (v : ℕ) : ℕ := if Hides s v then 0 else replied s v
/-- A place enters the set of its part in the list of sets, which grows by empty sets. -/
def enterPart (l : List ℕ) (s : Step) : List ℕ :=
  if s.unseen.val = 0 then l else (l ++ List.replicate (s.part.val + 1 - l.length) 0).set s.part.val s.unseen.val
/-- The sets Z_i of the parts of round r. -/
def unseenSets (P : Plan) (r : ℕ) : List ℕ := ((places P r).map (step P)).foldl enterPart []
/-- The bytes of the places in the reply to v, with 64 for each part that it does not see. -/
def seenBy (P : Plan) (r v : ℕ) : ℕ :=
  ((places P r).map fun p => seenBytes (step P p) v).sum + 64 * (unseenSets P r).countP (·.testBit v)
/-- Parts hold kept places on bits, are numbered under 32, and the places of one part of a round have one set. -/
def PartsOk (P : Plan) : Prop := ∀ p < P.steps.val.length, let s := step P p
  s.unseen.val ≠ 0 → s.kind = .Kept ∧ s.ring = .Bit ∧ s.part.val < 32 ∧
    ∀ p' < P.steps.val.length, let s' := step P p'
      s'.unseen.val ≠ 0 → s'.round = s.round → s'.part = s.part → s'.unseen = s.unseen

end Refine.SeedEngine.Batch
