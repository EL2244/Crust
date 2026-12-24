import Refine.GlazeLasting.Statement.Relation
/-! # An honest proof on a merged block is accepted, and its laws are those of glaze-joined -/
noncomputable section
namespace Refine.GlazeLasting.Relation
open Argue Merged

/-- **A plain proof on the cap of its block is accepted**, and it opens to the digest of the block and to the digest of its leaf. -/
def Completes : Prop := ∀ H b s d cap first (x : List Leaf) l k r fresh π, commitBlock H b = some (d, cap) → leaves H plain b first x = some l →
  ∀ hk : k < x.length, x[k].a.length = 257 → s.attempt = first + k → prove H b s cap x[k] r fresh = some (.ok π) → verify H s π = some (some (d, l[k]!))
/-- **Both parts of a tossed proof are accepted** at each choice of rising positions, on the root of the block and the coefficients of its digest. They
open to the two digests and to the string of the first part. -/
def TossedCompletes : Prop := ∀ H b s root cap γ d first (x : List Leaf) l k r fresh y P, rootBlock H b = some (root, cap) →
  digestUnder H b root γ = some d → leaves H tossed b first x = some l → ∀ hk : k < x.length, x[k].a.length = 257 → s.attempt = first + k →
  fix H b s cap γ x[k] r fresh = some (.ok y) → Rising P → verifyTossed H s root γ P (y.opened H P) = some (some ((d, l[k]!), y.string))
def Complete : Prop := Completes ∧ TossedCompletes
/-- Under some family of streams, each verifier accepts some string and refuses it with one more byte. A string that sends zero for each value
meets this under a constant tree hash. -/
def Accepts : Prop := ∃ H, (∃ s π y, verify H s π = some (some y) ∧ verify H s (π ++ [0]) = some none) ∧
  ∃ s root γ P π y, Shaped γ 12 93 ∧ Rising P ∧ verifyTossed H s root γ P π = some (some y) ∧ verifyTossed H s root γ P (π ++ [0]) = some none
/-- Under some family of streams, at m0, m1, b, slack and N1 of row 211, both provers give proofs on the caps of their blocks, and the verifiers accept them. -/
def Proved : Prop := ∃ H b s x r, s.row = ⟨38, 320, 44069, 0, 1577000000, 1092631⟩ ∧ ∀ fresh,
  (∃ d cap π y, commitBlock H b = some (d, cap) ∧ prove H b s cap x r fresh = some (.ok π) ∧ verify H s π = some (some y)) ∧
  ∀ γ P, Rising P → ∃ root cap y o, rootBlock H b = some (root, cap) ∧ fix H b s cap γ x r fresh = some (.ok y) ∧
    verifyTossed H s root γ P (y.opened H P) = some (some o)

/-- The place in a narrow block of glaze-joined that holds what entry e holds, at attempt a, and a law of such a block on entries. -/
def joinedPlace (a e : ℕ) : ℕ := if e < 128 then e else if e < 131 then e + 4 else if e < 259 then e + 5 else if e < 263 then e + 9 else
  if e = 263 then 264 + a % 4 else if e < 338 then e + 265 else if e < 595 then e - 66 else e + 8
def renamed (a : ℕ) (g : GlazeJoined.Law) : GlazeJoined.Law := (g.1 ∘ joinedPlace a, fun x => g.2.1 (joinedPlace a x.1, joinedPlace a x.2), g.2.2)
/-- **Laws 0 to 355 and the laws of the test are those of glaze-joined**, on renamed places, for statements with the same numbers, challenge, rotation,
shifts and score. No two entries share a place. -/
def Joins : Prop := ∀ (s : Input) (t : GlazeJoined.Input) G m, t.row = s.row → t.c = s.c → t.rotation = s.rotation → t.shifts = s.shifts → t.score = s.score →
  let old := (GlazeJoined.laws GlazeJoined.narrow t G m).map (renamed t.attempt)
  (joinedPlace t.attempt).Injective ∧ (laws s G m).take 356 = old.take 356 ∧ ((laws s G m).drop 360).take 70 = old.drop 364

end Refine.GlazeLasting.Relation
