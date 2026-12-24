import Aggregate.Circuit.Statement.Slot
/-! # The signature circuit for unregistered keys

This module defines `sigCirc`, the signature circuit of section 4 of specs/unregistered-keys.md. It is
the slot circuit of section 2 of specs/aggregate-inner-proof.md with two changes. First, `pairCirc` takes mu in the
place of tr in block 63 of the plane block and has zero for the 27 message constants. Second, `sigStep` and `sigAt`
move steps and words so that five calls of the permutation stand in each run of 128 steps. The specification names
such a call a unit, and `pairCirc` lists the ten calls in order. -/

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot

/-- The term that reads word `f j` in the place of word `j`. The mask, the rotation and the bit position stay the same. -/
def renT (f : ℕ → ℕ) : Term → Term
  | .rot j m r => .rot (f j) m r
  | .spread j b m => .spread (f j) b m
/-- The expression `e` with each term renamed by `renT f`. The constant stays the same. -/
def renE (f : ℕ → ℕ) (e : WordExpr) : WordExpr := ⟨e.terms.map (renT f), e.konst⟩
/-- The call `u` of the permutation, moved to start at step `g u.t0`. Each input expression is renamed by `renE f`, and
the field `rc` stays the same. -/
def renU (g f : ℕ → ℕ) (u : Call) : Call := ⟨g u.t0, u.rc, fun l => renE f (u.input l)⟩
/-- The generic row `r` with each of its six expressions renamed by `renE f`. -/
def renG (f : ℕ → ℕ) (r : GenRow) : GenRow :=
  ⟨renE f r.a1, renE f r.b1, renE f r.c1, renE f r.a2, renE f r.b2, renE f r.c2⟩

/-- Call 0 of the permutation. The sponge absorbs 17 lanes: the eight words `trW i`, which hold mu in this circuit, and
nine zero constants. By section 4 of specs/unregistered-keys.md, this call reaches no accepted value. -/
def pair0 : List Call :=
  spongeUnits tl 0 ((List.range 8).map (fun i => wd (trW i)) ++ (List.range 9).map fun _ => kc 0)
/-- Calls 2 to 8 of the permutation, which compute the hash of mu and the encoding of w1. The sponge absorbs the eight
words `trW l`, which hold mu, and then the 96 lanes `Slot.w1x`. The function `padL` pads this input of 832 bytes. -/
def pair2 : List Call :=
  spongeUnits tl 2 (padL ((List.range 8).map (fun l => wd (trW l)) ++ (List.range 96).map w1x) 832)

/-- The slot circuit that takes mu as an input, with the word numbers of the base slot circuit. Its calls of the
permutation are `pair0`, `u1 []`, `pair2` and `u3`, in this order. Its generic rows are `pairUp (ands [])`, and both
`u1` and `ands` get the empty list for the message. -/
def pairCirc : CCirc := ⟨tl, pair0 ++ [u1 []] ++ pair2 ++ u3, pairUp (ands [])⟩

/-- The step of the signature circuit that holds step `t` of `pairCirc`, for t < 240. Steps below 120 stay, and later
steps move up by 8. So for u < 10 the start step 24 u becomes 128 floor(u/5) + 24 (u mod 5). -/
def sigStep (t : ℕ) : ℕ := if t < 120 then t else t + 8

/-- The word of the signature circuit that holds word `j` of `pairCirc`, where (lane, t) names word 256 lane + t. For lane
< 25 and t < 240 it is (lane, `sigStep t`), word (0, 240 + i) goes to (25, i), and words from 6,416 on stay. Words
(lane, 240 + i) with 0 < lane < 25, and (25, i) with i < 16, go to (lane - 1, 120 + i) if i < 8 and to (lane - 1, 240
+ i) otherwise. -/
def sigAt (j : ℕ) : ℕ :=
  let gap := fun l i => 256 * l + if i < 8 then 120 + i else 240 + i
  if j < 6400 then
    if j % 256 < 240 then j / 256 * 256 + sigStep (j % 256)
    else if j < 256 then 6400 + (j - 240) else gap (j / 256 - 1) (j % 256 - 240)
  else if j < 6416 then gap 24 (j - 6400) else j

/-- The signature circuit of section 4 of specs/unregistered-keys.md, with 2^8 steps in a lane. It takes the
calls of the permutation and the generic rows of `pairCirc`. It moves each start step by `sigStep` and each word that
an expression reads by `sigAt`. -/
def sigCirc : CCirc := ⟨8, pairCirc.units.map (renU sigStep sigAt), pairCirc.genRows.map (renG sigAt)⟩

end Aggregate.Circuit.Unregistered
