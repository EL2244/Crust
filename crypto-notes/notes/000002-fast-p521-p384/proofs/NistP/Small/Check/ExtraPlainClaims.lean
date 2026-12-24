import NistP.Small.Check.ExtraClaims
import NistP.Small.Check.ExtraMultiples
import NistP.Small.Check.ExtraApi
/-! # The inputs of the calls that verify, over the portable machine (part of the statements) -/
namespace NistP.Small.Extra

/-- The strings of l, and G's public tables from word 72 on as Text.given has them -/
def plainGiven (D : Dump) (l : List Given) : List Given := l.filter (fun | .bytes .. => true | _ => false) ++ (List.range (2 * (D.comb 0).shape.count + 2)).map fun j =>
  .data (D.entries 0 (j / 2)) (Text.spread D.form.limbs (72 + (D.comb 0).at'.getD (j / 2) 0) (D.entries 0 (j / 2)) (j % 2)) (300 + j)

open SmallBase.Trace Expect in
/-- As Extra.multiples, with the powers as numbers (not trusted) -/
def spelling {α δ : Type} (S : Sig α δ) (K : Consts) (n : Nat) : List Nat → List δ → RTree δ
  | [], out => .ret [] (S.num 0 :: out)
  | j :: l, out => point S K false (zeros S (2 * K.size * n)) fun tables =>
    let t := times { with' S ((0, power S K (place K.bits n j)) :: tables) with call := fun g i a => if g = "load" then S.num (2 ^ place K.bits n j) else S.call g i a } K 2 true
    .fork (needs t) (nth S (vals t) 0) (zeros S (2 * K.size * n)) (spelling S K n l (out ++ (vals t).tail))

end NistP.Small.Extra
