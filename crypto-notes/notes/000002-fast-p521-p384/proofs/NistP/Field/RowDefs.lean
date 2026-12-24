import NistP.Field.ReduceDefs

/-!
# Rows and squares on full words: executable definitions (Lean core only)
-/
namespace NistP.Limbs

/-- The double-word products of `y` with words 0, 2, 4, .. of a list; they don't overlap. -/
def spread (y : Word) : List Word → List Word
  | [] => []
  | [x] => [(mac 0 x y 0).1, (mac 0 x y 0).2]
  | x :: _ :: l => (mac 0 x y 0).1 :: (mac 0 x y 0).2 :: spread y l

/-- `t + a y` by two carry chains that need one flag: first the products of the odd words of `a`, then
those of the even ones. Returns the words and both carries out. -/
def oddEvenRow (y : Word) (t a : List Word) : List Word × Bool × Bool :=
  let s := addW (t.tail ++ [0]) (spread y a.tail) false
  let r := addW (t.headD 0 :: s.1) (spread y a ++ [0]) false
  (r.1, s.2, r.2)

/-- The cross products `a i a j 2^(64 (i + j))`, `i < j`. -/
def crossW : List Word → Nat
  | [] => 0
  | x :: l => 2 ^ 64 * (x.toNat * wval l) + 2 ^ 128 * crossW l

/-- The squares `a i^2 2^(128 i)`. -/
def diagW : List Word → Nat
  | [] => 0
  | x :: l => x.toNat * x.toNat + 2 ^ 128 * diagW l

end NistP.Limbs
