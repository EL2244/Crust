import Sylvanite.Spec.Tokens.Record
/-! Parsers as functions, and the parsers of numbers, variable-size lengths and lists. -/
namespace Sylvanite.Tok

abbrev Parser (α : Type) := Bytes → Option (α × Bytes)

/-- The whole string is one value. -/
def whole {α} (p : Parser α) (b : Bytes) : Option α := (p b).bind fun x => if x.2 = [] then some x.1 else none

/-! ### Numbers -/

def beVal (b : Bytes) : ℕ := b.foldl (fun x c => x * 256 + c.toNat) 0

@[simp] theorem beVal_nil : beVal [] = 0 := rfl
@[simp] theorem be_zero (x : ℕ) : be 0 x = [] := rfl

def getN (n : ℕ) : Parser Bytes := fun b => if n ≤ b.length then some (b.take n, b.drop n) else none

def getBe (n : ℕ) : Parser ℕ := fun b => (getN n b).map fun x => (beVal x.1, x.2)

def getVec (n : ℕ) : Parser Bytes := fun b => (getBe n b).bind fun x => getN x.1 x.2

/-! ### Variable-size lengths -/

def varForm (n base least : ℕ) : Parser Bytes := fun b =>
  (getBe n b).bind fun x => if x.1 < base + least then none else getN (x.1 - base) x.2

def getVar : Parser Bytes := fun b =>
  match b with
  | [] => none
  | c :: _ => if c.toNat < 64 then varForm 1 0 0 b else if c.toNat < 128 then varForm 2 (2 ^ 14) (2 ^ 6) b else
    if c.toNat < 192 then varForm 4 (2 ^ 31) (2 ^ 14) b else varForm 8 (3 * 2 ^ 62) (2 ^ 30) b

/-! ### Lists -/

/-- `n` values in a row. -/
def getRow {α} (p : Parser α) : ℕ → Parser (List α)
  | 0, b => some ([], b)
  | n + 1, b => (p b).bind fun x => (getRow p n x.2).map fun y => (x.1 :: y.1, y.2)

def getCount (limit : ℕ) : Parser ℕ := fun b => (getBe 2 b).bind fun x => if x.1 ≤ limit then some x else none

/-- A count in two bytes, then so many values. -/
def getList {α} (limit : ℕ) (p : Parser α) : Parser (List α) := fun b =>
  (getCount limit b).bind fun x => getRow p x.1 x.2

end Sylvanite.Tok
