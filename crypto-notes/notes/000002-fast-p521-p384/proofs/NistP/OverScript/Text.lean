import NistP.OverScript.Check
/-!
# Scripts as text

A script is a sequence of integers (written by `overscript.py`).  The reader is not trusted: whatever it returns is checked.
-/
namespace NistP.OverScript

abbrev Rd := StateM (List Int)

def int : Rd Int := modifyGet fun l => (l.headD 0, l.tail)
def nat : Rd Nat := (·.toNat) <$> int

def many {α : Type} (r : Rd α) : Rd (List α) := do
  let n ← nat
  let mut a := #[]
  for _ in [0:n] do a := a.push (← r)
  pure a.toList

partial def expr : Rd Expr := do
  match ← nat with
  | 0 => .var <$> nat
  | 1 => .const <$> int
  | 2 => .add <$> expr <*> expr
  | 3 => .sub <$> expr <*> expr
  | 4 => .neg <$> expr
  | 5 => .smul <$> int <*> expr
  | 6 => .mul <$> expr <*> expr
  | _ => .sq <$> expr

def lin : Rd Sched.Lin := many (Prod.mk <$> int <*> nat)
def hint : Rd Hint := Hint.mk <$> many (Prod.mk <$> expr <*> nat) <*> many ((fun v => (v, v + 1)) <$> nat)
def phint : Rd PHint := PHint.mk <$> nat <*> int <*> int

def cmd : Rd Cmd := do
  match ← nat with
  | 0 => .chord <$> nat <*> nat <*> nat <*> nat <*> expr <*> expr <*> expr <*> expr <*> many hint
  | 1 => .tangent <$> nat <*> nat <*> nat <*> expr <*> expr <*> expr <*> expr <*> many hint
  | 2 => .lower <$> nat <*> nat <*> expr <*> expr <*> expr <*> many hint
  | 3 => .lift <$> nat <*> ((· != 0) <$> nat) <*> lin <*> expr <*> expr <*> expr <*> expr <*> many hint
  | 4 => .nzDiff <$> nat <*> nat <*> nat <*> phint <*> phint <*> many hint
  | 5 => .nzOrd <$> nat <*> nat <*> phint <*> hint
  | 6 => .nz <$> expr <*> expr <*> int <*> many nat <*> hint
  | 7 => .zero <$> expr <*> int <*> many nat <*> hint
  | 8 => .eqn <$> nat
  | _ => .pnz <$> lin <*> phint

/-- Ghost lines, further results, commands. -/
structure Script where
  ghost : List Expr
  more : List Nat
  cmds : List Cmd

def Script.read (s : String) : Script :=
  (Script.mk <$> many expr <*> many nat <*> many cmd : Rd Script).run' ((s.split Char.isWhitespace).toList.filterMap (·.toString.toInt?))

def Script.proves (s : Script) (m n : Nat) (a b : Int) (t : Chain) (given claims : List Fact) : Bool :=
  checkChain m n a b t s.ghost s.more given claims s.cmds

end NistP.OverScript
