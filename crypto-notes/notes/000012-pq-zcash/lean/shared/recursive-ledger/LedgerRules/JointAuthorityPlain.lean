/-! The joint clause of authority on plain data. N: names of notes (seals); a note is (name, value).
    A design loses authority on a mined tx iff okJoint is false. -/
namespace JointAuthority
variable {N : Type} [BEq N]

/-- out: an output; fee: the fee note (fee + change); withdraw: the public amount -/
inductive Tgt (N : Type) | out (n : N) | fee | withdraw deriving BEq, Repr

/-- The mined tx as its witnesses give it. -/
structure Tx (N : Type) where
  ins : List (N × Nat × Option Nat)   -- some p: owned by honest party p
  outs : List (N × Nat)
  chg : List (N × Nat) := []          -- the change as mined
  fee : Nat := 0
  pub : Int := 0                      -- public amount: > 0 paid out, < 0 paid in
  coin : Option Nat := none           -- the party whose press the coin needs
  coinHonest : Bool := true           -- that party is honest
  deriving Repr

/-- One press. -/
structure Disp (N : Type) where
  party : Nat
  head : Bool := true                 -- txid, memo, ext, last epoch and change owner are those of the tx
  ins : List (N × Nat)
  outs : List (N × Nat) := []
  conds : List (N × Nat) := []
  rest : Nat := 0
  net : Int
  pub : Int := 0
  cap : Nat := 0
  chg : Option (N × Nat) := none      -- name at the mined fee, value at fee 0
  pays : List (Tgt N × Nat) := []     -- declared payments; [] = none declared
  deriving Repr

def take? [BEq α] (l xs : List α) : Option (List α) := xs.foldlM (fun l x => if l.contains x then some (l.erase x) else none) l
def subs : List α → List (List α) | [] => [[]] | a :: r => subs r ++ (subs r).map (a :: ·)
def tot (l : List (α × Nat)) : Nat := (l.map (·.2)).sum
def pos (l : List (α × Nat)) := l.filter (·.2 > 0)
def amt [BEq α] (l : List (α × Nat)) (t : α) : Nat := tot (l.filter (·.1 == t))
def Tx.notes (x : Tx N) : List (N × Nat) := x.ins.map fun i => (i.1, i.2.1)
def outT (l : List (N × Nat)) : List (Tgt N × Nat) := l.map fun o => (.out o.1, o.2)
/-- what can be paid, each once -/
def Tx.room (x : Tx N) : List (Tgt N × Nat) := (.fee, x.fee + tot x.chg) :: (.withdraw, x.pub.toNat) :: outT x.outs

/-- the agreement test -/
def agrees (x : Tx N) (D : Disp N) : Bool :=
  D.head && D.pub == x.pub && (tot D.ins : Int) == tot D.outs + tot D.chg.toList + D.net &&
  (match D.chg with
    | some k => x.fee ≤ D.cap && x.fee ≤ k.2 && pos x.chg == pos [(k.1, k.2 - x.fee)]
    | none => D.rest > 0) &&
  (take? x.notes D.ins).any fun i => (take? x.outs (D.outs ++ D.conds)).any fun k => i.length + (pos k).length ≤ D.rest

def Disp.mine (D : Disp N) : List (Tgt N × Nat) := outT D.outs ++ D.chg.toList.map fun k => (.fee, k.2)
def Disp.side (D : Disp N) : List (Tgt N × Nat) := (.withdraw, D.pub.toNat) :: outT D.conds
/-- it names a target, so it must account for all its inputs -/
def Disp.declared (D : Disp N) : Bool := !D.pays.isEmpty
/-- paid towards the cap without the change note on the screen -/
def Disp.blind (D : Disp N) : Nat := if D.chg.isNone then amt D.pays .fee else 0
/-- what a press claims to pay; with nothing declared: its outputs, its fee note, and its net towards the public amount (all it shows, if it shows all) -/
def Disp.claims (D : Disp N) : List (Tgt N × Nat) :=
  if D.declared then D.pays else D.mine ++ if D.rest == 0 then D.side else [(.withdraw, min D.net.toNat D.pub.toNat)]
def Disp.draw (D : Disp N) : Nat := tot D.claims - tot D.ins

def covers (x : Tx N) (Ds : List (Disp N)) : Bool :=
  (take? (Ds.flatMap fun D => D.ins.map fun m => (D.party, m)) (x.ins.filterMap fun i => i.2.2.map fun p => (p, i.1, i.2.1))).isSome &&
  x.coin.all fun p => Ds.any (·.party == p)
/-- Declarations are true: targets on the screen, all inputs accounted, only a public amount paid in beyond them, each target and the cap paid once. -/
def truthful (x : Tx N) (Ds : List (Disp N)) : Bool :=
  let ds := Ds.filter (·.declared)
  (ds.all fun D => tot D.ins ≤ tot D.pays && D.pays.all fun y => (y.1 == .fee && D.chg.isNone) || amt D.pays y.1 ≤ amt (D.mine ++ D.side) y.1) &&
  (ds.map (·.draw)).sum ≤ (-x.pub).toNat &&
  (ds.all fun D => D.blind == 0 || x.fee ≤ D.cap && (ds.map (·.blind)).sum ≤ D.cap) &&
  let all := ds.flatMap (·.pays)
  all.all fun y => amt all y.1 ≤ amt x.room y.1
def entry (x : Tx N) : Nat := if x.coin.isSome && x.coinHonest then (-x.pub).toNat else 0
def drawn (x : Tx N) (Ds : List (Disp N)) : Nat := ((Ds.filter fun D => x.coin == some D.party).map (·.draw)).sum

/-- okJoint's test for one set of presses. -/
def setJoint (x : Tx N) (Ds : List (Disp N)) : Bool :=
  let all := Ds.flatMap (·.claims)
  covers x Ds && truthful x Ds && (take? x.notes (Ds.flatMap (·.ins))).isSome &&
  (Ds.all fun D => tot D.ins ≤ tot D.claims) && (all.all fun y => amt all y.1 ≤ amt x.room y.1) &&
  entry x ≤ drawn x Ds && (Ds.map (·.blind)).sum ≤ x.fee

def okJoint (x : Tx N) (presses : List (Disp N)) : Bool := (subs (presses.filter (agrees x))).any (setJoint x)
end JointAuthority
