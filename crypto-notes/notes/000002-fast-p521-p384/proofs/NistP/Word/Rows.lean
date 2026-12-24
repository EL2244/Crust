import NistP.Word.Norm
/-!
# Rows of look-ups, case by case

A function looks up many rows in a few tables.  The part of it that gives one row has a *head*, which computes indices
and masks from some input bits, and a *tail*, which is the same for all rows of one table.  Heads are run for every value
of their bits; a tail is run once for each result of the heads.  The proofs are in `RowsSound.lean`.
-/
namespace NistP.Word.Rows
open Isa Isa.Sym

/-- The statements by the number of their first node. -/
def stmtTrie : List Stmt → Nat → Trie Stmt → Trie Stmt
  | [], _, t => t
  | s :: r, i, t => stmtTrie r (i + s.width) (t.set i s)

def symOrder (T : Trie Stmt) : List Nat → SEnv → Bld → SEnv × Bld
  | [], e, b => (e, b)
  | j :: r, e, b =>
    match T.get j with
    | some s => let t := symStmt false keepCall s j e b; symOrder T r t.1 t.2
    | none => symOrder T r e b

def seedEnv : List (Nat × Nat) → SEnv → SEnv
  | [], e => e
  | p :: r, e => seedEnv r (e.set p.1 (.n p.2))

/-- The atoms `outs` as a function of `k` inputs: node `p.1` is input `p.2` for the pairs of `seeds`, and the
statements numbered in `order` are run. -/
def part (T : Trie Stmt) (order : List Nat) (seeds : List (Nat × Nat)) (k : Nat) (outs : List Atom) : Option Fn :=
  let r := symOrder T order (seedEnv seeds .nil) (Bld.init k)
  match toAtoms (outs.map r.1.atom) r.2 with
  | none => none
  | some (o, b) => bif finish b && seeds.all (fun p => Nat.blt p.2 k) then some ⟨k, b.body, o⟩ else none

def constOuts : List Atom → Option (List W)
  | [] => some []
  | .c v :: r => (constOuts r).map (v :: ·)
  | .n _ :: _ => none

/-- The results of `g` at the arguments, if they are constants. -/
def constsAt (g : Fn) (args : List Arg) : Option (List W) :=
  let r := symFn true keepCall g [] (args.map ofSlices) (Bld.init g.nIn)
  match toAtoms r.1 r.2 with
  | none => none
  | some (outs, b) =>
    bif finish b && args.all (·.lt g.nIn) && Nat.beq outs.length g.outs.length then constOuts outs else none

/-! ## Where to cut (a choice only; nothing needs to be proved of it) -/

def isHead (lo : Nat) (h : Trie Unit) : List Atom → Bool
  | [] => true
  | .c _ :: r => isHead lo h r
  | .n j :: r => (Nat.blt j lo || (h.get j).isSome) && isHead lo h r

/-- The nodes that depend on the inputs below `lo` alone, and on no selection. -/
def headsOf (lo : Nat) : List Stmt → Nat → Trie Unit → Trie Unit
  | [], _, h => h
  | s :: r, i, h =>
    match s with
    | .op .. | .cat _ => headsOf lo r (i + 1) (bif isHead lo h s.atoms then h.set i () else h)
    | _ => headsOf lo r (i + s.width) h

def pushAtoms : List Atom → List Nat → List Nat
  | [], st => st
  | .c _ :: r, st => pushAtoms r st
  | .n j :: r, st => 2 * j :: pushAtoms r st

/-- What the nodes on the stack need, operands first, down to the nodes of `stop`; both lists come reversed. -/
def walk (T : Trie Stmt) (stop : Trie Unit) : Nat → List Nat → Trie Unit → List Nat → List Nat → List Nat × List Nat
  | 0, _, _, order, cuts => (order, cuts)
  | _, [], _, order, cuts => (order, cuts)
  | n + 1, x :: st, seen, order, cuts =>
    let j := x / 2
    bif Nat.beq (x % 2) 1 then walk T stop n st seen (j :: order) cuts else
    bif (seen.get j).isSome then walk T stop n st seen order cuts else
    bif (stop.get j).isSome then walk T stop n st (seen.set j ()) order (j :: cuts) else
    match T.get j with
    | some s => walk T stop n (pushAtoms s.atoms ((x + 1) :: st)) (seen.set j ()) order cuts
    | none => walk T stop n st seen order cuts

/-- The inputs from `n` on that choose between two values, as bits of a number. -/
def conds (n k : Nat) : List Stmt → Nat → Nat
  | [], m => m
  | .op .mux (.n j) _ _ :: r, m => conds n k r (bif Nat.ble n j && Nat.blt j k then m ||| 1 <<< (j - n) else m)
  | _ :: r, m => conds n k r m

def hashW : List W → Nat → Nat
  | [], h => h
  | v :: r, h => hashW r ((h * 31 + v.toNat) % 4093)

/-! ## Tails -/

/-- A tail, its forms with some results of the head fixed, and the functions that it is for whole results. -/
structure Tail where
  fn : Fn
  first : Nat
  forms : List (List (Option W) × Fn)
  done : Trie (List (List W × Fn))

def someOf (first : Nat) : List W → Nat → List (Option W)
  | [], _ => []
  | v :: r, m => (bif first.testBit m then some v else none) :: someOf first r (m + 1)

def formArgs : List (Option W) → Nat → List Arg
  | [], _ => []
  | some v :: r, j => whole (.c v) :: formArgs r (j + 1)
  | none :: r, j => whole (.n j) :: formArgs r (j + 1)

def Tail.form (n : Nat) (C : Tail) (key : List (Option W)) : Option (Tail × Fn) :=
  match C.forms.lookup key with
  | some h => some (C, h)
  | none =>
    match normAt true .nil 0 C.fn C.fn.nIn (idArgs n ++ formArgs key n) with
    | none => none
    | some h =>
      match flatten .nil 0 h with
      | none => none
      | some h => some ({ C with forms := (key, h) :: C.forms }, h)

/-- With the results `cv` of the head the tail is `g`. -/
def Tail.case (n : Nat) (C : Tail) (cv : List W) (g : Fn) : Option Tail :=
  let k := hashW cv 0
  let l := (C.done.get k).getD []
  match l.lookup cv with
  | some g' => bif g' == g then some C else none
  | none =>
    match C.form n (someOf C.first cv 0) with
    | none => none
    | some (C', h) =>
      bif Nat.ble g.nIn n && sameAt true .nil 0 h g [] [] n (idArgs n ++ cv.map fun v => whole (.c v)) then
        some { C' with done := C'.done.set k ((cv, g) :: l) } else none

/-- The known tail that is `f`, or a new one, and the others. -/
def takeTail (n : Nat) (f : Fn) : List Tail → Tail × List Tail
  | [] => (⟨f, conds n f.nIn f.body 0, [], .nil⟩, [])
  | C :: r => bif C.fn == f then (C, r) else ((takeTail n f r).1, C :: (takeTail n f r).2)

def diag (k : Nat) : List (Nat × Nat) := (List.range k).map fun j => (j, j)

/-! ## Heads

A head is cut once more: below are its *leaves*, which depend on one group of bits each and are run for the values of that
group; the *middle* is the same for many rows and is run once for each list of values of the leaves. -/

structure Middle where
  fn : Fn
  done : Trie (List (List W × List W))

def Middle.at (M : Middle) (lv : List W) : Option (Middle × List W) :=
  let k := hashW lv 0
  let l := (M.done.get k).getD []
  match l.lookup lv with
  | some cv => some (M, cv)
  | none =>
    match constsAt M.fn (lv.map fun v => whole (.c v)) with
    | none => none
    | some cv => some ({ M with done := M.done.set k ((lv, cv) :: l) }, cv)

def takeMiddle (f : Fn) : List Middle → Middle × List Middle
  | [] => (⟨f, .nil⟩, [])
  | M :: r => bif M.fn == f then (M, r) else ((takeMiddle f r).1, M :: (takeMiddle f r).2)

/-- Two short pieces in a row make one group. -/
def grouped : List Bits → List (List Bits)
  | a :: b :: r => bif Nat.blt 1 a.len && Nat.ble (a.len + b.len) 8 then [a, b] :: grouped r else [a] :: grouped (b :: r)
  | [a] => [[a]]
  | [] => []

/-- One more than the number of the group that holds the bits, or 0. -/
def groupOf (j lo len : Nat) : List (List Bits) → Nat → Nat
  | [], _ => 0
  | a :: r, k => bif a.any fun s => Nat.beq s.i j && Nat.ble s.lo lo && Nat.ble (lo + len) (s.lo + s.len) then k + 1
      else groupOf j lo len r (k + 1)

def joinLabel (a : Option Nat) (b : Nat) : Option Nat :=
  match a with
  | none => some b
  | some a => some (bif Nat.beq a b then a else 0)

def labelOf (n : Nat) (gs : List (List Bits)) (lab : Trie Nat) : List Slice → Option Nat → Option Nat
  | [], a => a
  | ⟨.c _, _, _⟩ :: r, a => labelOf n gs lab r a
  | ⟨.n j, lo, len⟩ :: r, a =>
    labelOf n gs lab r (joinLabel a (bif Nat.blt j n then groupOf j lo len gs 0 else (lab.get j).getD 0))

/-- The nodes that depend on one group only, with its number (a choice only). -/
def labels (n : Nat) (gs : List (List Bits)) : List Stmt → Nat → Trie Nat → Trie Nat
  | [], _, lab => lab
  | s :: r, i, lab =>
    let k := match s with
      | .cat l => (labelOf n gs lab l none).getD 0
      | .op _ a b c => (labelOf n gs lab [⟨a, 0, 64⟩, ⟨b, 0, 64⟩, ⟨c, 0, 64⟩] none).getD 0
      | _ => 0
    labels n gs r (i + s.width) (bif Nat.beq k 0 then lab else lab.set i k)

def unitOf (lab : Trie Nat) : Nat → Trie Unit → Trie Unit
  | 0, t => t
  | i + 1, t => unitOf lab i (bif (lab.get i).isSome then t.set i () else t)

abbrev Leaves := List (List Bits × List (Nat × List W))

def leafTable (lf : Fn) (grp : List Bits) (vs : List Nat) : List (Nat × List W) :=
  vs.filterMap fun v => (constsAt lf (fixBits grp v (idArgs lf.nIn))).map (v, ·)

/-- For each group the values of its leaves; and all leaves. -/
def leafParts (T : Trie Stmt) (n fuel : Nat) (lab : Trie Nat) (cuts : List Nat) :
    List (List Bits) → Nat → List Nat → Option (Leaves × List Nat)
  | [], _, _ => some ([], [])
  | grp :: r, k, vals =>
    let ls := cuts.filter fun j => (lab.get j).getD 0 == k + 1
    let atoms := ls.map Atom.n
    let len := bitsLen grp
    match part T (walk T .nil fuel (pushAtoms atoms []) .nil [] []).1.reverse (diag n) n atoms,
        leafParts T n fuel lab cuts r (k + 1) (vals.map (· / 2 ^ len)) with
    | some lf, some (ts, rest) =>
      bif grp.all fun s => Nat.ble s.len 64 then
        some ((grp, leafTable lf grp (bif Nat.ble len 8 then List.range (2 ^ len) else (vals.map (· % 2 ^ len)).eraseDups)) :: ts,
          ls ++ rest) else none
    | _, _ => none

def leafVals : Leaves → Nat → Option (List W)
  | [], _ => some []
  | e :: r, v =>
    match e.2.lookup (v % 2 ^ bitsLen e.1), leafVals r (v / 2 ^ bitsLen e.1) with
    | some a, some b => some (a ++ b)
    | _, _ => none

def cases (n : Nat) (ts : Leaves) (g : Nat → Fn) : List Nat → Middle → Tail → Option (Middle × Tail)
  | [], M, C => some (M, C)
  | v :: r, M, C =>
    match (leafVals ts v).bind M.at with
    | none => none
    | some (M, cv) =>
      match C.case n cv (g v) with
      | none => none
      | some C => cases n ts g r M C

/-- The leaves and the middle of a head. -/
def cutHead (head : Fn) (bits : List Bits) (vals : List Nat) : Option (Leaves × Fn) :=
  let T := stmtTrie head.body head.nIn .nil
  let gs := grouped bits
  let lab := labels head.nIn gs head.body head.nIn .nil
  let fuel := 8 * head.body.length + 64
  let w := walk T (unitOf lab (head.nIn + head.body.length) .nil) fuel (pushAtoms head.outs []) .nil [] []
  match leafParts T head.nIn fuel lab w.2.reverse gs 0 vals with
  | none => none
  | some (ts, ls) =>
    match part T w.1.reverse (ls.zipIdx 0) ls.length head.outs with
    | none => none
    | some mid => bif wfBody head.nIn head.body then some (ts, mid) else none

/-- One row: the results `outs` of `f` are those of `g v` where `bits` have a value `v` of `vals`. -/
def rowBy (f : Fn) (T : Trie Stmt) (heads : Trie Unit) (lo fuel : Nat) (outs : List Nat) (bits : List Bits) (vals : List Nat)
    (g : Nat → Fn) (Ms : List Middle) (Cs : List Tail) : Option (List Middle × List Tail) :=
  let atoms := (f.pick outs).outs
  let w := walk T heads fuel (pushAtoms atoms []) .nil [] []
  let cuts := w.2.reverse
  let cutAtoms := cuts.map Atom.n
  match part T w.1.reverse (diag f.nIn ++ cuts.zipIdx f.nIn) (f.nIn + cuts.length) atoms,
      part T (walk T .nil fuel (pushAtoms cutAtoms []) .nil [] []).1.reverse (diag lo) lo cutAtoms with
  | some tail, some head =>
    match cutHead head bits vals with
    | none => none
    | some (ts, mid) =>
      let M := takeMiddle mid Ms
      let C := takeTail f.nIn tail Cs
      bif Nat.ble lo f.nIn then (cases f.nIn ts g vals M.1 C.1).map fun r => (r.1 :: M.2, r.2 :: C.2) else none
  | _, _ => none

def rowsFrom (f : Fn) (T : Trie Stmt) (heads : Trie Unit) (lo fuel : Nat) (outs : Nat → List Nat) (bits : Nat → List Bits)
    (vals : Nat → List Nat) (g : Nat → Nat → Fn) : Nat → List Middle → List Tail → Bool
  | 0, _, _ => true
  | i + 1, Ms, Cs =>
    match rowBy f T heads lo fuel (outs i) (bits i) (vals i) (g i) Ms Cs with
    | none => false
    | some r => rowsFrom f T heads lo fuel outs bits vals g i r.1 r.2

/-- Rows `0 .. n-1` of a function whose bitwise operations are taken apart; the bits lie in the inputs below `lo`. -/
def rowsBy (f : Fn) (lo n : Nat) (outs : Nat → List Nat) (bits : Nat → List Bits) (vals : Nat → List Nat)
    (g : Nat → Nat → Fn) : Bool :=
  wfBody f.nIn f.body &&
    rowsFrom f (stmtTrie f.body f.nIn .nil) (headsOf lo f.body f.nIn .nil) lo (8 * f.body.length + 64) outs bits vals g n [] []

end NistP.Word.Rows
