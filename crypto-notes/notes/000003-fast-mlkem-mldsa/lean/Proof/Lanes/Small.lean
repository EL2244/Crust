import Proof.Lanes.Piece
import Proof.Lanes.Slots
/-!
# Lemmas and verdicts in the first pass
-/
namespace PQ.Lanes
open Isa

/-! ## When a field is small, or all ones -/

def Val.same (a b : Val) : Bool := let d := a.sub b; izero d.c && d.ts.isNil

/-- Every term is at least 0. -/
def Ts.upward : Ts → Bool
  | .nil => true
  | .cons c _ lo hi r => (bif ineg c then ile hi 0 else !izero c && !ineg lo) && r.upward

def Ts.zeros : Ts → List Cond
  | .nil => []
  | .cons _ k lo hi r => ⟨.one k lo hi, 0, 0⟩ :: r.zeros

/-- The value is at most `t`, or is `2^len - 1`. -/
def leaf (v : Val) (len t : Nat) (up : Bool) : List Cond :=
  bif up then (bif ile (p2 len - 1) v.lo then [] else [⟨v, p2 len - 1, p2 len - 1⟩]) else
  bif ile v.hi t then [] else
  bif Nat.beq t 0 && izero v.c && v.ts.upward then v.ts.zeros else [⟨v, 0, t⟩]

def differAt (a b : Ent) (lo len : Nat) : Cond := ⟨(a.slice lo len true).v.sub (b.slice lo len true).v, 0, 0⟩

def differBytes (a b : Ent) : Nat → Nat → List Cond
  | 0, _ => []
  | n + 1, lo => differAt a b lo 8 :: differBytes a b n (Nat.add lo 8)

/-- Equal fields, byte by byte if they are whole bytes. -/
def differ (a b : Ent) (lo len : Nat) : List Cond :=
  bif Nat.beq (Nat.mod len 8) 0 then differBytes a b (Nat.div len 8) lo else [differAt a b lo len]

/-- `j`, if `b` is `2^j - 1` and `a` has `j` bits at most. -/
def flips (a b : Sl) (len : Nat) : Option Nat :=
  match b.known len with
  | some v => let j := Nat.log2 (Nat.succ v); bif Nat.beq (Nat.pow 2 j) (Nat.succ v) && Nat.ble a.top j && Nat.ble j len then some j else none
  | none => none

def numWhen (s : Sl) (z : Zero) (lo len t : Nat) (up : Bool) : Option (List Cond) :=
  match z with
  | .none => none
  | .le u cs =>
    bif up || !Nat.beq t u then none else
    bif Nat.beq lo 0 && Nat.ble s.top len then some cs else
    bif Nat.beq t 0 && (ile (-p2 lo) s.v.lo && ile s.v.hi 0) && Nat.ble s.top s.k && Nat.ble (Nat.add lo len) s.k && Nat.blt 0 len then some cs else none
  | .two u cs =>
    bif up && Nat.blt 0 len && Nat.beq (Nat.succ (Nat.mod (Nat.shiftRight u lo) (Nat.pow 2 len))) (Nat.pow 2 len) then some cs else none

/-- Conditions under which bits `lo .. lo+len-1` are all ones (`up`) or at most `t`. -/
def Ent.when : Ent → Nat → Nat → Nat → Bool → List Cond
  | .num id s j k d z => fun lo len t up =>
    match numWhen s z lo len t up with
    | some cs => cs
    | none => leaf ((Ent.num id s j k d z).slice lo len true).v len t up
  | .cons e l n r => fun lo len t up =>
    bif Nat.ble n lo then r.when (Nat.sub lo n) len t up else
    bif Nat.ble (Nat.add lo len) n then e.when (Nat.add l lo) len t up else
    bif up || Nat.beq t 0 then e.when (Nat.add l lo) (Nat.sub n lo) t up ++ r.when 0 (Nat.sub len (Nat.sub n lo)) t up else
    bif Nat.beq (r.slice 0 (Nat.sub len (Nat.sub n lo)) false).top 0 then e.when (Nat.add l lo) (Nat.sub n lo) t up else
    leaf ((Ent.cons e l n r).slice lo len true).v len t up
  | .bit id imm a b c => fun lo len t up =>
    let other := fun (_ : Unit) => leaf ((Ent.bit id imm a b c).slice lo len true).v len t up
    bif up then
      bif Nat.beq imm 0xc0 then a.when lo len t true ++ b.when lo len t true else
      bif Nat.beq imm 0x80 then a.when lo len t true ++ (b.when lo len t true ++ c.when lo len t true) else
      bif Nat.beq imm 0x3c then
        match flips (a.slice lo len false) (b.slice lo len false) len with
        | some j => bif Nat.beq j len then a.when lo len 0 false else other ()
        | none => other ()
      else other ()
    else bif Nat.beq t 0 then
      bif Nat.beq imm 0xfc then a.when lo len 0 false ++ b.when lo len 0 false else
      bif Nat.beq imm 0xfe then a.when lo len 0 false ++ (b.when lo len 0 false ++ c.when lo len 0 false) else
      bif Nat.beq imm 0xf6 then a.when lo len 0 false ++ differ b c lo len else
      bif Nat.beq imm 0x3c then
        match flips (a.slice lo len false) (b.slice lo len false) len with
        | some j => a.when lo j 0 true
        | none => bif (b.slice lo len false).isZero len then a.when lo len 0 false else differ a b lo len
      else other ()
    else other ()
  | e => fun lo len t up => leaf (e.slice lo len true).v len t up

def Ent.exact (e : Ent) : Val := (e.slice 0 64 true).v

/-- `a < b` for unsigned words, one of which is known. -/
def belowZero (ea eb : Ent) : Zero :=
  match (ea.slice 0 64 false).known 64, (eb.slice 0 64 false).known 64 with
  | some t, _ => .le 0 (eb.when 0 64 t false)
  | none, some (t + 1) => .two 1 (ea.when 0 64 t false)
  | _, _ => .none

/-- When the result of an operation is small; `t` is the bound that is tracked through maxima, and for a
negation it says which of the two values is described. -/
def zeroOf (o : Op) (ea eb ec : Ent) (t : Nat) : Zero :=
  match o with
  | .eqz => .two 1 (ea.when 0 64 0 false)
  | .sub =>
    bif (ea.slice 0 64 false).isZero 64 then
      bif Nat.beq t 0 then .le 0 (eb.when 0 64 0 false) else
      bif Nat.ble (eb.slice 0 64 false).top 1 then .two 18446744073709551615 (eb.when 0 1 0 true) else .none
    else .none
  | .ltu =>
    bif Nat.beq t 1 then
      bif Nat.ble (ea.slice 0 64 false).top 1 && ieq eb.exact.lo 1 && ieq eb.exact.hi 1 then .le 0 (ea.when 0 1 0 true) else .none
    else belowZero ea eb
  | .borrow w =>
    bif Nat.ble w 64 && (ea.slice 0 64 false).isZero 64 && (ec.slice 0 64 false).isZero 64 then .le 0 (eb.when 0 w 0 false) else .none
  | .sbb => bif (ea.slice 0 64 false).isZero 64 && (eb.slice 0 64 false).isZero 64 then .le 0 (ec.when 0 1 0 false) else .none
  | .lts => bif ea.exact.fitsU 63 && eb.exact.fitsU 63 then belowZero ea eb else .none
  | .sext w =>
    bif Nat.blt 0 w && Nat.ble w 64 && (ea.slice 0 w true).v.fitsU (w - 1) then .le t (ea.when 0 w t false) else .none
  | .mux =>
    match ea with
    | .num _ _ _ _ (.lt a b) _ =>
      bif a.same ec.exact && b.same eb.exact then .le t (eb.when 0 64 t false ++ ec.when 0 64 t false) else .none
    | _ => bif ile 1 eb.exact.lo && ile ec.exact.hi 0 then .le 0 (ea.when 0 64 0 false) else .none
  | _ => .none

/-! ## Applying a lemma -/

structure Ref where
  p : Path
  id : Nat
  lo : Nat
  len : Nat
  sg : Bool
  deriving Repr, Inhabited

def Ref.key (r : Ref) : Nat := PQ.Lanes.key r.id r.lo r.len r.sg
def Ref.ok (r : Ref) : Bool := Nat.blt 0 r.len && Nat.ble (Nat.add r.lo r.len) 64

inductive Leaf where
  | key (k : Nat)      -- an anchor that occurs in the forms
  | field (r : Ref)    -- a field, whose form is reported
  deriving Repr, Inhabited

def Leaf.name : Leaf → Nat
  | .key k => k
  | .field r => r.key

def termsV (env : Nat → Val) (c : Int) : List (Int × Nat) → Val
  | [] => .const c
  | t :: r => ((env t.2).scale t.1).add (termsV env c r)

def Opd.fits (o : Opd) (env : Nat → Val) (a : Val) : Bool := (a.scale (p2 o.s)).same (termsV env o.a.c o.a.terms)

def fitsDef (env : Nat → Val) (len : Nat) : ROp → How → Option (List Ts)
  | .lin a, .lin v k => bif Nat.ble len k && a.fits env v then some [v.ts] else none
  | .lt a b, .lt u v => bif a.fits env u && b.fits env v then some [u.ts, v.ts] else none
  | .eqz a, .eqz u => bif a.fits env u then some [u.ts] else none
  | .ite c a b, .mux w u v k => bif Nat.ble len k && c.fits env w && a.fits env u && b.fits env v then some [w.ts, u.ts, v.ts] else none
  | .mul a b, .mul u v k => bif Nat.ble len k && a.fits env u && b.fits env v then some [u.ts, v.ts] else none
  | .pick a t, .pick u t' => bif decide (t = t') && a.fits env u then some [u.ts] else none
  | .shr a b, .shr u v => bif a.fits env u && b.fits env v then some [u.ts, v.ts] else none
  | _, _ => none

/-- The step describes the field; gives the forms that were read. -/
def fitsStep (env : Nat → Val) (s : RStep) (r : Ref) (byDef : Bool) (e : Ent) : Option (List Ts) :=
  let named := Nat.beq s.len r.len && s.sg == r.sg
  bif byDef then
    match e with
    | .num _ _ _ _ d _ => bif named && Nat.beq r.lo 0 then fitsDef env r.len s.op d else none
    | _ => none
  else
    match s.op, e with
    | .lin a, e =>
      let x := e.slice r.lo r.len false
      bif (named && Nat.ble r.len x.k || Nat.beq s.len x.top && Nat.blt 0 s.len && !s.sg && Nat.ble x.top x.k && Nat.blt x.top r.len) &&
        a.fits env x.v then some [x.v.ts] else none
    | .div a d, e =>
      let x := e.slice 0 (Nat.add r.lo r.len) false
      bif named && Nat.beq d (Nat.pow 2 r.lo) && Nat.ble (Nat.add r.lo r.len) x.k && a.fits env x.v then some [x.v.ts] else none
    | .bit imm len a b c, .bit _ imm' ea eb ec =>
      let (x, y, z) := (ea.slice r.lo len false, eb.slice r.lo len false, ec.slice r.lo len false)
      bif named && Nat.beq imm imm' && Nat.beq len r.len && Nat.ble len x.k && Nat.ble len y.k && Nat.ble len z.k &&
        a.fits env x.v && b.fits env y.v && c.fits env z.v then some [x.v.ts, y.v.ts, z.v.ts] else none
    | _, _ => none

/-- The last field and all forms that were read. -/
def fitsSteps (t : Slots) : List RStep → List (Ref × Bool) → Nat → (Nat → Val) → Option Ref → List Ts → Option (Ref × List Ts)
  | [], [], _, _, some last, seen => some (last, seen)
  | s :: r, x :: xs, n, env, _, seen =>
    bif x.1.ok then
      match fitsStep env s x.1 x.2 (x.1.p.get x.1.id t) with
      | some l => fitsSteps t r xs (Nat.succ n) (push n (.one x.1.key 0 0) env) (some x.1) (l ++ seen)
      | none => none
    else none
  | _, _, _, _, _, _ => none

def Ts.covers (k : Nat) (lo hi : Int) : Ts → Bool
  | .nil => false
  | .cons _ k' l h r => (Nat.beq k k' && ile lo l && ile h hi) || r.covers k lo hi

def Ref.val (r : Ref) (t : Slots) : Val := ((r.p.get r.id t).field r.id r.lo r.len r.sg).tight

def leafVals (t : Slots) : List Leaf → Box → Nat → Nat → Val
  | .key k :: r, b :: bs, i => push i (.one k b.1 b.2) (leafVals t r bs (Nat.succ i))
  | .field f :: r, _ :: bs, i => push i (f.val t) (leafVals t r bs (Nat.succ i))
  | _, _, _ => fun _ => .const 0

def leafKeys : List Leaf → Box → Nat → Nat → Val
  | l :: r, b :: bs, i => push i (.one l.name b.1 b.2) (leafKeys r bs (Nat.succ i))
  | _, _, _ => fun _ => .const 0

def leavesOk (t : Slots) (seen : List Ts) : List Leaf → Box → Bool
  | [], [] => true
  | .key k :: r, b :: bs => seen.any (·.covers k b.1 b.2) && leavesOk t seen r bs
  | .field f :: r, b :: bs => f.ok && ile b.1 (f.val t).lo && ile (f.val t).hi b.2 && leavesOk t seen r bs
  | _, _ => false

def report (t : Slots) : List Leaf → List Found → List Found
  | [], out => out
  | .key _ :: r, out => report t r out
  | .field f :: r, out => report t r (.val f.key (f.val t) :: out)

/-- The entry of a node whose low bits have the value `v`. -/
def replaced (r : Ref) (e : Ent) (v : Val) : Ent :=
  let s := e.slice 0 64 false
  let k := bif !r.sg && Nat.ble s.top r.len then 64 else
    bif Nat.ble r.len s.k && (bif r.sg then s.v.fitsS r.len else s.v.fitsU r.len) then s.k else r.len
  .num r.id ⟨v, k, s.top⟩ 0 0 (match e with
    | .num _ _ _ _ .none _ => .lin s.v s.k
    | .num _ _ _ _ d _ => d
    | _ => .lin s.v s.k) .none

inductive Ext where
  /-- Lemma `j`, whose small function is number `g` of the claim. -/
  | apply (j g : Nat) (leaves : List Leaf) (steps : List (Ref × Bool)) (replace : Bool)
  /-- Lemma `j` says that a flag tests a range. -/
  | test (j : Nat) (leaves : List Leaf) (steps : List (Ref × Bool)) (lo hi : Int)
  | spread (r : Ref)   -- a field is the sum of its bits
  | zero (r : Ref)
  | one (p : Path) (id lo : Nat)
  deriving Repr, Inhabited

def conclude (small : List (List Step)) (L : Lemma) (g : Nat) (names env : Nat → Val) (k : Nat) (out : List Found) :
    Option (Val × List Found) :=
  match L.target with
  | .fn c d f args =>
    bif decide (small.getD g [] = f) then
      some (.one k L.lo L.hi, .fn k L.m c d g (args.map fun a => (termsV names a.1.c a.1.terms, a.2)) :: out) else none
  | .lin a =>
    let v := termsV env a.c a.terms
    bif Nat.beq L.m 0 then some (⟨v.s, v.c, v.ts, L.lo, L.hi⟩, out) else some (.one k L.lo L.hi, .res k L.m v :: out)

/-- 0 exactly if the argument lies in the range. -/
def outside (lo hi : Int) : List Step := [.lt ⟨0, [(1, 0)]⟩ ⟨lo, []⟩, .lt ⟨hi, []⟩ ⟨0, [(1, 0)]⟩, .lin ⟨0, [(1, 1), (1, 2)]⟩]

def tested (L : Lemma) (env : Nat → Val) (r : Ref) (lo hi : Int) : Ent → Option Ent
  | .num id s j k d _ =>
    match L.target with
    | .fn c e f args =>
      bif decide (f = outside lo hi) && decide (args = [(⟨0, [(1, 0)]⟩, 0)]) && Nat.beq L.m 0 && Nat.beq r.lo 0 && !r.sg && Nat.ble s.top r.len && Nat.ble s.top 1 then
        bif izero c && ieq e 1 then some (.num id s j k d (.le 0 [⟨env 0, lo, hi⟩])) else
        bif ieq c 1 && ieq e (-1) then some (.num id s j k d (.two 1 [⟨env 0, lo, hi⟩])) else none
      else none
    | _ => none
  | _ => none

def weighted (e : Ent) (lo : Nat) : Nat → Val
  | 0 => .const 0
  | n + 1 => (weighted e lo n).add ((e.slice (Nat.add lo n) 1 true).v.scale (p2 n))

def Ext.run (small : List (List Step)) (lemmas : List Lemma) (t : Slots) (out : List Found) : Ext → Option (Slots × List Found)
  | .apply j g ls steps replace =>
    match lemmas[j]? with
    | none => none
    | some L =>
      let env := leafVals t ls L.box 0
      match fitsSteps t L.steps steps L.box.length env none [] with
      | none => none
      | some (r, seen) =>
        bif leavesOk t seen ls L.box then
          match conclude small L g (leafKeys ls L.box 0) env r.key (report t ls out) with
          | none => none
          | some (v, out) =>
            bif replace then (bif Nat.beq r.lo 0 then some (r.p.set r.id (replaced r (r.p.get r.id t) v) t, out) else none)
            else some (t, .val r.key v :: out)
        else none
  | .test j ls steps lo hi =>
    match lemmas[j]? with
    | none => none
    | some L =>
      let env := leafVals t ls L.box 0
      match fitsSteps t L.steps steps L.box.length env none [] with
      | none => none
      | some (r, seen) =>
        bif leavesOk t seen ls L.box then
          match tested L env r lo hi (r.p.get r.id t) with
          | some e => some (r.p.set r.id e t, out)
          | none => none
        else none
  | .spread r => bif r.ok && !r.sg then some (t, .val r.key (weighted (r.p.get r.id t) r.lo r.len) :: out) else none
  | .zero r => bif r.ok && !r.sg then some (t, .zero r.key ((r.p.get r.id t).when r.lo r.len 0 false) :: out) else none
  | .one p id lo => bif Nat.blt lo 64 then some (t, .one (key id lo 1 false) ((p.get id t).when lo 1 0 true) :: out) else none

end PQ.Lanes
