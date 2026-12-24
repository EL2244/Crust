import Proof.Lanes.Form
/-!
# Abstract values of nodes

A node is a statement of the function on words. An entry describes its value, a number below `2^64`. Concatenations and
bitwise operations are kept symbolic and are examined when a field of them is read.
-/
namespace PQ.Lanes
open Isa

/-- A number below `2^top` whose low `k` bits are those of `v`. -/
structure Sl where
  v : Val
  k : Nat
  top : Nat
  deriving DecidableEq, Repr, Inhabited

def Sl.Is (α : Nat → Int) (s : Sl) (x : Nat) : Prop := x < 2 ^ s.top ∧ ∃ V, s.v.At α V ∧ (2 : Int) ^ s.k ∣ x - V

/-- How a node is computed from the values of its operands. -/
inductive How where
  | none
  | lin (a : Val) (k : Nat)
  | lt (a b : Val)
  | eqz (a : Val)
  | mux (c a b : Val) (k : Nat)
  | mul (a b : Val) (k : Nat)
  | pick (a : Val) (table : List Nat)
  | shr (a b : Val)
  deriving DecidableEq, Repr, Inhabited

def How.Is (α : Nat → Int) : How → Nat → Prop
  | .none, _ => True
  | .lin a k, x => ∃ A, a.At α A ∧ (2 : Int) ^ k ∣ x - A
  | .lt a b, x => ∃ A B, a.At α A ∧ b.At α B ∧ (x : Int) = if A < B then 1 else 0
  | .eqz a, x => ∃ A, a.At α A ∧ (x : Int) = if A = 0 then 1 else 0
  | .mux c a b k, x => ∃ C A B, c.At α C ∧ a.At α A ∧ b.At α B ∧ (2 : Int) ^ k ∣ x - if C = 0 then B else A
  | .mul a b k, x => ∃ A B, a.At α A ∧ b.At α B ∧ (2 : Int) ^ k ∣ x - A * B
  | .pick a t, x => ∃ A, a.At α A ∧ 0 ≤ A ∧ x = t.getD A.toNat 0
  | .shr a b, x => ∃ A B, a.At α A ∧ b.At α B ∧ 0 ≤ B ∧ (x : Int) = A / 2 ^ B.toNat

/-- When a node is zero. -/
inductive Zero where
  | none
  | le (t : Nat) (cs : List Cond)    -- it is at most t exactly if the conditions hold
  | two (t : Nat) (cs : List Cond)   -- it is t if they hold, else 0
  deriving DecidableEq, Repr, Inhabited

def Zero.Is (α : Nat → Int) : Zero → Nat → Prop
  | .none, _ => True
  | .le t cs, x => Iff' α (x ≤ t) cs
  | .two t cs, x => (x = 0 ∨ x = t) ∧ 0 < t ∧ Iff' α (x = t) cs

inductive Ent where
  | num (id : Nat) (s : Sl) (cutAt lowKey : Nat) (d : How) (z : Zero)   -- the low cutAt bits are zeros, then the anchor lowKey
  | inp (id w : Nat) (signed : Bool) (lo hi : Int)
  | cst (v : Nat)
  | nil
  | cons (e : Ent) (lo len : Nat) (r : Ent)
  | bit (id imm : Nat) (a b c : Ent)
  deriving DecidableEq, Repr, Inhabited

def tern (imm a b c : Nat) : Nat := ((Op.tern imm).eval (.ofNat 64 a) (.ofNat 64 b) (.ofNat 64 c)).toNat

def Ent.Is (σ : Nat → W) : Ent → Nat → Prop
  | .num id s j k d z, x => x = (σ id).toNat ∧ s.Is (anchor σ) x ∧ 2 ^ (j - k / 2 % 128) * anchor σ k = (x % 2 ^ j : Nat) ∧ d.Is (anchor σ) x ∧ z.Is (anchor σ) x
  | .inp id w sg lo hi, x => x = (σ id).toNat ∧ 0 < w ∧ ∀ t, (t + 1) * w ≤ 64 → lo ≤ bits x (t * w) w sg ∧ bits x (t * w) w sg ≤ hi
  | .cst v, x => x = v
  | .nil, x => x = 0
  | .cons e lo len r, x => lo + len ≤ 64 ∧ ∃ y z, e.Is σ y ∧ r.Is σ z ∧ x = (y >>> lo) % 2 ^ len + 2 ^ len * z
  | .bit id imm a b c, x => x = (σ id).toNat ∧ ∃ u v w, a.Is σ u ∧ b.Is σ v ∧ c.Is σ w ∧ x = tern imm u v w

def Sl.const (v : Nat) (len : Nat) : Sl := ⟨.const (Int.ofNat v), 64, len⟩
def Sl.raw (k len : Nat) : Sl := ⟨.one k 0 (p2 len - 1), 64, len⟩

/-- The representative of least absolute value modulo `2^t`. -/
def centre (c : Int) (t : Nat) : Int := (c + p2 (t - 1)) % p2 t - p2 (t - 1)

def Ts.centre (t : Nat) : Ts → Ts
  | .nil => .nil
  | .cons c k lo hi r => bif even c t then r.centre t else .cons (Lanes.centre c t) k lo hi (r.centre t)

/-- The remainder modulo `2^j`, if the terms or their least representatives determine it. -/
def Val.rem (a : Val) (j : Nat) : Option Val :=
  match a.split j with
  | some r => some r.2
  | none =>
    let t := Nat.add a.s j
    let l := a.ts.centre t
    let c := a.c - (a.c + l.least) / p2 t * p2 t
    bif ile (c + l.most) (p2 t - 1) then some ⟨a.s, c, l, -((-(c + l.least)) / p2 a.s), (c + l.most) / p2 a.s⟩ else none

def Val.fitsU (v : Val) (len : Nat) : Bool := !ineg v.lo && ile v.hi (p2 len - 1)
def Val.fitsS (v : Val) (w : Nat) : Bool := ile (-p2 (w - 1)) v.lo && ile v.hi (p2 (w - 1) - 1)
def Val.isMask (v : Val) : Bool := ile (-1) v.lo && ile v.hi 0

/-- The low `len` bits of a number whose low `k` bits are those of `v`; `raw` is the anchor of these bits. -/
def lowBits (v : Val) (k len : Nat) (exact : Bool) (raw : Nat) : Sl :=
  bif Nat.ble len k then
    bif v.fitsU len then ⟨v, 64, len⟩ else
    bif exact then
      bif v.isMask then ⟨v.scale (1 - p2 len), 64, len⟩ else
      let t := v.tight
      bif t.fitsU len then ⟨t, 64, len⟩ else
      match t.rem len with
      | some r => ⟨r, 64, len⟩
      | none => .raw raw len
    else ⟨v, len, len⟩
  else bif exact then .raw raw len else ⟨v, k, len⟩

/-- The quotient by `2^j`; `low` is the anchor of the remainder (0: the remainder is zero). -/
def Val.floor (v : Val) (j low : Nat) : Val :=
  bif ieq (v.lo / p2 j) (v.hi / p2 j) then .const (v.lo / p2 j) else
  bif v.isMask then v else
  match v.split j with
  | some r => r.1
  | none =>
    let n := Nat.mod (Nat.div low 2) 128
    v.over j (bif Nat.beq low 0 then .const 0 else bif Nat.ble j n then .one low 0 (p2 j - 1) else
      ⟨0, 0, .cons (p2 (Nat.sub j n)) low 0 (p2 n - 1) .nil, 0, p2 j - 1⟩)

/-- Bits `lo .. lo+len-1` of a number `s` that lies in node `id` from bit `off` on. -/
def Sl.cut (s : Sl) (id off lo len : Nat) (exact : Bool) (cutAt lowKey : Nat) : Sl :=
  bif Nat.ble s.top lo then .const 0 0 else
  let len := bif Nat.ble (Nat.add lo len) s.top then len else Nat.sub s.top lo
  bif Nat.beq lo 0 then
    bif Nat.beq len cutAt && Nat.beq lowKey 0 then .const 0 0 else
    lowBits s.v s.k len exact (bif Nat.beq len cutAt && Nat.beq (Nat.mod (Nat.div lowKey 2) 128) len then lowKey else key id off len false) else
  bif Nat.ble s.k lo then .raw (key id (Nat.add off lo) len false) len else
  lowBits (s.v.floor lo (bif Nat.beq lo cutAt then lowKey else key id off lo false)) (Nat.sub s.k lo) len exact
    (key id (Nat.add off lo) len false)

/-- `n` consecutive fields of an input, each times its weight. -/
def pieces (id w : Nat) (sg : Bool) (lo hi : Int) : Nat → Nat → Nat → Ts
  | 0 => fun _ _ => .nil
  | n + 1 => fun at_ sh => .cons (p2 sh) (key id at_ w sg) lo hi (pieces id w sg lo hi n (Nat.add at_ w) (Nat.add sh w))

def inpSlice (id w : Nat) (sg : Bool) (rlo rhi : Int) (lo len : Nat) (exact : Bool) : Sl :=
  let first := Nat.div lo w
  let off := Nat.mul first w
  let n := Nat.sub (Nat.div (Nat.add (Nat.add lo len) (Nat.sub w 1)) w) first
  bif Nat.ble (Nat.add off (Nat.mul n w)) 64 && Nat.ble (Nat.add lo len) (Nat.add off (Nat.mul n w)) then
    bif Nat.beq n 1 then
      Sl.cut ⟨.one (key id off w sg) rlo rhi, bif ineg rlo then w else 64, w⟩ id off (Nat.sub lo off) len exact 0 0
    else bif ineg rlo then .raw (key id lo len false) len else
      Sl.cut ⟨⟨0, 0, pieces id w sg rlo rhi n off 0, 0, p2 (Nat.mul n w) - 1⟩, 64, Nat.mul n w⟩ id off (Nat.sub lo off) len exact 0 0
  else .raw (key id lo len false) len

/-- The low `len` bits, if they are known. -/
def Sl.known (s : Sl) (len : Nat) : Option Nat :=
  bif Nat.ble len s.k && ieq s.v.lo s.v.hi then some (s.v.lo % p2 len).toNat else none

/-- A bitwise function of one unknown `x`, which gives `g0` on zeros and `g1` on ones. -/
def bitOne (x : Sl) (g0 g1 len : Nat) : Option Sl :=
  bif Nat.beq g0 g1 then some (.const g0 len) else
  bif Nat.ble len x.k then
    bif x.v.isMask then some ⟨(Val.const (Int.ofNat g0)).add (x.v.scale (Int.ofNat g0 - Int.ofNat g1)), 64, len⟩ else
    bif Nat.beq (Nat.succ (Nat.add g0 g1)) (Nat.pow 2 len) then
      bif Nat.beq g0 0 then some ⟨x.v, len, len⟩ else
      bif Nat.beq g1 0 then some ⟨(Val.const (p2 len - 1)).sub x.v, len, len⟩ else
      bif Nat.beq (Nat.mul 2 g0) (Nat.pow 2 len) then some ⟨x.v.add (.const (Int.ofNat g0)), len, len⟩ else none
    else none
  else none

/-- The number of bits of a value that is known exactly. -/
def Sl.size (s : Sl) (len : Nat) : Option Nat :=
  bif Nat.ble len s.k && s.v.fitsU len then some (Nat.succ (Nat.log2 s.v.hi.toNat)) else none

def Sl.isZero (s : Sl) (len : Nat) : Bool :=
  match s.known len with
  | some v => Nat.beq v 0
  | none => false

def ternLow (imm a b c len : Nat) : Nat := Nat.mod (tern imm a b c) (Nat.pow 2 len)

/-- `a` and `b` have no bit in common; `below j` is the low `j` bits of `b`. -/
def apart (a : Sl) (below : Nat → Sl) (len : Nat) : Bool :=
  match a.size len with
  | some j => Nat.blt j len && (below j).isZero j
  | none => false

def bitSlice (imm : Nat) (a b c : Sl) (belowA belowB : Nat → Sl) (len : Nat) : Option Sl :=
  let ones := Nat.pred (Nat.pow 2 64)
  match a.known len, b.known len, c.known len with
  | some u, some v, some w => some (.const (ternLow imm u v w len) len)
  | none, some v, some w => bitOne a (ternLow imm 0 v w len) (ternLow imm ones v w len) len
  | some u, none, some w => bitOne b (ternLow imm u 0 w len) (ternLow imm u ones w len) len
  | some u, some v, none => bitOne c (ternLow imm u v 0 len) (ternLow imm u v ones len) len
  | _, _, _ =>
    bif (Nat.beq imm 0xfc || Nat.beq imm 0x3c) && (apart a belowB len || apart b belowA len) then
      some ⟨a.v.add b.v, bif Nat.ble a.k b.k then a.k else b.k, len⟩
    else none

/-- The form would not give the low bits exactly. -/
def lost (o : Option Sl) (len : Nat) : Bool :=
  match o with
  | some s => !s.v.fitsU len && !s.v.isMask && !s.v.tight.fitsU len && (s.v.tight.rem len).isNone
  | none => false

/-- The bits below `n` that the mask `v` selects, and a run of `r` more from `n` on. -/
def runs (get : Nat → Nat → Val) (v : Nat) : Nat → Nat → Val
  | 0 => fun r => get 0 r
  | n + 1 => fun r =>
    bif Nat.beq (Nat.mod (Nat.shiftRight v n) 2) 1 then runs get v n (Nat.succ r) else
    bif Nat.beq r 0 then runs get v n 0 else (runs get v n 0).add ((get (Nat.succ n) r).scale (p2 (Nat.succ n)))

/-- Bits `lo .. lo+len-1` of an entry. With `exact` the result has `k = 64` and a range inside `0 .. 2^len - 1`. -/
def Ent.slice : Ent → Nat → Nat → Bool → Sl
  | .num id s j k _ _ => fun lo len ex => s.cut id 0 lo len ex j k
  | .inp id w sg rlo rhi => fun lo len ex => inpSlice id w sg rlo rhi lo len ex
  | .cst v => fun lo len _ => .const (Nat.mod (Nat.shiftRight v lo) (Nat.pow 2 len)) len
  | .nil => fun _ _ _ => .const 0 0
  | .cons e l n r => fun lo len ex =>
    bif Nat.ble n lo then r.slice (Nat.sub lo n) len ex else
    bif Nat.ble (Nat.add lo len) n then e.slice (Nat.add l lo) len ex else
      let m := Nat.sub n lo
      let a := e.slice (Nat.add l lo) m true
      let b := r.slice 0 (Nat.sub len m) ex
      bif Nat.beq b.top 0 then (bif ex then a else bif Nat.beq m 1 then a else e.slice (Nat.add l lo) m false) else
      ⟨a.v.add (b.v.scale (p2 m)), bif Nat.ble 64 b.k then 64 else Nat.add m b.k, Nat.add m b.top⟩
  | .bit id imm a b c => fun lo len ex =>
    let go := fun (x : Bool) => bitSlice imm (a.slice lo len x) (b.slice lo len x) (c.slice lo len x)
      (fun j => a.slice lo j false) (fun j => b.slice lo j false) len
    match go (ex && lost (go false) len) with
    | some s => lowBits s.v s.k len ex (key id lo len false)
    | none =>
      match imm, a, b with
      | 0xc0, .cst v, _ => ⟨runs (fun i n => (b.slice (Nat.add lo i) n true).v) (Nat.shiftRight v lo) len 0, 64, len⟩
      | 0xc0, _, .cst v => ⟨runs (fun i n => (a.slice (Nat.add lo i) n true).v) (Nat.shiftRight v lo) len 0, 64, len⟩
      | _, _, _ => .raw (key id lo len false) len

/-- The field read as signed; `raw` is its anchor. -/
def Ent.signed (e : Ent) (lo w raw : Nat) : Val :=
  let s := e.slice lo w false
  bif Nat.ble w s.k then
    bif s.v.fitsS w then s.v else
    let t := s.v.tight
    bif t.fitsS w then t else
    match (t.add (.const (p2 (w - 1)))).rem w with
    | some r => r.add (.const (-p2 (w - 1)))
    | none => .one raw (-p2 (w - 1)) (p2 (w - 1) - 1)
  else bif Nat.blt s.top w then (e.slice lo w true).v else .one raw (-p2 (w - 1)) (p2 (w - 1) - 1)

/-- The exact value of a field. -/
def Ent.field (e : Ent) (id lo len : Nat) (sg : Bool) : Val :=
  bif sg then e.signed lo len (key id lo len true) else (e.slice lo len true).v

end PQ.Lanes
