import NistP.Word.Norm
/-!
# Comparing word functions that select by masks

Assembly selects by `cmov` or `vpblendvb` where the word-level program selects by a mask.  Here a mask is
kept as one bit repeated, and every selection becomes a choice by that bit, byte by byte.
The proofs are in `MasksSound.lean`.
-/
namespace NistP.Entries
open Isa Isa.Sym NistP.Word

/-- Bit `k` of node `i`. -/
structure Bit where
  i : Nat
  k : Fin 64
  deriving DecidableEq, Repr

def Bit.rep (β : Bit) (n : Nat) : List Slice := List.replicate n ⟨.n β.i, β.k, 1⟩
def low1 (n : Nat) : W := BitVec.ofNat 64 (2 ^ n - 1)

/-- One bit, `n` times. -/
def uni : SV → Option (Bit × Nat)
  | .cat (⟨.n i, k, 1⟩ :: r) => 
    if h : k < 64 then (if r.all (· == ⟨.n i, k, 1⟩) then some (⟨i, ⟨k, h⟩⟩, r.length + 1) else none) else none
  | _ => none

def findDef (i : Nat) : List (Nat × Stmt) → Option Stmt
  | [] => none
  | (j, s) :: r => if j = i then some s else if j < i then none else findDef i r

/-- The bit of which `β` is the negation, if it was made so. -/
def negOf (β : Bit) (b : Bld) : Option Bit :=
  match findDef β.i b.rev with
  | some (.op .xor (.n j) (.c v) _) => if v.getLsbD β.k then some ⟨j, β.k⟩ else none
  | _ => none

def notB (β : Bit) (b : Bld) : Bit × Bld :=
  match negOf β b with
  | some γ => (γ, b)
  | none => let r := b.node (.op .xor (.n β.i) (.c (BitVec.twoPow 64 β.k)) (.c 0)); (⟨r.1, β.k⟩, r.2)

def andB (β γ : Bit) (b : Bld) : Bit × Bld :=
  if β = γ then (β, b) else let r := emitOp .and (β.rep 1) (γ.rep 1) [] b; (⟨r.1, 0⟩, r.2)

abbrev Choice := Bit → SV → SV → Bld → SV × Bld

/-- `n` if the value is `2^n - 1`. -/
def ones? : SV → Option Nat
  | .c v => let n := (v.toNat + 1).log2; if v = low1 n ∧ 0 < n ∧ n ≤ 64 then some n else none
  | _ => none

/-- `x` if the bit is set, else 0. -/
def gate (g : Choice) (β : Bit) (x : SV) (b : Bld) : SV × Bld :=
  match ones? x, uni x with
  | some n, _ => (.cat (β.rep n), b)
  | _, some (γ, n) => let r := andB β γ b; (.cat (r.1.rep n), r.2)
  | _, _ => g β x (.c 0) b

/-- `2^n - 1` if the bit is set, else `y`, itself a bit `n` times. -/
def orRep (β γ : Bit) (n : Nat) (b : Bld) : SV × Bld :=
  let p := notB β b
  let q := notB γ p.2
  let r := andB p.1 q.1 q.2
  let s := notB r.1 r.2
  (.cat (s.1.rep n), s.2)

def muxPos (g : Choice) (β : Bit) (x y : SV) (b : Bld) : SV × Bld :=
  if x = y then (x, b) else
  if y = .c 0 then gate g β x b else
  if x = .c 0 ∧ ((ones? y).isSome ∨ (uni y).isSome) then let r := notB β b; gate g r.1 y r.2 else
  match ones? x, uni y, uni x, ones? y with
  | some n, some (γ, m), _, _ => if n = m then orRep β γ n b else g β x y b
  | _, _, some (γ, m), some n => if n = m then let r := notB β b; orRep r.1 γ n r.2 else g β x y b
  | _, _, _, _ => g β x y b

def muxRaw : Choice := fun β x y b =>
  match pureSlices x, pureSlices y with
  | some l, some m => mkOp [] .mux (.cat (β.rep 1)) (ofSlices l) (ofSlices m) b
  | _, _ => (.poison, b)

def muxBytes (β : Bit) (x y : List Slice) : Nat → Nat → Bld → Option (List Slice × Bld)
  | 0, _, b => some ([], b)
  | n + 1, p, b =>
    let r := muxPos muxRaw β (ofSlices (extS x p 8)) (ofSlices (extS y p 8)) b
    match r.1.slices r.2 with
    | none => none
    | some (l, b) =>
      match muxBytes β x y n (p + 8) b with
      | none => none
      | some (t, b) => some (fit l 8 ++ t, b)

def muxGen (β : Bit) (x y : SV) (b : Bld) : SV × Bld :=
  match x.slices b with
  | none => (.poison, b)
  | some (u, b) =>
    match y.slices b with
    | none => (.poison, b)
    | some (v, b) =>
      match muxBytes β u v 8 0 b with
      | none => (.poison, b)
      | some (l, b) => (ofSlices l, b)

/-- `x` if the bit is set, else `y`. -/
def muxB (β : Bit) (x y : SV) (b : Bld) : SV × Bld :=
  match negOf β b with
  | some γ => muxPos muxGen γ y x b
  | none => muxPos muxGen β x y b

/-- The value when the bit `β` is `t`. -/
def fixB (β : Bit) (t : Bool) (v : SV) : SV :=
  match uni v with
  | some (γ, n) => if γ = β then .c (if t then low1 n else 0) else v
  | none => v

def isFlag : Op → Bool
  | .carry _ | .borrow _ | .ovfAdd _ | .ovfSub _ | .eqz | .ltu | .lts => true
  | _ => false

/-- `mkOp`; a flag is one bit. -/
def mkFlag (o : Op) (x y z : SV) (b : Bld) : SV × Bld :=
  if o = .tern 202 ∧ x = .c 0 then (z, b) else if o = .tern 202 ∧ x = .c (low1 64) then (y, b) else
  let r := mkOp [] o x y z b
  if isFlag o then
    match r.1.slices r.2 with
    | some (l, b) => (ofSlices (fit l 1), b)
    | none => r
  else r

/-- The bit on which to distinguish cases (a choice only). -/
def pivot (o : Op) (x y z : SV) : Option Bit :=
  match (uni x).orElse fun _ => (uni y).orElse fun _ => uni z with
  | none => none
  | some (β, _) =>
    if isConst (fixB β true x) && isConst (fixB β true y) && isConst (fixB β true z) then some β else
    match o with
    | .mux => (uni x).map (·.1)
    | .and | .or | .xor | .tern _ => some β
    | _ => none

def mkCases : Nat → Op → SV → SV → SV → Bld → SV × Bld
  | 0, o, x, y, z, b => mkFlag o x y z b
  | f + 1, o, x, y, z, b =>
    match pivot o x y z with
    | some β =>
      let p := mkCases f o (fixB β true x) (fixB β true y) (fixB β true z) b
      let q := mkCases f o (fixB β false x) (fixB β false y) (fixB β false z) p.2
      muxB β p.1 q.1 q.2
    | none => mkFlag o x y z b

def mkM (o : Op) (x y z : SV) (b : Bld) : SV × Bld :=
  match o with
  | .mux =>
    if isConst x || (uni x).isSome then mkCases 3 .mux x y z b else
      let r := mkFlag .eqz x (.c 0) (.c 0) b
      mkCases 3 .mux r.1 z y r.2
  | .sar =>
    if y = .c 63 then
      let r := mkOp [] (.ext 63 1) x (.c 0) (.c 0) b
      mkCases 3 .sub (.c 0) r.1 (.c 0) r.2
    else mkCases 3 .sar x y z b
  | .sbb =>
    let r := mkOp [] (.ext 0 1) z (.c 0) (.c 0) b
    mkCases 3 .sbb x y r.1 r.2
  | .borrow 64 => if y = .c 1 ∧ z = .c 0 then mkCases 3 .eqz x (.c 0) (.c 0) b else mkCases 3 (.borrow 64) x y z b
  | .ltu => if y = .c 1 then mkCases 3 .eqz x (.c 0) (.c 0) b else mkCases 3 (.borrow 64) x y (.c 0) b
  | o => mkCases 3 o x y z b

def mStmt (s : Stmt) (i : Nat) (e : SEnv) (b : Bld) : SEnv × Bld :=
  match s with
  | .op o x y z => let r := mkM o (e.atom x) (e.atom y) (e.atom z) b; (e.set i r.1, r.2)
  | s => symStmt false keepCall s i e b

def mBody : List Stmt → Nat → SEnv → Bld → SEnv × Bld
  | [], _, e, b => (e, b)
  | s :: r, i, e, b => let t := mStmt s i e b; mBody r (i + s.width) t.1 t.2

def mFn (g : Fn) (args : List SV) (b : Bld) : List SV × Bld :=
  bif wfBody g.nIn g.body then
    let t := mBody g.body g.nIn (SEnv.setAll .nil 0 g.nIn args) b
    (g.outs.map t.1.atom, t.2)
  else ([], b)

/-- The two functions have the same normal form. -/
def sameM (f g : Fn) : Bool :=
  let args := (idArgs f.nIn).map ofSlices
  let r := mFn f args (Bld.init f.nIn)
  let s := mFn g args r.2
  match toAtoms r.1 s.2 with
  | none => false
  | some (x, b) =>
    match toAtoms s.1 b with
    | none => false
    | some (y, b) =>
      finish b && Nat.beq f.nIn g.nIn && Nat.beq x.length f.outs.length && Nat.beq y.length g.outs.length && x == y

end NistP.Entries
