import Small.ToolState
import Small.ArmEnc
/-! Tool: operations for single instructions. No theorem uses it. -/
namespace Small.Tool
open Threshold Threshold.Processor
open Ir

/-- As Num.fold, on the values of the allocator. -/
def foldOf (p : Path) : Ins → Nat
  | .mov _ a => p.opd a
  | .tab _ off => 4 * off + 3
  | .lea _ r =>
    let k := r.base.elim 2 p.var
    if r.index = none ∧ r.disp = 0 then k else if r.index = none ∧ isTag k then k + 4 * r.disp else 0
  | .alu op w _ a b =>
    let (j, k) := (p.opd a, p.opd b)
    if j % 4 = 1 ∧ k % 4 = 1 then 4 * (op.eval w (j / 4 % 2 ^ w) (k / 4 % 2 ^ w) % 2 ^ 64) + 1 else 0
  | .low n _ a => let k := p.var a; if k % 4 = 1 then 4 * (k / 4 % 2 ^ (8 * n)) + 1 else 0
  | _ => 0
/-- x86-64: the constant as an immediate of 32 bits, extended by its sign. -/
def imm32 (w c : Nat) : Option Nat :=
  let c := c % 2 ^ w
  if c < 2 ^ 31 then some c else if 2 ^ w - 2 ^ 31 ≤ c then some (c + 2 ^ 64 - 2 ^ w) else none
/-- The constant v may stand as the second operand. -/
def asImm (T : Tgt) (op : Alu) (w v : Nat) : Option Nat :=
  if v % 4 != 1 then none else
  let c := v / 4
  match op with
  | .shl | .shr | .rol => if T.x86 || c % w != 0 then some (c % w) else none
  | .div | .mulh => none
  | .mul => if T.x86 then imm32 w c else none
  | .add | .sub => if T.x86 then imm32 w c else if c < 4096 || (c % 4096 == 0 && c < 2 ^ 24) then some c else none
  | _ => if T.x86 then imm32 w c else if op == .xor && c % 2 ^ w == 2 ^ w - 1 then some (2 ^ 64 - 1)
    else if (A64.enc (.alu op w 0 0 (.imm (c % 2 ^ w)))).isSome then some (c % 2 ^ w) else none
def asCmp (T : Tgt) (v : Nat) : Option Nat :=
  if v % 4 != 1 then none else if T.x86 then imm32 64 (v / 4) else if v / 4 < 4096 then some (v / 4) else none
/-- Num.real takes a sum against lea in both orders. -/
def leaSwaps : Bool := true
def both (u : Uses) (vs : List Nat) : Uses := vs.foldl (fun u v => u.insert v 0) u
/-- A second operand: register, word of the frame, or immediate. -/
def second (v : Nat) (imm : Option Nat) (u : Uses) (locked : List Nat) : M Src := do
  let T ← read
  let p ← path
  if let some c := imm then return .imm c
  if let some r := p.regOf T.gprs v then return .reg r
  if T.x86 && !isTag v && (← direct v) then
    if let some l := p.slotOf v then
      let free := T.gprs.any fun q => !locked.contains q && p.R[q]! == 0
      if !(free && u.contains v) then return .mem (← adrOf l)
  pure (.reg (← inReg v u locked))
def srcRegs : Src → List Nat | .reg r => [r] | _ => []
/-- A register that holds v and may be written. -/
def writable (v : Nat) (u keep : Uses) (locked : List Nat) (want : Option Nat) (wide : Bool := false) : M Nat := do
  let T ← read
  let p ← path
  let cands := if wide then T.vecs else T.gprs
  let held := cands.filter fun r => p.R[r]! == v && !locked.contains r
  let hoisted := (← get).hoisted.contains v
  if let some r := (held.find? (some · == want)).or held[0]? then
    if (!u.contains v && !hoisted) || held.size > 1 then return r
    if !isTag v && !wide && (p.slotOf v).isSome && !(cands.any fun q => !locked.contains q && p.R[q]! == 0) then return r
  let r ← take cands keep (held.toList ++ locked) want
  copyTo r v keep (r :: locked)
  pure r
/-- The address of r, with its registers. -/
def address (r : Ref) (n : Nat) (u : Uses) (locked : List Nat) : M (Adr × List Nat) := do
  let T ← read
  let p ← path
  let k := r.base.elim 2 p.var
  let i := r.index.elim 1 p.var
  let (ix, d) := if i % 4 == 1 then (none, r.disp + (i / 4) <<< r.shift) else (some i, r.disp)
  let keep := both u (k :: ix.toList)
  let near (base : Nat) : Bool := if T.x86 then base < 2 ^ 31 else if ix.isSome then base == 0
    else if n == 0 then base < 4096 || (base % 4096 == 0 && base < 2 ^ 24) else base % n == 0 && base < 4096 * n
  let (b, d) ← if k % 4 == 2 && near (k / 4 + d) then pure (T.fp, k / 4 + d)
    else if isTag k then
      match T.gprs.find? fun q => let j := p.R[q]!; j % 4 == k % 4 && j ≤ k + 4 * d && (j == k + 4 * d || near ((k + 4 * d - j) / 4)) with
      | some q => pure (q, (k + 4 * d - p.R[q]!) / 4)
      | none => if near d then pure (← inReg k keep locked, d) else pure (← inReg (k + 4 * d) keep locked, 0)
    else pure (← inReg k keep locked, d)
  match ix with
  | none => if near d then pure (⟨b, none, 0, d⟩, [b]) else do
      let q ← inReg (4 * d + 1) keep (b :: locked); pure (⟨b, some q, 0, 0⟩, [b, q])
  | some i => do let q ← inReg i keep (b :: locked); pure (⟨b, some q, r.shift, d⟩, [b, q])
/-- The comparison of a with b: the operation, and the condition on the flags. -/
def compare (c : Cond) (a b : Nat) (u : Uses) (locked : List Nat := []) : M (Mop × Cond × List Nat) := do
  let T ← read
  let p ← path
  let swap := (asCmp T a).isSome && (asCmp T b).isNone || ((p.regOf T.gprs a).isNone && (asCmp T b).isNone && (p.regOf T.gprs b).isSome)
  let (a, b, c) := if swap then (b, a, c.swap) else (a, b, c)
  let keep := both u [a, b]
  let r ← inReg a keep locked
  let s ← second b (asCmp T b) (both u [a]) (r :: locked)
  pure (.cmp r s, c, r :: srcRegs s)
def define (d r : Nat) (wide : Bool := false) : M Unit := do let v ← fresh wide; setLoc r v; setVar d v
def real (l : List Mop) : M Unit := do node true; for m in l do emit (.op m)

def instr (i : Ins) (out : Live) (to : Option Nat) : M Unit := do
  let T ← read
  let p ← path
  let u := p.uses out (writes i)
  let pref := (← get).pref
  let want := to.bind fun x => (pref[x]?).filter (· < 64)
  let k := foldOf p i
  if k != 0 then do node false; setVar ((writes i).getD 0) k; return
  modify fun s => { s with hold := (reads i).map p.var }
  match i with
  | .alu op w d a b =>
    let (va, vb) := (p.opd a, p.opd b)
    let canSwap := commutes op && !loud w op && (T.x86 || leaSwaps || !(op == .add && w == 64))
    let inR (v : Nat) := (p.regOf T.gprs v).isSome
    let swap := canSwap && ((asImm T op w va).isSome || (T.x86 && (asImm T op w vb).isNone && inR vb && !u.contains vb && (u.contains va || !inR va)))
    let (va, vb) := if swap then (vb, va) else (va, vb)
    let keep := both u [va, vb]
    let imm := asImm T op w vb
    if !T.x86 then
      let ra ← inReg va keep []
      let s ← second vb imm keep [ra]
      let e ← take T.gprs u [] want
      match op, w, s with
      | .add, 64, .imm c => real [.lea e ⟨ra, none, 0, c⟩]
      | .add, 64, .reg q => real [.lea e ⟨ra, some q, 0, 0⟩]
      | .sub, 64, .imm c => real [.lea e ⟨ra, none, 0, (2 ^ 64 - c) % 2 ^ 64⟩]
      | _, _, _ => real [.alu op w e ra s]
      define d e
    else if op == .mulh || op == .div then
      let rb ← match (T.gprs.filter fun q => q != 0 && q != 2 && p.R[q]! == vb)[0]? with
        | some q => pure q
        | none => do let q ← take T.gprs keep [0, 2]; copyTo q vb keep [0, 2, q]; pure q
      clear 2 keep [0, 2, rb]
      if (← path).R[0]! != va then do clear 0 keep [0, 2, rb]; copyTo 0 va keep [0, 2, rb]
      if u.contains va then do
        clear 0 u [0, 2, rb]; setLoc 0 va
      if op == .div then remat 2 1
      real [if op == .div then .div2 2 0 rb else .mul2 2 0 rb]
      setLoc 0 0; setLoc 2 0
      define d (if op == .div then 0 else 2)
    else if (op == .shl || op == .shr || op == .rol) && imm.isNone then
      if p.R[1]! != vb then do clear 1 keep [1]; copyTo 1 vb keep [1]
      let e ← writable va u keep [1] want
      real [.alu op w e e (.reg 1)]
      define d e
    else if op == .mul && imm.isSome then
      let ra ← inReg va keep []
      let e ← take T.gprs u [] (want.or (if u.contains va then none else some ra))
      real [.alu op w e ra (.imm imm.get!)]
      define d e
    else if op == .add && w == 64 && (leaSwaps || !swap) && u.contains va && inR va && (imm.isSome || inR vb) then
      let ra ← inReg va keep []
      let s ← second vb imm keep [ra]
      let e ← take T.gprs u (ra :: (if u.contains vb then srcRegs s else [])) want
      real [.lea e (match s with | .reg q => ⟨ra, some q, 0, 0⟩ | .imm c => ⟨ra, none, 0, c⟩ | _ => ⟨ra, none, 0, 0⟩)]
      define d e
    else
      let lock := if imm.isSome || va == vb then [] else (p.regOf T.gprs vb).toList
      let e ← writable va u keep lock want
      let s ← if va == vb then pure (.reg e) else second vb imm u [e]
      real [.alu op w e e s]
      define d e
  | .low n d a =>
    let va := p.var a
    let s ← second va none u []
    let e ← take T.gprs u [] (want.or (if u.contains va then none else (srcRegs s).head?))
    real [.get n e s]
    define d e
  | .set c d a b =>
    let (m, c, _) ← compare c (p.opd a) (p.opd b) u
    let e ← take T.gprs u [] want
    real (if T.x86 then [m, .setb c e, .get 1 e (.reg e)] else [m, .pick c e (.imm 1) (.imm 0)])
    define d e
  | .sel d c a b =>
    let (vc, va, vb) := (p.var c, p.opd a, p.opd b)
    let keep := both u [vc, va, vb]
    let rc ← inReg vc keep []
    if T.x86 then
      let flip := u.contains vb && !u.contains va
      let (x, y) := if flip then (vb, va) else (va, vb)
      let rx ← inReg x keep [rc]
      let e ← writable y u keep [rc, rx] want
      real [.cmp rc (.imm 0), .pick (if flip then .eq else .ne) e (.reg rx) (.reg e)]
      define d e
    else
      let ra ← inReg va keep [rc]
      let rb ← inReg vb keep [rc, ra]
      let e ← take T.gprs u [] want
      real [.cmp rc (.imm 0), .pick .ne e (.reg ra) (.reg rb)]
      define d e
  | .lea d r =>
    let (a, _) ← address r 0 u []
    let e ← take T.gprs u [] want
    real [.lea e a]
    define d e
  | .get n d r =>
    let (a, _) ← address r n u []
    let e ← take (if n == 16 then T.vecs else T.gprs) u [] want
    -- words on x86-64, and on AArch64 data of less than 8 bytes, are loaded through a vector register, tables apart
    let steers := (← get).after.contains d
    let via := (if T.x86 then n == 8 else n < 8 && !steers) && r.base.elim 2 p.var % 4 != 3
    real (if via then [.get n (ferry T.x86) (.mem a), .get 8 e (.reg (ferry T.x86))] else [.get n e (.mem a)])
    define d e (n == 16)
  | .put n r o =>
    let v := p.opd o
    let x ← inReg v (both u ((refVars r).map p.var)) [] (n == 16)
    let (a, _) ← address r n (both u [v]) [x]
    real [.put n a x]
  | .vec op w d a b =>
    let (va, vb) := (p.var a, p.opd b)
    let swap := T.x86 && commutes op && (match b with | .var _ => u.contains va && !u.contains vb | _ => false)
    let (va, vb) := if swap then (vb, va) else (va, vb)
    let keep := both u [va, vb]
    let s ← match b with
      | .lit k => pure (Src.imm k)
      | .var _ => do pure (.reg (← inReg vb keep [] true))
    if T.x86 then
      let e ← writable va u keep (if va == vb then [] else srcRegs s) want true
      real [.vec op w e e (if va == vb then .reg e else s)]
      define d e true
    else
      let ra ← inReg va keep (srcRegs s) true
      let e ← take T.vecs u [] want
      real [.vec op w e ra s]
      define d e true
  | .dup w d a =>
    let va := p.var a
    if T.x86 then
      let e ← take T.vecs u [] want
      copyTo e va (both u [va])
      real [.dup w e e]
      define d e true
    else
      let ra ← inReg va u []
      let e ← take T.vecs u [] want
      real [.dup w e ra]
      define d e true
  | _ => throw "a move of an unknown value"

end Small.Tool
