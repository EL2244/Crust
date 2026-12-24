import Small.X64
import Small.A64
/-! Follows secrets through whole calls on the small machine, whose steps are steps of the model (Small.Bridge). No theorem uses it.
Arguments: ARCH IMAGE SPEC ROUNDS, and control to ignore what is revealed; or ARCH IMAGE SPEC walk, for the instructions that the entries reach.
Secret: the coins, and sk in signing, until they are revealed. Loaded: a word that came from memory into a general register or the flags, also after a store.
Output: a line of counts for each call, then place and marks of each instruction that ran (the bits are those of Marks). -/
open Small

namespace Marks
def ran := 1
def secret := 2 -- an operand is secret
def load := 4 -- a plain load of a secret word
def reload := 8 -- the same, at most 1,000 instructions after a general register was stored there
def address := 16 -- a loaded word reaches this address
def jump := 32 -- or this jump
def shown := 64 -- a secret reaches an address, a jump, a count of a shift or a division
def high := 128 -- a secret factor of 64 bits is not below 2^32
def short := 256 -- a load of less than 8 secret bytes into a general register
end Marks

/-- r: bit 0 secret, bit 1 loaded; place 64 is the flags. m: the same for bytes. at: the step of the last store from a general register. -/
structure Taint where
  (r m «at» marks count : Array Nat)
def Taint.reg (t : Taint) (r : Nat) := rd t.r r
def Taint.set (t : Taint) (r v : Nat) : Taint := { t with r := wr t.r r v }
def Taint.bytes (t : Taint) (a n : Nat) : Nat := n.fold (fun k _ v => v ||| rd t.m (a + k)) 0
def Taint.put (t : Taint) (a n v step : Nat) : Taint := n.fold (fun k _ t => { t with m := wr t.m (a + k) v, «at» := wr t.at (a + k) step }) t
def used (v m : Nat) : Nat := (if v % 2 = 1 then Marks.shown else 0) ||| (if v / 2 = 1 then m else 0)
def Taint.adr (t : Taint) (a : Adr) : Nat := t.reg a.base ||| a.index.elim 0 t.reg
/-- Taint and marks of an operand of n bytes. -/
def Taint.src (t : Taint) (s : State) (n : Nat) : Src → Nat × Nat
  | .reg r => (t.reg r, 0) | .imm _ => (0, 0) | .mem a => (t.bytes (a.at s) n ||| 2, used (t.adr a) Marks.address)
def plain (t : Taint) (a v step : Nat) : Nat :=
  if v % 2 = 0 then 0 else Marks.load ||| (if rd t.at a ≠ 0 ∧ step ≤ rd t.at a + 1000 then Marks.reload else 0)
def factor (v x y : Nat) : Nat := if v % 2 = 1 ∧ 2 ^ 32 ≤ x ||| y then Marks.high else 0

/-- The new taint, the taint of the operands, and marks. -/
def flow (t : Taint) (s : State) (step : Nat) : Mop → Taint × Nat × Nat
  | .alu o w d a b =>
    let (y, k) := t.src s (w / 8) b
    let v := if b = .reg a ∧ (o = .xor ∨ o = .sub) then 0 else t.reg a ||| y
    let z := match b with | .reg r => s.reg r | .imm n => n | .mem p => load s.mem (p.at s) 8
    (t.set d v, v, k ||| match o with
      | .shl | .shr | .rol => used y 0 | .div => used v 0 | .mul | .mulh => if w = 64 then factor v (s.reg a) z else 0 | _ => 0)
  | .get n d b =>
    let (y, k) := t.src s n b
    let p := match b with | .mem a => if d < 32 ∧ n ≠ 2 ∧ a.index.isNone then plain t (a.at s) y step else 0 | _ => 0
    let p := p ||| match b with | .mem _ => if d < 32 ∧ n < 8 ∧ y % 2 = 1 then Marks.short else 0 | _ => 0
    (t.set d (if d < 32 then y else match b with | .mem a => t.bytes (a.at s) n | _ => y), y, k ||| p)
  | .put n a r => let v := t.reg r; let k := used (t.adr a) Marks.address; (t.put (a.at s) n v (if r < 32 then step else 0), v, k)
  | .lea d a => let v := t.adr a; (t.set d v, v, 0)
  | .near d _ => (t.set d 0, 0, 0)
  | .cmp a b => let (y, k) := t.src s 8 b; let v := t.reg a ||| y; (t.set 64 v, v, k)
  | .pick _ d a b => let v := (t.src s 8 a).1 ||| (t.src s 8 b).1 ||| t.reg 64; (t.set d v, v, 0)
  | .setb _ d => let v := t.reg 64; (t.set d v, v, 0) -- a movzx of the low byte follows each
  | .mul2 h l b => let v := t.reg l ||| t.reg b; ((t.set h v).set l v, v, factor v (s.reg l) (s.reg b))
  | .div2 h l b => let v := t.reg h ||| t.reg l ||| t.reg b; ((t.set h v).set l v, v, used v 0)
  | .movk d .. => let v := t.reg d; (t, v, 0)
  | .vec o _ d a b => let v := if b = .reg a ∧ (o = .xor ∨ o = .sub) then 0 else t.reg a ||| (t.src s 16 b).1; (t.set d v, v, 0)
  | .dup _ d a => let v := t.reg a; (t.set d v, v, 0)
  | .jump c _ => let k := if c.isSome then used (t.reg 64) Marks.jump else 0; (t, 0, k)
  | .push sp k r => let v := t.reg r; let u := used (t.reg sp) Marks.address; (t.put (s.reg sp - k) (if r < 32 then 8 else 16) v step, v, u)
  | .pop sp _ r => let v := t.bytes (s.reg sp) 8 ||| 2; let k := used (t.reg sp) Marks.address ||| plain t (s.reg sp) v step; (t.set r v, v, k)
  | .call sp b =>
    let k := used (t.src s 8 b).1 Marks.jump ||| (t.src s 8 b).2
    match sp with | some sp => (t.put (s.reg sp - 8) 8 0 0, 0, k) | none => (t.set 30 0, 0, k)
  | .ret sp => let k := used (match sp with | some sp => t.reg sp ||| t.bytes (s.reg sp) 8 | none => t.reg 30) 0; (t, 0, k)

/-- Mop.run, but a call is run without the memory, which would else be copied. -/
@[noinline] def go (R : Rights) (s : State) (m : Mop) : Option State :=
  match m with
  | .call .. =>
    let ⟨r, f, ip, mem, _, _⟩ := s
    match m.run R { r, flag := f, ip, mem := #[] } f with
    | some (t, [a, v]) => some { t with mem := store mem a v 8 }
    | some (t, _) => some { t with mem := mem }
    | none => none
  | m => (m.run R s s.flag).map (·.1)
def product : Mop → Nat | .alu .mul .. | .alu .mulh .. | .mul2 .. => 8 | .vec .mul .. => 9 | _ => 0
def note (t : Taint) (o k p : Nat) : Taint :=
  let c := (List.range 8).foldl (fun c i => if k >>> i % 2 = 1 then wr c i (rd c i + 1) else c) t.count
  { t with marks := wr t.marks o (rd t.marks o ||| k), count := if k / 2 % 2 = 1 ∧ p ≠ 0 then wr c p (rd c p + 1) else c }
/-- Steps until the machine leaves the image, which lies at 0x1000. -/
partial def inner (code : Array (Option (Mop × Nat))) (R : Rights) (s : State) (t : Taint) : Option (State × Taint) :=
  if s.ip < 0x1000 then some (s, t) else
  match code.getD (s.ip - 0x1000) none with
  | none => none
  | some (m, n) =>
    let o := s.ip - 0x1000
    let (t, v, k) := flow t s (rd t.count 0 + 1) m
    let t := note t o (k ||| v % 2 * Marks.secret ||| Marks.ran) (product m)
    match go R { s with ip := s.ip + n } m with | some s => inner code R s t | none => none

/-- One call. The reply, and the marks so far. -/
def call (T : Target) (image : Array Nat) (code : Array (Option (Mop × Nat))) (name : String) (entry work stack : Nat) (ins : List (List Nat))
    (marks : Array Nat) (reveals : Bool) : IO (List Nat × List Nat × Array Nat) := do
  let up (a : Nat) := (a + 63) / 32 * 32
  let io := up (0x1000 + image.size)
  let (arr, top) := ins.foldl (fun (l, a) b => (l ++ [a], up (a + b.length))) ([], up (io + 64 + work))
  let over := if T.pushes then 8 else 0
  let sp := up (top + stack) - over
  let args := io :: (io + 64) :: ((arr.zip ins).flatMap fun (a, b) => [a, b.length])
  let fill (m : Array Nat) (a : Nat) (b : List Nat) := b.zipIdx.foldl (fun m x => wr m (a + x.2) x.1) m
  let words (m : Array Nat) (a : Nat) (b : List Nat) := b.zipIdx.foldl (fun m x => store m (a + 8 * x.2) x.1 8) m
  let zero := Array.replicate (sp + 256) 0
  let m := words (words (fill zero 0x1000 image.toList) io [0, 0x110, 0x120]) (sp + over) (args.drop T.args.length)
  let m := (arr.zip ins).foldl (fun m x => fill m x.1 x.2) (if T.pushes then store m sp 0x200 8 else m)
  let r := (T.args.zip args).foldl (fun r x => wr r x.1 x.2) (wr (wr (.replicate 64 0) T.sp sp) 30 0x200)
  let R : Rights := ⟨[(0x1000, sp + 256)], [(io + 64, work)], (sp - stack, stack + over)⟩
  let mut t : Taint := ⟨.replicate 65 0, zero, zero, marks, .replicate 10 0⟩
  if name ≠ "verify" then for k in [2, 3] do t := t.put arr[k]! ins[k]!.length 1 0
  let mut s : State := { r, flag := none, ip := 0x1000 + entry, mem := m }
  let mut out := ([], [])
  repeat
    let some (s', t') := inner code R s t | throw (IO.userError s!"{name} is stuck")
    if s'.ip = 0x200 then
      IO.println s!"call {name} {" ".intercalate (t'.count.toList.map toString)}"
      return (out.1, out.2, t'.marks)
    let x (j : Nat) := s'.reg T.args[j]!
    let (a, n) := (x 1, x 2)
    if s'.ip = 0x120 then out := ((s'.mem.extract a (a + n)).toList, (s'.mem.extract (x 3) (x 3 + x 4)).toList)
    t := if s'.ip = 0x110 ∧ reveals then n.fold (fun k _ t => { t with m := wr t.m (a + k) 0 }) t' else t'
    let some s'' := go R s' (.ret (if T.pushes then some T.sp else none)) | throw (IO.userError "no return")
    s := s''
  return default

/-- Lines: place and length, or refused. -/
def walk (code : Array (Option (Mop × Nat))) (entries : List Nat) : IO Unit := do
  let mut todo := entries
  let mut seen := Array.replicate code.size false
  while !todo.isEmpty do
    let a := todo.head!
    todo := todo.tail
    if seen.getD a false then continue
    let some (o, n) := code.getD a none | throw (IO.userError s!"refused {a}")
    seen := seen.set! a true
    IO.println s!"{a} {n}"
    let to (off : Nat) := (a + n + off) % 2 ^ 64
    todo := match o with
      | .jump none off => to off :: todo
      | .jump (some _) off | .call _ (.imm off) => to off :: (a + n) :: todo
      | .ret _ => todo
      | _ => (a + n) :: todo

def main (a : List String) : IO Unit := do
  let T := if a[0]! = "a64" then A64.target else X64.target
  let image := (← IO.FS.readBinFile a[1]!).data.map (·.toNat)
  let spec := (← IO.FS.lines a[2]!).toList.map (·.splitOn " ")
  let code := (Array.range image.size).map fun k => T.decode (load image k T.span)
  if a[3]! = "walk" then return ← walk code ((spec.filter (·.head! == "entry")).map (·[2]!.toNat!))
  let marks ← IO.mkRef (Array.replicate image.size 0)
  let run (name : String) (inp msg priv coins : List Nat) : IO (List Nat × List Nat) := do
    let e := (spec.find? (·.take 2 == ["entry", name])).getD []
    let (p, q, m) ← call T image code name e[2]!.toNat! e[3]!.toNat! spec[0]![1]!.toNat! [inp, msg, priv, coins] (← marks.swap #[]) (a.length < 5)
    marks.set m; return (p, q)
  for k in [0:a[3]!.toNat!] do
    let noise (n j : Nat) := (List.range n).map fun i => ((i + 1000 * j + 77777 * k + 1) ^ 2 * 2654435761) >>> 17 % 256
    let (pk, sk) ← run "keygen" [] [] [] (noise 32 0)
    let msg := noise (300 * k + 2) 1
    for e in ["sign", "quick"] do
      let (σ, _) ← run e [] msg sk (noise 32 2)
      discard <| run (e ++ "_mu") [] (noise 64 3) sk (noise 32 4)
      if (← run "verify" pk msg σ []).1 ≠ [1] then throw (IO.userError "a signature is refused")
      for j in [0, 100, σ.length - 20, σ.length - 1] do discard <| run "verify" pk msg (σ.set j (255 - σ[j]!)) []
      if k = 0 then for (f, m, s) in [(e, msg, []), (e ++ "_mu", [], sk), ("verify", msg, [])] do discard <| run f [] m s (noise 32 5)
  for (v, o) in (← marks.get).zipIdx do if v ≠ 0 then IO.println s!"at {o} {v}"
