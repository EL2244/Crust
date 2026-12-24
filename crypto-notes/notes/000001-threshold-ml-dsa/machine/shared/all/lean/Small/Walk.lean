import Small.Norm
import Small.Info
/-! The check of a function: its intermediate code against the operations decoded from its bytes. Hints (digits of 16 bits) say how
many moves come before each node, and which variables and locations agree where paths join. The result also says how the leakage of
the machine follows from the events of the intermediate code. -/
namespace Small
open Threshold Threshold.Processor
open Ir

/-- Address of the binary, frame pointer, sp in the body, the return address, what follows an exit, and the leakage of callees (from
what follows an exit of the caller, frame pointer, sp at entry and return address). -/
structure Site where
  (base fp sp ra : Nat)
  ex : Tr
  callee : Nat → Tr → Nat → Nat → Nat → K Unit
abbrev Frag := Site → K Unit
def Frag.nil : Frag := fun _ => pure ()
def Frag.seq (a b : Frag) : Frag := fun s => do a s; b s
def Frag.step (pc : Nat) (offs : List Nat) : Frag := fun s => K.put ((s.base + pc) :: offs.map (s.fp + ·))
/-- A conditional jump shows whether it is taken. -/
def Frag.jump (pc : Nat) (taken : Bool) : Frag := fun s => K.put [s.base + pc, taken.toNat]
/-- Operations from pc on; with take, the last one shows the words of the next event. -/
def Frag.steps (take : Bool) : Nat → List (Mop × Nat) → List (List Nat) → Frag
  | pc, _ :: _, [o] => fun s => do
    let ws ← (if take then K.get else pure [])
    K.put ((s.base + pc) :: o.map (s.fp + ·) ++ ws)
  | pc, (_, n) :: l, o :: os => (Frag.step pc o).seq (Frag.steps take (pc + n) l os)
  | _, _, _ => .nil

/-- E: the numbers, none in code that is not reached; L: the operations from pc on, with their lengths; H: hints. -/
structure Pos where
  E : Option Num
  pc : Nat
  L : List (Mop × Nat)
  H : Nat
/-- New position, leakage, and a bound on the number of steps. -/
abbrev Step := Option (Pos × Frag × Nat)
def Pos.hint {α : Type} (p : Pos) (k : Nat → Pos → α) : α :=
  force (Nat.mod p.H 65536) fun h => force (Nat.shiftRight p.H 16) fun r => k h { p with H := r }
def target (pc off : Nat) : Nat := (pc + off) % 2 ^ 64
def adv (pc : Nat) : Nat → List (Mop × Nat) → Nat × List (Mop × Nat)
  | k + 1, (_, n) :: l => force (pc + n) fun pc => adv pc k l
  | _, l => (pc, l)

variable (F : Fr) (tbl : Nat → Option Info) (me : Info)
def moves : Nat → Num → Nat → List (Mop × Nat) → Option (Num × Nat × List (Mop × Nat) × Frag)
  | 0, E, pc, l => some (E, pc, l, .nil)
  | k + 1, E, pc, (m, n) :: l => force (pc + n) fun pc' => do
    let (E, o) ← E.free F pc' m
    E.now fun E => do
      let (E, q, l, f) ← moves k E pc' l
      pure (E, q, l, (Frag.step pc o).seq f)
  | _, _, _, _ => none
/-- A hint 2 k + b: k moves, then the rest with the bit b. -/
def Pos.pre (p : Pos) (E : Num) (rest : Bool → Num → Pos → Step) : Step :=
  p.hint fun h p => do
    let (E, pc, l, f) ← moves F (h / 2) E p.pc p.L
    let (q, g, c) ← rest (h % 2 == 1) E { p with E := some E, pc := pc, L := l }
    pure (q, f.seq g, h / 2 + c)

/-- Classes: number, variables, locations. -/
abbrev Cls := List (Nat × List Nat × List Nat)
def digits : Nat → Nat → List Nat × Nat
  | 0, h => ([], h)
  | k + 1, h => force (Nat.mod h 65536) fun d => force (Nat.shiftRight h 16) fun r => let t := digits k r; (d :: t.1, t.2)
/-- The number of the first member of a class. -/
def Num.first (E : Num) : List Nat → List Nat → Nat
  | x :: _, _ => fget E.A x
  | _, l :: _ => fget E.B l
  | _, _ => 0
/-- Reads k classes: keep (1: the number stays), count and list of variables, count and list of locations. -/
def classes (E : Num) : Nat → Nat → Nat → Cls × Nat × Nat
  | 0, h, n => ([], h, n)
  | k + 1, h, n =>
    let xs := digits (h >>> 16 % 65536) (h >>> 32)
    let ls := digits (xs.2 % 65536) (xs.2 >>> 16)
    let old := E.first xs.1 ls.1
    force ls.2 fun h' => force (n + 4) fun n' =>
      let t := classes E k h' n'
      ((if h % 65536 = 1 ∧ tagged old then old else n, xs.1, ls.1) :: t.1, t.2)
/-- In E, the members of each class have one known number, the number of the class if this is a tag. -/
def Cls.fit (c : Cls) (E : Num) : Bool := c.all fun (k, xs, ls) =>
  let old := if tagged k then k else E.first xs ls
  old != 0 && xs.all (fget E.A · == old) && ls.all (fget E.B · == old)
def Cls.num (c : Cls) (n : Nat) : Num :=
  c.foldl (fun E (k, xs, ls) => ⟨xs.foldl (fset · · k) E.A, ls.foldl (fset · · k) E.B, n⟩) ⟨0, 0, n⟩
def Pos.classes (p : Pos) (E : Num) : Cls × Nat × Pos :=
  let t := Small.classes E (p.H % 65536) (p.H >>> 16) 4
  (t.1, t.2.2, { p with H := t.2.1 })
/-- Moves at the end of a block, if it is reached. -/
def Pos.tail (p : Pos) : Step := match p.E with
  | some E => p.pre F E fun _ _ p => some (p, .nil, 0)
  | none => some (p, .nil, 0)
/-- At most two operations add want to the frame pointer, modulo 2^64: their number. -/
def shifts (want : Nat) (l : List (Mop × Nat)) : Option Nat :=
  if want % 2 ^ 64 = 0 then some 0 else
  match l with
  | (.lea d ⟨b, none, _, k⟩, _) :: l =>
    if d = F.T.fp ∧ b = d then
      (if k % 2 ^ 64 = want % 2 ^ 64 then some 1 else match l with
        | (.lea d' ⟨b', none, _, k'⟩, _) :: _ => if d' = d ∧ b' = d ∧ (k + k') % 2 ^ 64 = want % 2 ^ 64 then some 2 else none
        | _ => none)
    else none
  | _ => none
def plain (pc : Nat) : Nat → List (Mop × Nat) → Frag
  | k + 1, (_, n) :: l => (Frag.step pc []).seq (plain (pc + n) k l)
  | _, _ => .nil
/-- The end of a function. -/
def leave (p : Pos) : Option (Pos × Frag) :=
  match p.L with
  | (.ret (some sp), n) :: l => if F.T.pushes ∧ sp = F.T.sp then
      some ({ p with E := none, pc := p.pc + n, L := l }, fun s => K.put [s.base + p.pc, s.sp]) else none
  | (.pop sp 16 30, n) :: (.ret none, n') :: l => if !F.T.pushes ∧ sp = F.T.sp then
      some ({ p with E := none, pc := p.pc + n + n', L := l }, fun s => do K.put [s.base + p.pc, s.sp]; K.put [s.base + (p.pc + n)]) else none
  | _ => none
def over (T : Target) : Nat := if T.pushes then 8 else 0

/-- After a load of at most 8 bytes into a vector register, the move of the word to a general register. -/
def carry (i : Ins) (E : Num) (p : Pos) : Step :=
  match i, p.L with
  | .get n d _, (.get 8 e (.reg v), k) :: l =>
    if n ≤ 8 ∧ 32 ≤ v ∧ F.okd e false ∧ E.isReg F v (.var d) then
      (E.setB e (E.reg F v)).now fun E => force (p.pc + k) fun pc => some ({ p with E := some E, pc := pc, L := l }, Frag.step p.pc [], 1)
    else some (p, .nil, 0)
  | _, _ => some (p, .nil, 0)
def insStep (i : Ins) (real : Bool) (E : Num) (p : Pos) : Step :=
  if real then do
    let (E, os) ← E.real F i (p.L.map (·.1))
    guard (E.n < 2 ^ 64)
    E.now fun E => do
      let q := adv p.pc os.length p.L
      let (r, g, c) ← carry F i E { p with E := some E, pc := q.1, L := q.2 }
      pure (r, (Frag.steps i.loud p.pc p.L os).seq g, os.length + c)
  else do
    let d ← i.dst
    (E.setA d (E.fold i)).now fun E => some ({ p with E := some E }, if i.loud then fun _ => do let _ ← K.get else .nil, 0)
/-- The jump over the second block, if there is one: start and operations of this block, leakage, and the end. -/
def skipStep (skips : Bool) (q : Pos) : Option (Nat × List (Mop × Nat) × Frag × Nat) :=
  if skips then (match q.L with
    | (.jump none o, k) :: l => some (q.pc + k, l, Frag.step q.pc [], target (q.pc + k) o)
    | _ => none) else some (q.pc, q.L, Frag.nil, q.pc)
/-- The numbers where the first block (with E) and the second one (at r) join. -/
def join (E : Option Num) (r : Pos) : Option Pos :=
  match E, r.E with
  | some E1, some E2 =>
    let (cl, m, r) := r.classes E1
    if cl.fit E1 ∧ cl.fit E2 then (cl.num m).now fun E => some { r with E := some E } else none
  | E1, E2 => some { r with E := E1.or E2 }
def iteFrag (pc n : Nat) (o : List Nat) (f g : Frag) : Frag := fun t => do
  let v ← K.get
  Frag.step pc o t; Frag.jump (pc + n) (v != [1]) t
  if v = [1] then f t else g t
def iteStep (c : Cond) (a b : Opd) (x y : Pos → Step) (skips : Bool) (E : Num) (p : Pos) : Step :=
  match p.L with
  | (.cmp u s, n) :: (.jump (some c') off, n') :: l => do
    guard ((E.isCmp F u s c a b).map (·.neg) = some c')
    let (q, f, cx) ← x { p with pc := p.pc + n + n', L := l }
    let (q, f', cx') ← q.tail F
    let (els, L, f'', stop) ← skipStep skips q
    guard (target (p.pc + n + n') off = els)
    let (r, g, cy) ← y ⟨some E, els, L, q.H⟩
    let (r, g', cy') ← r.tail F
    guard (q.E.isNone ∨ r.pc = stop)
    pure (← join q.E r, iteFrag p.pc n (E.offs F s) (f.seq (f'.seq f'')) (g.seq g'), 3 + cx + cx' + cy + cy')
  | _ => none
def roundFrag (f : Frag) (pc n : Nat) (o : List Nat) (more : Bool) : Frag := f.seq ((Frag.step pc o).seq (Frag.jump (pc + n) more))
def loopFrag (f : Bool → Frag) : Frag := fun t => do
  let v ← K.get
  K.rep (fun j => f (j + 1 < v.headD 0) t) (v.headD 0) 0
def loopStep (i : Nat) (hi : Opd) (body : Pos → Step) (_ : Bool) (E : Num) (p : Pos) : Step :=
  let (cl, m, p) := p.classes E
  if cl.fit E then (cl.num m).now fun E0 => do
    let (q, f, c) ← body { p with E := some E0 }
    let (q, f', c') ← q.tail F
    let E1 ← q.E
    match q.L with
    | (.cmp u s, n) :: (.jump (some k) off, n') :: l =>
      guard (E1.isCmp F u s .lt (.var i) hi = some k ∧ target (q.pc + n + n') off = p.pc ∧ cl.fit E1)
      pure ({ q with pc := q.pc + n + n', L := l }, loopFrag (roundFrag (f.seq f') q.pc n (E1.offs F s)), 2 ^ 64 * (c + c' + 2))
    | _ => none
  else none
def zeroStep (off len : Nat) (_ : Bool) (E : Num) (p : Pos) : Step :=
  match p.L with
  | (.put k ⟨u, none, _, 0⟩ z, n1) :: (.lea u1 ⟨u2, none, _, k'⟩, n2) :: (.cmp u3 (.reg v), n3) :: (.jump (some .lt) o, n4) :: l =>
    if F.gap ≤ off ∧ off + len ≤ F.frame ∧ 0 < k ∧ k' = k ∧ 0 < len ∧ len % k = 0 ∧ u1 = u ∧ u2 = u ∧ u3 = u ∧ F.okd u false ∧
        E.reg F u = 4 * off + 2 ∧ E.reg F v = 4 * (off + len) + 2 ∧ E.reg F z = 1 ∧ target (p.pc + n1 + n2 + n3 + n4) o = p.pc then
      some ({ p with E := some (E.setB u 0), pc := p.pc + n1 + n2 + n3 + n4, L := l }, fun t => K.rep (fun j => do
        Frag.step p.pc [off + k * j] t; Frag.step (p.pc + n1) [] t; Frag.step (p.pc + n1 + n2) [] t
        Frag.jump (p.pc + n1 + n2 + n3) (j + 1 < len / k) t) (len / k) 0, 4 * len)
    else none
  | _ => none
def callFrag (f pc n : Nat) : Frag := fun t => do
  K.put ((t.base + pc) :: if F.T.pushes then [t.sp - 8, t.base + (pc + n)] else [])
  t.callee f t.ex (t.fp + F.frame) (t.sp - over F.T) (t.base + (pc + n))
def Num.clear (E : Num) : Num := { E with B := Nat.shiftLeft (Nat.shiftRight E.B (72 * 96)) (72 * 96) }
def Num.after (E : Num) : Option Nat → Num | some d => E.clear.new d 0 | none => E.clear
def callStep (f : Nat) (args : List Opd) (dst : Option Nat) (_ : Bool) (E : Num) (p : Pos) : Step := do
  let g ← tbl f
  guard (args.length ≤ 32 ∧ (dst.isSome → g.res) ∧ args.zipIdx.all (fun (o, j) => same (fget E.B (64 + j)) (E.opd o)) ∧ E.n < 2 ^ 64 ∧
    F.frame + g.room ≤ me.room ∧ over F.T + g.deep + (16 - 2 * over F.T) ≤ me.deep)
  let k ← shifts F F.frame p.L
  let r := adv p.pc k p.L
  match r.2 with
  | (.call sp (.imm off), n) :: l =>
    let k' ← shifts F (2 ^ 64 - F.frame) l
    let q := adv (r.1 + n) k' l
    guard (sp = (if F.T.pushes then some F.T.sp else none) ∧ target (r.1 + n) off = g.at_ ∧ g.at_ < 2 ^ 32)
    (E.after dst).now fun E =>
      some ({ p with E := some E, pc := q.1, L := q.2 }, (plain p.pc k p.L).seq ((callFrag F f r.1 n).seq (plain (r.1 + n) k' l)), g.cost + 5)
  | _ => none
def exitStep (_ : Bool) (_ : Num) (p : Pos) : Step := do
  let (q, f) ← leave F p
  pure (q, fun t _ => f t fun _ => t.ex, 2)
/-- Code that is not reached has no operations. -/
def Pos.live (p : Pos) (rest : Bool → Num → Pos → Step) : Step :=
  match p.E with
  | none => some (p, .nil, 0)
  | some E => p.pre F E rest

def walk : Code → Pos → Step
  | .skip, p => some (p, .nil, 0)
  | .seq a b, p => do
    let (p, f, c) ← walk a p
    let (p, g, d) ← walk b p
    pure (p, f.seq g, c + d)
  | .ins i, p => p.live F (insStep F i)
  | .ite c a b x y, p => p.live F (iteStep F c a b (fun p => walk x p) fun p => walk y p)
  | .loop i hi _ body, p => p.live F (loopStep F i hi fun p => walk body p)
  | .zero off len, p => p.live F (zeroStep F off len)
  | .call f args dst, p => p.live F (callStep F tbl me f args dst)
  | .exit, p => p.live F (exitStep F)

/-- At most n operations of the len bytes w, each with more than span bytes from its start on. -/
def decodes (T : Target) : Nat → Nat → Nat → List (Mop × Nat)
  | 0, _, _ => []
  | n + 1, len, w => if T.span < len then
      force (w % 2 ^ (8 * T.span)) fun v => match T.decode v with
      | some (m, k) => m.norm fun m => force k fun k => force (len - k) fun len => force (w >>> (8 * k)) fun w => (m, k) :: decodes T n len w
      | none => []
    else []
/-- The start of a function at pc. -/
def enterStep (T : Target) (pc : Nat) (L : List (Mop × Nat)) : Option (Nat × List (Mop × Nat) × Frag) :=
  if T.pushes then some (pc, L, Frag.nil) else match L with
    | (.push sp 16 30, n) :: l => if sp = T.sp then some (pc + n, l, fun s => K.put [s.base + pc, s.sp, s.ra]) else none
    | _ => none
/-- The function q in the len bytes w (count operations, and span bytes more) at me.at_: its leakage. -/
def walkFn (T : Target) (q : Fn) (count len w H : Nat) : Option Frag := force (maskOf T) fun mask => do
  let F : Fr := ⟨T, q.gap, q.frame, mask⟩
  let E : Num := q.ps.zipIdx.foldl (fun E (x, j) => ⟨fset E.A x E.n, fset E.B (96 + j) E.n, E.n + 4⟩) ⟨0, 0, 4⟩
  let (pc, L, f) ← enterStep T me.at_ (decodes T count len w)
  guard ((T.pushes ∨ me.at_ % 4 = 0) ∧ q.ps.Nodup ∧ 8 * q.ps.length ≤ q.gap ∧ q.gap ≤ q.frame ∧ q.frame % 8 = 0 ∧ q.frame + 256 ≤ me.room ∧ me.room < 2 ^ 32 ∧ 16 - 2 * over T ≤ me.deep)
  let (p, g, c) ← walk F tbl me q.body ⟨some E, pc, L, H⟩
  let (p, g', c') ← p.tail F
  guard (c + c' + 3 ≤ me.cost)
  match p.E with
  | some E => do guard (E.isReg F 0 q.res); let (_, h) ← leave F p; pure (f.seq (g.seq (g'.seq h)))
  | none => pure (f.seq (g.seq g'))

end Small
