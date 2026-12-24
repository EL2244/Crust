import NistP.Small.Check.Early
import NistP.Small.Check.Plan
import NistP.Spec.Params
import NistP.Cert.Inv.NeonDefs
/-! # INVERT in machine_x86_64.S: its job, and the table of its parts -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word NistP.Small.Inv

/-- The unit for the instruction w, whose modulus has the 40 words m. -/
def invertJob (p : Program) (w : Nat) (m : List Nat) : Job :=
  let nD := p.data.length
  let i := decode w
  let d := i.d % 2048
  { entry := (p.labels.lookup "Lu_invert").getD 0
    regions := [⟨nD, 0, 8, false⟩, ⟨nD + 1, 8 * i.b, 8 * i.b + 320, false⟩, ⟨nD + 1, 8 * i.a, 8 * i.a + 80, false⟩,
      ⟨nD + 1, 8 * slot 21, 8 * slot 22, true⟩, ⟨nD + 1, 2432, 3368, true⟩, ⟨nD + 1, 8 * d, 8 * d + 72, true⟩]
    aligns := []
    pre := [(.reg 4, .ptr nD 0), (.reg Loc.mxcsr, .c 0x1fbf), (.reg 15, .inp 11), (.reg 14, .ptr (nD + 1) 0), (.reg 6, .ptr (nD + 1) (.ofNat 64 (8 * i.a))), (.reg 2, .ptr (nD + 1) (.ofNat 64 (8 * i.b))),
      (.reg 1, .c (.ofNat 64 i.n)), (.reg 11, .c (.ofNat 64 w)), (.cell nD 0, .inp 10)] ++
      m.zipIdx.map (fun e => (.cell (nD + 1) (i.b + e.2), .c (.ofNat 64 e.1))) ++ (List.range 10).map (fun k => (.cell (nD + 1) (i.a + k), .inp k)) ++ (List.range 3).map fun k => (.cell (nD + 1) (418 + k), .inp (12 + k))      -- read, not used
    nArg := 10, pub := if i.n / 16 = 0 then [] else List.range 10, outs := (List.range 9).map fun k => .cell (nD + 1) (d + k), steps := 0, uses := [] }

def halves (l : List W) : List W := l.flatMap fun x => [x &&& 0x3fffffff, x.sshiftRight 30]
def first30 (m : Nat) : List W := halves (limbsOf 9 m)
def start30 (m scale : Nat) : List W := halves ((limbsOf 9 (64 * scale % m)).map fun x => x + x)

/-! The state: f, g, d, e in 18 limbs each, the waiting matrix u, v, q, r, the counter, the low words of f and g, the word for the test. -/

def startFn (m scale : Nat) : Fn :=
  ⟨9, [.app 5 (nodes 0 9) 18], (first30 m).map .c ++ nodes 9 18 ++ (.replicate 18 (k 0) ++ (start30 m scale).map .c) ++
    [k (2 ^ 27), k 0, k 0, k (2 ^ 27), k 0, .c ((first30 m).headD 0), .n 9, k 0]⟩
/-- From the low words, the counter and two limbs each of f and g. -/
def groupFn : Fn := ⟨7, [.app 0 [.n 0, .n 1] 4, .app 16 [.n 7, .n 8, .n 2] 3, .app 2 ([.n 11, .n 12, .n 9, .n 10] ++ nodes 3 4) 6], nodes 14 4 ++ [.n 13, .n 18, .n 19]⟩
/-- The number of the top limb; those above it stay zero. -/
def topOf (m : Nat) : Nat := if m < 2 ^ 400 then 13 else 17
def orFn (n : Nat) : Fn := ⟨19, o .or (.n 0) (.n 1) :: (List.range n).map (fun i => o .or (.n (19 + i)) (.n (2 + i))), [.n (19 + n)]⟩
def passFn (md : Nat) : Fn :=
  ⟨80, (List.range 4).map (fun i => o .shl (.n (72 + i)) (k 3)) ++
    [.app 4 ([.n 80, .n 81] ++ nodes 0 18 ++ nodes 18 18) 19, .app 4 ([.n 83, .n 82] ++ nodes 18 18 ++ nodes 0 18) 19,
     .app md ([.n 80, .n 81] ++ nodes 36 18 ++ nodes 54 18) 20, .app md ([.n 83, .n 82] ++ nodes 54 18 ++ nodes 36 18) 20,
     .app 15 (.n 121 :: nodes 103 18) 1, .app 17 [.n 77, .n 78, .n 76, .n 84, .n 85, .n 103, .n 104] 7],
   nodes 84 18 ++ nodes 103 18 ++ (nodes 122 18 ++ nodes 142 18) ++ (nodes 163 7 ++ [.n 162])⟩
def tailFn (last reduce : Nat) : Fn :=
  ⟨80, [.app 3 [.n 0] 1, o .shl (.n 80) (k 3), .app last ([.n 81, k 0] ++ nodes 36 18 ++ nodes 54 18) 20, .app 6 (nodes 82 18) 9, .app reduce (nodes 102 9) 9], nodes 111 9⟩
def thenFn (f g n a b : Nat) : Fn := ⟨n, [.app f (nodes 0 n) a, .app g (nodes n a) b], nodes (n + a) b⟩
/-- f on a state without the word for the test, which it does not read, and back. -/
def lessFn (f : Nat) : Fn := ⟨79, [.app f (nodes 0 79 ++ [k 1]) 80], nodes 79 80⟩
def moreFn (f : Nat) : Fn := ⟨80, [.app f (nodes 0 79) 80], nodes 80 80⟩
def testFn : Fn := ⟨80, [.app 8 [.n 79] 1, o .eqz (.n 80) (k 0)], [.n 81]⟩

/-- Parts cut out of the code: 0 first, 1 step, 2 last, 3 sign, 4 exact, 5 enter, 6 leave, 8 test, 9 modP, 10 modN, 11 reduceP, 12 reduceN, 13 endP, 14 endN.
Then 15 or, 16 steps, 17 group, 18 the test on a state, 19 to 22 the passes, and for p from 23 and for n from 30: start, pass, passes, tail, over, the rest, inverse. -/
def invTable (leaves : Table) (R p q scale : Nat) : Table :=
  let one (b m s f rd la : Nat) := [startFn m s, moreFn f, repeatFn (b + 1) 80 R, tailFn la rd, thenFn (b + 1) (b + 3) 80 80 9, thenFn (b + 2) (b + 3) 80 80 9, thenFn b (b + 5) 9 80 9]
  leaves ++ ([orFn (topOf p), repeatFn 1 3 27, groupFn, testFn, passFn 9, lessFn 19, passFn 10, lessFn 21] ++ one 23 p 1 20 11 13 ++ one 30 q scale 22 12 14).map some

def cutTwo (n : Nat) : List Word.Arg := [⟨.n 0, 0, 32⟩] :: [⟨.n 1, 0, 32⟩] :: (List.range n).map fun i => whole (.n (i + 2))
/-- Only the low halves of the first two arguments count. -/
def halvesOk (f : Fn) : Bool := (normAt false .nil 0 f 38 (cutTwo 36)).any (sameFn .nil 0 · f)

def groups (w : Nat) : Nat := (9 * ((decode w).d / 2048) + 7) / 4

def modulus (consts : List Nat) (w : Nat) : Nat := ((consts.drop (decode w).b).take 9).foldr (· + 2 ^ 64 * ·) 0
abbrev ids (b : Nat) : Ids := ⟨80, 0, b, b + 1, b + 3, b + 4, 7, 18, true⟩

/-- An instruction INVERT with its constants, and a contract -/
abbrev Inverts := (List Nat × Nat) × Contract

def Inverts.ready (x : Inverts) : Ready :=
  ⟨x.2, 10, 9, [{ name := "inverse", ins := [.const (modulus x.1.1 x.1.2), .data 0 (List.range 9)], outs := [.data 0 (List.range 9) 0] }]⟩

def groupEnd (p : Program) : Nat := let i := (p.labels.lookup "Lu_invert_group").getD 0; i + (p.code.drop i).findIdx (·.mn == .s .dec)

/-- One pass for the modulus m. -/
def groupJob (p : Program) (m : Nat) : Job :=
  let B := p.data.length
  let all (r : Nat) (v : List Nat) := v.zipIdx.map fun e => (Place.reg (Loc.v r e.2), Val.c (.ofNat 64 e.1))
  let state : List Place := (List.range 4).flatMap (fun l => (List.range 18).map fun i => .cell B (308 + 4 * i + l)) ++ [0, 3, 1, 2, 12, 8, 9].map .reg
  { entry := (p.labels.lookup "Lu_invert_group").getD 0, regions := [⟨B, 2432, 3368, true⟩], aligns := []
    pre := [(.reg Loc.mxcsr, .c 0x1fbf), (.reg 14, .ptr B 0), (.reg 13, .c (.ofNat 64 (8 * topOf m + 8)))] ++ all 11 (.replicate 2 (2 ^ 62 - 2 ^ 32)) ++ all 12 [0, 0] ++ all 13 (.replicate 2 (Cert.Inv.Neon.negInv m 64)) ++
      all 14 (.replicate 2 (2 ^ 32)) ++ all 15 (.replicate 2 (2 ^ 30 - 1)) ++ (first30 m).zipIdx.map (fun e => (.cell B (400 + e.2), .c e.1)) ++
      (state ++ (List.range 3).map fun k => Place.cell B (418 + k)).zipIdx.map fun e => (e.1, .inp e.2)
    nArg := 79, pub := [], outs := state ++ [.reg (Loc.v 10 1)], steps := 0, uses := [] }

/-- The contracts are those of a pass for p and for n. -/
def passesOk (p : Program) (t : Table) (c : Params) (k : Contract × Contract) : Bool := [(c.p, k.1, 19), (c.n, k.2, 21)].all fun x =>
  along p (groupJob p x.1) [] (some (groupEnd p)) fun r => r.1 == x.2.1 && SmallBase.Asm.noAsserts r.2 && r.2.nIn == 79 && alike (but t []) 8 r.2 (lessFn x.2.2)
def passUses (k : Contract × Contract) : List Use := [⟨20, k.1, 79, 80⟩, ⟨22, k.2, 79, 80⟩]

/-- With the contracts k of the passes: the contract in x is that of the unit, and modulus and groups are those of the table. -/
def invertOk (p : Program) (t : Table) (c : Params) (R : Nat) (k : Contract × Contract) (x : Inverts) : Bool :=
  let i := decode x.1.2
  let j := invertJob p x.1.2 ((x.1.1.drop i.b).take 40)
  let b := if i.b = 0 then 23 else 30
  modulus x.1.1 x.1.2 == (if i.b = 0 then c.p else c.n) && groups x.1.2 == R &&
    if i.n / 16 = 0 then whole p t (b + 6) j x.2 (passUses k) else early p t (ids b) (groups x.1.2 - 1) j none x.2 (passUses k)

/-- The contracts (searches). -/
def passesFound (p : Program) (c : Params) : Contract × Contract := (common p (groupJob p c.p) [[]] (some (groupEnd p)), common p (groupJob p c.n) [[]] (some (groupEnd p)))
def invertFound (p : Program) (k : Contract × Contract) (x : List Nat × Nat) : Inverts :=
  let i := decode x.2
  (x, common p (invertJob p x.2 ((x.1.drop i.b).take 40)) (if i.n / 16 = 0 then [[]] else earlyPaths (ids 0) (groups x.2 - 1)) none (passUses k))

/-- The constants that INVERT reads. -/
def read (x : List Nat × Nat) : List Nat × Nat := (.replicate (decode x.2).b 0 ++ (x.1.drop (decode x.2).b).take 40, x.2)

/-- The INVERT instructions of all programs and writers. -/
def inverts (D : Dump) : List Nat :=
  ((D.programs ++ D.writers.flatten.filterMap fun | .run l => some l | _ => none).flatMap fun l => (l.zip (0 :: l)).filterMap fun e =>
    if e.1 % 256 = 7 ∧ e.2 % 256 ≠ 18 then some e.1 else none).eraseDups

end NistP.Small.X86
