import Advice.WalletParts
import TowerChecks.PlainFromModel
/-! V with K reads as ordinary constraints: the test parameters, with epoch trees under BLAKE3 and no history proof.
inlinereads text K FILE : writes the operations of the circuit for the compiler.
inlinereads check K CIRCUIT EXPANDED ADVICE : runs the test of the circuit file, with its bound of 8,192 blocks raised if the file needs more.
inlinereads witness K VARS n FILE : moves payments 0..n-1 of the tower's witness file VARS to a chain of small trees under BLAKE3. -/
open CompiledCircuits LedgerRules LedgerRules.ChainCircuits Advice.WalletParts Advice.CircuitText

def parameters (K : Nat) : Cfg := { Kit.c4 with ts := 0, m := 4, K }

/-- the positions are units 0..3, and read i is unit 4 + i -/
def circuit (K : Nat) : Circuit :=
  let c := parameters K; let R := c.R .v; let v := Tr.vin.vars (.blank c.P c.Hs)
  let cols := fun (x : Vec Nat Nat Nat) => x.ws.flatMap (fun i => List.range' (6 * i) 4) ++ x.ns.map (6 * · + 4) ++ x.bs.map (6 * · + 5)
  let positions := (v.2.pos.zip (v.1.g.zip (v.2.hist.drop c.m))).map fun (p, g, r) => cols (Tr.pos.flat p) ++ cols ⟨[g.2.1, g.2.2], [], [g.1]⟩ ++ cols (Tr.row.flat r)
  let reads := (v.2.hist.drop (c.m + c.C)).map fun r => cols (Tr.row.flat r)
  let u : Std.HashMap Nat (Nat × Nat) := .ofList ((positions ++ reads).zipIdx.flatMap fun (l, u) => l.zipIdx.map fun (i, k) => (i, u, k))
  ⟨8, 30, 2, 4 + K, fun u => (u % 4, u / 4), [{ p := (toProg (R.stm c.cv) []).1, names := checkNames R, dense := limbs (Tr.vin.flat v), unit := (u[·]?) }]⟩

/-- six words for each index: a word, a number, a bit -/
def bytes (x : Vec W4 UInt64 Bool) : ByteArray := let w := x.ws.toArray; let n := x.ns.toArray; let b := x.bs.toArray
  ⟨(Array.range (max w.size (max n.size b.size))).flatMap fun i => let y := w.getD i .z
    #[y.a, y.b, y.c, y.d, n.getD i 0, if b.getD i false then 1 else 0].flatMap fun z : UInt64 => (Array.range 8).map fun j : Nat => (z >>> (8 * j).toUInt64).toUInt8⟩

def witness (K : Nat) (b : ByteArray) (k : Nat) : Option ByteArray := do
  let c := parameters K; let o := opsB c.nt c.chid; let A := val o; let g := fun i => word b (6 * 290 * k + i)
  let v : Vars W4 UInt64 Bool := ⟨fun i => ⟨g (6 * i), g (6 * i + 1), g (6 * i + 2), g (6 * i + 3)⟩, fun i => g (6 * i + 4), fun i => g (6 * i + 5) = 1⟩
  let (x, w) := Kit.c4.cut.inp v
  let files := fun e : Nat => (List.range (5 + 37 * (e % 7))).map fun j : Nat => o.H 0 [o.num e, o.num j]
  let hist ← buildQuad o c.P false false c.dQuad c.m K files w.e.toNat ((x.on.zip w.pos).map fun q => (A.and q.1 (q.2.key A c.P w.e).1, (q.2.key A c.P w.e).2))
  let hr := chQuad o false files w.e.toNat
  pure (bytes (Tr.vin.flat ({ x with anc := ancOf A c.P w.e w.rt hr w.sp }, { w with hr, hist })))

/-- `Cfg.check .v` with the capacity of the expanded file in place of 8,192 -/
def wideCheck (c : Cfg) (c0 ex : ByteArray) (p : Prog) (L : Lay) (a : Adv) : Bool := let cap := 2 ^ (parse ex).NI
  c.ok && loads c0 (parse ex) cap && (c.R .v).checkG c.cv c.G ex cap p L [] && (c.R .v).full c.cv c.G ex cap p [] a

def main (args : List String) : IO UInt32 := do
  match args with
  | ["text", K, file] => (circuit K.toNat!).write file; pure 0
  | ["check", K, cf, xf, af] =>
    let l := (circuit K.toNat!).advice (← IO.FS.readBinFile af)
    let [(p, L)] := l | throw (.userError "advice")
    let c := parameters K.toNat!; let c0 ← IO.FS.readBinFile cf; let ex ← IO.FS.readBinFile xf
    let wide := (parse ex).NI > 13
    let r := if wide then wideCheck c c0 ex p L (advOf l) else c.check .v c0 ex p L [] (advOf l)
    IO.println s!"{if wide then "wideCheck" else "check"}: {r}"
    pure (if r then 0 else 1)
  | ["witness", K, vars, n, file] =>
    let b ← IO.FS.readBinFile vars
    let l := (List.range n.toNat!).filterMap (witness K.toNat! b)
    IO.FS.writeBinFile file (l.foldl (· ++ ·) .empty)
    IO.println s!"{l.length} of {n} payments fit"
    pure 0
  | _ => throw (.userError "inlinereads text K FILE | check K CIRCUIT EXPANDED ADVICE | witness K VARS n FILE")
