"""usage: build.py OUTDIR (vectors|static|attacks|attacks-mutated|party|game|replay-NAME) ...
Compiles the test executables with lean and leanc, one process at a time. attacks-mutated is built from a
copy of Potluck/Spec with the substitutions below; the variable MUTANT says at run time which are active.
Examples in the tests are left out. For Test/compiled.py it also builds kat, primekat, rejected and games, reads the
modules in MUTANT_MODULES from MUTANT_ROOT and prints a hash of the C code."""
import hashlib, os, re, shutil, subprocess, sys
ROOT = os.path.abspath(os.path.dirname(__file__) + "/../.."); OUT = os.path.abspath(sys.argv[1])
MUTATIONS = {
  "Potluck.Spec.Scheme": [
    ("import Faest.Spec.Wire\n", "import Faest.Spec.Wire\nimport Test.Potluck.Mutant\n"),
    ("bitsK a ++ toBits mu ++", 'bitsK a ++ (if mutant "mu" then [] else toBits mu) ++')],
  "Potluck.Spec.Protocol": [
    ("if m ≠ G.mac c a mu then", 'if !mutant "mac" ∧ m ≠ G.mac c a mu then'),
    ("pure ⟨← vec GF.random _, ← vec GF.random _,",
     'pure ⟨← vec GF.random _, (← vec GF.random 9).mapIdx fun j x => if (mutant "macMu" ∧ 7 ≤ j) ∨ (mutant "macA" ∧ j = 0) then 0 else x,'),
    ("masks.foldr G.plus", '(if mutant "masks" then [] else masks).foldr G.plus'),
    ("abbrev Table :=", '''def maskInput (r : Request G) : Request G :=
  ⟨if mutant "maskSid" then { r.sid with name := [] } else r.sid, if mutant "maskQ" then default else r.Q,
    if mutant "maskMu" then 0 else r.mu⟩
abbrev Table :='''),
    ("(r, G.pair i j,", "(G.maskInput r, G.pair i j,"),
    ("(r, ij, key)", "(G.maskInput r, ij, key)"),
    ("if v ≠ 0 then", 'if !mutant "keyCheck" ∧ v ≠ 0 then'),
    ("let v := ω * (", 'let v := (if mutant "omega" then (1 : G.K) else ω) * ('),
    # these change the game, not the protocol
    ("pure (.badKey v, s)", 'pure (.badKey (if mutant "checkValue" then 1 else v), s)'),
    ("pre.pub.ch2 mu a m, s)", 'pre.pub.ch2 mu (if mutant "givenA" then pre.a else a) m, s)'),
    ("(G.singleUse s) strong", '''((mutant "singleUse" || G.singleUse s) && (!mutant "useNoVotes" || s.votes.isEmpty)
    && (!mutant "useCountsVotes" || ∀ v ∈ s.votes, ∀ w ∈ s.votes, v.req.sid = w.req.sid → v.req.mu = w.req.mu)) strong'''),
    ("r.sid = r'.sid → r.mu", '''(mutant "useIgnoresSid" ∨ r.sid = r'.sid) → r.mu'''),
    ("(G.members r.Q).all fun i", '(if mutant "anyMember" then List.any else List.all) (G.members r.Q) fun i'),
    ("v.req = r ∧ v.party = i", '''(mutant "anySid" ∨ v.req.sid = r.sid) ∧ (mutant "anyQ" ∨ v.req.Q = r.Q) ∧ v.req.mu = r.mu ∧ v.party = i'''),
    ("s.votes.filter (·.msg = msg)", 's.votes.filter (mutant "anyMessage" ∨ ·.msg = msg)'),
    ("let N := G.timesSigned s msg", 'let N := if mutant "countRequests" then (G.complete s.corrupt s.votes).eraseDups.length else G.timesSigned s msg'),
    ("s.seeds.filter fun e", '(if mutant "seeds" then [] else s.seeds).filter fun e'),
    ("Vector.ofFn (G.pairKey keys i)", 'if mutant "pairKeys" then default else Vector.ofFn (G.pairKey keys i)'),
    ("G.expandAll sid κ hon coins s.table", 'G.expandAll sid κ (if mutant "coins" then sid.signers else hon) coins s.table'),
    ("if sid.first[p] ∈ s.corrupt then", 'if !mutant "shares" ∧ sid.first[p] ∈ s.corrupt then')]}

FAST = '''
def slowMul (a b : GF n) : GF n := ⟨BitVec.ofNat n (pmod (clmul a.val.toNat b.val.toNat) (modulus n))⟩
def loop128 : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, _, _, _, _, r0, r1 => (r0, r1)
  | f + 1, a0, a1, b0, b1, r0, r1 =>
    let m : UInt64 := (0 : UInt64) - (b0 &&& (1:UInt64))
    let c : UInt64 := (0 : UInt64) - (a1 >>> (63:UInt64))
    loop128 f ((a0 <<< (1:UInt64)) ^^^ (c &&& (0x87:UInt64))) ((a1 <<< (1:UInt64)) ||| (a0 >>> (63:UInt64))) ((b0 >>> (1:UInt64)) ||| (b1 <<< (63:UInt64))) (b1 >>> (1:UInt64)) (r0 ^^^ (a0 &&& m)) (r1 ^^^ (a1 &&& m))
def fastMul (a b : GF n) : GF n :=
  if n = 128 then
    let x := a.val.toNat; let y := b.val.toNat
    let r := loop128 128 x.toUInt64 (x >>> 64).toUInt64 y.toUInt64 (y >>> 64).toUInt64 0 0
    ⟨BitVec.ofNat n ((r.2.toNat <<< 64) ||| r.1.toNat)⟩
  else slowMul a b
@[implemented_by fastMul] def mul' (a b : GF n) : GF n := slowMul a b
instance : Mul (GF n) := ⟨mul'⟩
'''
# For party and game: faster arithmetic and caches, which keep the values, a cheating party, four removed checks and a removed pad.
RUNNABLE = {
 "Faest.Spec.GF":[("instance : Mul (GF n) :=\n  ⟨fun a b => ⟨BitVec.ofNat n (pmod (clmul a.val.toNat b.val.toNat) (modulus n))⟩⟩\n", FAST),
  ("def bvOfFn (n : Nat) (f : Nat → Bool) : BitVec n :=","partial def natOfFn (f : Nat → Bool) (lo len : Nat) : Nat := if len ≤ 32 then (List.range len).foldr (fun i acc => 2 * acc + (f (lo + i)).toNat) 0 else let h := len / 2; natOfFn f lo h ||| (natOfFn f (lo + h) (len - h) <<< h)\ndef fastBv (n : Nat) (f : Nat → Bool) : BitVec n := BitVec.ofNat n (natOfFn f 0 n)\n@[implemented_by fastBv] def bvOfFn (n : Nat) (f : Nat → Bool) : BitVec n :="),
  ("let a := l.toArray; bvOfFn n","let a := (l.take n).toArray; bvOfFn n")],
 "Potluck.Spec.Protocol":[("def inverse (a : GF m) : GF m := Nat.repeat (fun x => (x * a) * (x * a)) (m - 1) 1",
  "def slowInverse (a : GF m) : GF m := Nat.repeat (fun x => (x * a) * (x * a)) (m - 1) 1\ndef fastInverse (a : GF m) : GF m := let a2 := a * a; let a4 := a2 * a2; let a8 := a4 * a4; if m = 128 ∧ a8 * a8 = a then a2 * a4 * a8 else slowInverse a\n@[implemented_by fastInverse] def inverse (a : GF m) : GF m := slowInverse a")],
 "Rep3.Spec.Plans":[("def value (c : Coin) : K","@[noinline] def ofArr (a : Array Nat) (i : Nat) : Nat := a.getD i 0\ndef weightArr (l : List Coin) : Array Nat := let cs := T.coins; let m := l.map cs.idxOf; ((range cs.length).map (monomial m)).toArray\ndef value (c : Coin) : K"),
  ("T.weight (.tile k tile :: .relation k n :: laneCoins place)","ofArr (T.weightArr (.tile k tile :: .relation k n :: laneCoins place))"),
  ("T.weight (.group (n / 512) :: laneCoins (n % 512))","ofArr (T.weightArr (.group (n / 512) :: laneCoins (n % 512)))")],
 "Rep3.Spec.Party":[("def toPrev : Op → Bits","def toPrev0 : Op → Bits"),("def toNext (op : Op) : Bits :=","def toPrev (op : Op) : Bits := cheatOn me.i.val (me.toPrev0 op)\ndef toNext (op : Op) : Bits :="),
  (": Bool := me.tagMatches op fromPrev fromNext && me.passes op fromPrev fromNext",": Bool := cheat.getD 0 9 == me.i.val || (me.tagMatches op fromPrev fromNext && me.passes op fromPrev fromNext)"),("import Rep3.Spec.Check\n","import Rep3.Spec.Check\nimport Test.Potluck.Mutant\n"),
  ("  (op.shows me.i).all fun n => fromNext","  mutant \"tag\" || (op.shows me.i).all fun n => fromNext"),
  ("elements [element b 0 + hash", "elements [(if mutant \"pad\" then 0 else element b 0) + hash"),
  ("H := h.H + hash","H := if mutant \"H\" then h.H else h.H + hash"),
  ("((range (2 * p.length + 1)).all fun l =>","(mutant \"line\" || (range (2 * p.length + 1)).all fun l =>"),
  ("      v (2 * p.length) = total (range p.length) fun l => v l * v (p.length + l)","      (mutant \"eq\" || v (2 * p.length) = total (range p.length) fun l => v l * v (p.length + l))")],
 "Rep3.Spec.Programs":[("def presig : C.Presig := withHash R.H (C.preSign R.triple[0].val R.pk (R.root j) (R.ivpre j))",
  """def presig0 : C.Presig := withHash R.H (C.preSign R.triple[0].val R.pk (R.root j) (R.ivpre j))
unsafe def presigM : C.Presig := unsafeBaseIO do
  let key := (R.triple[0].val.toNat, (R.root j).toNat, (R.ivpre j).toNat)
  match (← presigCache.get).lookup key with
  | some p => pure (unsafeCast p)
  | none => let p := presig0 R j; presigCache.modify ((key, unsafeCast p) :: ·); pure p
@[implemented_by presigM] def presig : C.Presig := presig0 R j"""),
  ("namespace Faest.Rep3\n","initialize presigCache : IO.Ref (List ((Nat × Nat × Nat) × NonScalar)) ← IO.mkRef []\nnamespace Faest.Rep3\n")],
}

CHANGED = os.environ.get("MUTANT_MODULES", "").split()
OTHERS = dict(kat="Test.Kat", primekat="Test.PrimeKat", rejected="Test.Rejected", games="Test.Games")
# For replay-NAME, which is Test/Replay/Name.lean: the same arithmetic, and the caches of Test/Replay/caches.py.
sys.path.insert(0, ROOT + "/Test/Replay"); from caches import CACHES
REPLAY = {m: RUNNABLE.get(m, []) * (m != "Rep3.Spec.Party") + CACHES.get(m, []) for m in RUNNABLE | CACHES}

def build(exe):
    kind = "replay" if exe.startswith("replay-") else "mutated" if "mutated" in exe else "runnable" if exe in ("party", "game") else "plain"
    tree, done = f"{OUT}/{kind}", {}
    def module(m):
        rel = m.replace(".", "/")
        root = ROOT + "/../../000014-standards/lean" if m.startswith("Standards.") else ROOT
        if m not in done and os.path.exists(f"{root}/{rel}.lean"):
            src = open(f"{os.environ['MUTANT_ROOT'] if m in CHANGED else root}/{rel}.lean").read()
            if root == ROOT: src = src.replace("import Standards.Fips197\n", "import Standards.Fips197.Fast\n")  # proved equal, and faster
            if m.startswith("Test."): src = re.sub(r"(?ms)^example.*?(?=^\S)", "", src)
            for old, new in dict(mutated=MUTATIONS, runnable=RUNNABLE, replay=REPLAY, plain={})[kind].get(m, []):
                assert src.count(old) == 1, old
                src = src.replace(old, new)
            deps = "".join(module(d) for d in re.findall(r"(?m)^import (\S+)", src))
            base = f"{OUT}/cache/{m}-{hashlib.sha256((src + deps).encode()).hexdigest()[:16]}"
            for d in (OUT + "/cache", os.path.dirname(f"{tree}/{rel}")): os.makedirs(d, exist_ok=True)
            open(f"{tree}/{rel}.lean", "w").write(src)
            if not os.path.exists(base + ".o"):
                if subprocess.call(["lean", "-j2", "-M1800", "-DautoImplicit=false", "-o", base + ".olean", "-c", base + ".c", rel + ".lean"],
                                   cwd=tree, env=dict(os.environ, LEAN_PATH=tree)): sys.exit(1)
                code = f"{OUT}/cache/{hashlib.sha256(open(base + '.c', 'rb').read()).hexdigest()[:16]}.o"  # one object for equal C code
                if not os.path.exists(code):
                    subprocess.check_call(["leanc", "-O0" if ".Tables." in m else "-O2", "-DNDEBUG", "-w", "-c", base + ".c", "-o", base + ".tmp"])
                    os.rename(base + ".tmp", code)
                shutil.copy(code, base + ".tmp"); os.rename(base + ".tmp", base + ".o")
            shutil.copy(base + ".olean", f"{tree}/{rel}.olean"); done[m] = base + ".o"
        return done.get(m, "")
    module("Test.Replay." + exe[7:].capitalize() if kind == "replay" else OTHERS.get(exe) or "Test.Potluck." + exe.split("-")[0].capitalize())
    print(hashlib.sha256(b"".join(open(o[:-1] + "c", "rb").read() for o in done.values())).hexdigest())
    subprocess.check_call(["leanc", "-o", f"{OUT}/{exe}", *done.values()])
for exe in sys.argv[2:]: build(exe)
