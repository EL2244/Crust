import Lean
import Signer.LazyDef
import Signer.Decided
import OnBinary.Lifted
import OnProgram.Entry
import Fips.Sign
import Params
/-! Compiles the reductions of Signer/LazyDef.lean from the terms under the claim lazyTables, and runs them against an adversary
that makes keys, queries the hash, asks for signatures and forges with a secret that it is given. Each definition is copied with three
changes: the basic laws become samplers, a classical decision becomes the test that instance search finds, and vectors and
polynomials keep the entries that they have computed (three routines of arithmetic and the feed of the
erased run are replaced by faster ones). A definition that uses choice in another way, or that lists all elements of a
finite type, is refused. -/
open Lean Meta Skel MlDsa MlDsa.Signer

/-- The compiler forgets the specialised code of other modules, which is not linked. -/
unsafe def forget : MetaM Unit := do
  let some x := (← persistentEnvExtensionsRef.get).find? (·.name.toString.endsWith "specCacheExt") | throwError "no cache"
  modifyEnv (x.setState · (unsafeCast (([] : List Unit), ({} : SMap Expr Name))))
/-- A polynomial stays a value of its own, so that the compiler does not compute it again for each coefficient. -/
unsafe def solid : MetaM Unit := do
  for x in ← persistentEnvExtensionsRef.get do
    if x.name.toString.endsWith "rivialStructureInfoExt" then
      modifyEnv (x.toEnvExtension.modifyState · fun s => { s with importedEntries := s.importedEntries.map (·.map fun e =>
        if (unsafeCast e : Name × Option Unit).1 == ``Sig.NP then unsafeCast (``Sig.NP, (none : Option Unit)) else e) })
run_meta unsafe forget *> unsafe solid

/-! ### Samplers, clocks and tables -/
namespace Run
structure Box (α : Type) where
  (val : α) (tag : Nat)
@[noinline] unsafe def law {α : Type} (x : BaseIO (Option α)) : Dist α := unsafeCast (Box.mk x 0)
@[noinline] unsafe def draw {α : Type} (d : Dist α) : BaseIO (Option α) := (unsafeCast d : Box (BaseIO (Option α))).val
unsafe def pure {α : Type} (x : α) : Dist α := law (return some x)
unsafe def zero {α : Type} : Dist α := law (return none)
unsafe def bind {α β : Type} (d : Dist α) (k : α → Dist β) : Dist β := law do
  match ← draw d with | some x => draw (k x) | none => return none
initialize seed : IO.Ref UInt64 ← IO.mkRef 0
/-- SplitMix64. -/
def word : BaseIO Nat := do
  let x ← seed.modifyGet fun s => (s + 0x9e3779b97f4a7c15, s + 0x9e3779b97f4a7c15)
  let x := (x ^^^ x >>> 30) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ x >>> 27) * 0x94d049bb133111eb
  return (x ^^^ x >>> 31).toNat
partial def below (n : Nat) : BaseIO Nat := do
  let b := (n - 1).log2 + 1
  let x := (← (List.range (b / 64 + 1)).foldlM (fun a _ => return a * 2 ^ 64 + (← word)) 0) % 2 ^ b
  if x < n then return x else below n
unsafe def unifNat (n : Nat) : Dist Nat := law (if n = 0 then return none else some <$> below n)
unsafe def draws {α : Type} (d : Dist α) (a : α) (n : Nat) : Dist (Nat → α) := law do
  let mut v := #[]
  for _ in [0:n] do
    let some x ← draw d | return none
    v := v.push x
  return some (v.getD · a)
unsafe def unifFin (n : Nat) : Dist (Fin n) := unsafeCast (unifNat n)
unsafe def unifBytes (n : Nat) : Dist (Fin n → Fin 256) := unsafeCast (draws (unifNat 256) 0 n)
@[noinline] unsafe def keepBox {α : Type} (f : Nat → α) (n := 4096) : Box (Nat → α) := unsafeBaseIO do
  let r ← IO.mkRef (f, (#[] : Array (Option α)))
  return Box.mk (tag := 0) fun i => unsafeBaseIO do
    if let some (some x) := (← r.get).2[i]? then return x
    let x := f i
    if i < n then r.modify fun (f, a) => (f, (if i < a.size then a else a ++ .replicate (max (i + 1) 256 - a.size) none).set! i (some x))
    return x
@[macro_inline] unsafe def keep {α : Type} (f : Nat → α) : Nat → α := (keepBox f).val
@[macro_inline] unsafe def keepCode {α : Type} (f : Nat → α) : Nat → α := (keepBox f 65536).val
@[noinline] unsafe def keep2Box {α : Type} (f : Nat → Nat → α) : Box (Nat → Nat → α) :=
  let g := keepBox fun i => keepBox (f i)
  Box.mk (tag := 0) fun i j => (g.val i).val j
@[macro_inline] unsafe def keep2 {α : Type} (f : Nat → Nat → α) : Nat → Nat → α := (keep2Box f).val
@[noinline] unsafe def keepIntBox {α : Type} (f : Int → α) : Box (Int → α) :=
  let g := keepBox fun i => f ((i : Int) - 256)
  Box.mk (tag := 0) fun k => if -256 ≤ k then g.val (k + 256).toNat else f k
@[macro_inline] unsafe def keepInt {α : Type} (f : Int → α) : Int → α := (keepIntBox f).val
/-- Values of polynomials by Horner's rule, and powers by squaring. -/
def eval {R : Type} [Grind.CommRing R] (ω : R) (a : Sig.NP R) : R := (List.range 256).foldr (fun (i : Nat) v => a.f i + ω * v) 0
def pw {R : Type} [Grind.CommRing R] (ω : R) (k : Int) : R :=
  (List.range 9).foldr (fun i v => if (k % 512).toNat.testBit i then v * v * ω else v * v) 1
/-- SimpleBitUnpack on the four bytes that hold entry i. -/
def unpack (c : Nat) (v : List Nat) (i : Nat) : Nat := ((v.drop (i * c / 8)).take 4).foldr (· + 256 * ·) 0 / 2 ^ (i * c % 8) % 2 ^ c
def bitUnpack (c : Nat) (b : Int) (v : List Nat) (i : Nat) : Int := b - unpack c v i
open Standards.Fips204 in
def sigZ [ParameterSet] (σ : List Nat) (i j : Nat) : Int :=
  let c := (γ₁ - 1 + γ₁).log2 + 1
  if i < ℓ ∧ j < 256 then γ₁ - unpack c (σ.drop (lam / 4 + i * (32 * c))) j else 0

structure Count where
  (calls reads time : Nat := 0)
  deriving Inhabited
initialize count : IO.Ref Count ← IO.mkRef {}
/-- A coin that prints the cost since the last one. -/
unsafe def mark (s : String) : Dist Unit := law do
  let (c, t) := (← count.get, ← IO.monoMsNow)
  let cost := if s.startsWith "#" then "" else s!": {c.calls} hash calls, {c.reads} reads, {t - c.time} ms"
  if s != "" then let _ ← (IO.println (s ++ cost) *> (← IO.getStdout).flush).toBaseIO
  count.set { time := ← IO.monoMsNow }
  return some ()
unsafe def tick (r : Nat) : Dist Unit := law do count.modify fun c => { c with reads := c.reads + r }; return some ()
/-- A run against a random oracle. -/
unsafe def play {α : Type} (T : Orc α) : BaseIO (Option α) := go T {}
where go : Orc α → Std.HashMap (Bool × List Nat × Nat) Chunk → BaseIO (Option α)
  | .ret x, _ => return some x
  | .coin d k, h => do match ← draw d with | some x => go (k x) h | none => return none
  | .ask (d, x, j) k, h => do
    count.modify fun c => { c with calls := c.calls + 1 }
    let p := (d matches .shake128, x, j)
    if let some y := h[p]? then go (k y) h else
    let some y ← draw (unifBytes 64) | return none
    go (k y) (h.insert p y)
end Run

/-! ### The tests that decide -/
namespace Tests
instance {n : Nat} : DecidableEq (Fin n → Fin 256) := fun f g => decidable_of_iff (∀ i, f i = g i) funext_iff.symm
/-- The distinguisher tests only solutions whose w1 is in range (claim boundedTests). -/
unsafe instance (A t c) (x : Problems.Sol) : Decidable (x.Ok A t c) := Decided.solves A t c x lcProof
end Tests

/-! ### The adversary and the runs -/
namespace Drive
open Problems hiding Bytes
open Spec Lazy
noncomputable section
def mark (_ : String) : Dist Unit := .pure ()
def tick (_ : Nat) : Dist Unit := .pure ()
/-- The feed of the erased run with the events kept in reverse. As written, each query passes all earlier events again. -/
def feed : Lang.Sim → Lang.Seen → Lang.Seen → Orc (Lang.Seen × Lang.Sim)
  | .done, _, a => .ret (a.reverse, .done)
  | .ask q k, l, a => .ask q fun y => feed (k y) l a
  | .leak e k, l, a => feed k l (e.ev :: a)
  | .mark k, [], a => .ret (a.reverse, .mark k)
  | .mark k, x :: l, a => feed (k x) l (x :: a)
def feedP (T : Lang.Sim) (l : Lang.Seen) := feed T l []
theorem feed_eq (T : Lang.Sim) (l a) : feed T l a = (T.feedP l).map fun r => (a.reverse ++ r.1, r.2) := by
  unfold Lang.Sim.feedP
  induction T generalizing l a with
  | done => cases l <;> simp [feed, Lang.Sim.feed, pure, Prog.map, Prog.bind]
  | ask q k ih => cases l <;> simp only [feed, Lang.Sim.feed, ih] <;> rfl
  | leak e k ih => cases l <;> simp [feed, Lang.Sim.feed, ih, bind, pure, Prog.map, bind_assoc', Prog.bind]
  | mark k ih => cases l <;> simp [feed, Lang.Sim.feed, ih, bind, pure, Prog.map, bind_assoc', Prog.bind]
variable {X : Type} (x : X)
def say (s : String) : Prog (Cmd × X) Ans Unit := .coin (mark s) .ret
def ask (c : Cmd) : Prog (Cmd × X) Ans Ans := .ask (c, x) .ret
def oracle {α : Type} (T : Orc α) : Prog (Cmd × X) Ans α := (lift T).mapQ (·, x)
def replied : Ans → Bytes × Nat
  | .seen l => ((l.findSome? fun | .reply a _ => some a | _ => none).getD [], l.length)
  | _ => ([], 0)
def octets (b : Bytes) : Octets := b.map (Fin.ofNat 256)
def signs (g : Nat) (pk : Bytes) (quick : Bool) (m : Nat) (s : String) : Prog (Cmd × X) Ans Bytes := do
  say ""
  let (σ, n) := replied (← ask x (.sign g quick false (octets [m]) fun _ => 0))
  say s!"{s} ({n} events)"
  let ok ← oracle x (Fips.verify pk [m] σ)
  if ok = some true then do say ""; pure σ else do say "WRONG: the signature does not verify"; Prog.fail
/-- With forge it signs a new message under the secret s, else it returns a signature that it was given. With long it tries all calls. -/
def adversary (long forge : Bool) (s : Nat → Int) (t : List Modular.Fq) : Prog (Cmd × X) Ans Forgery := do
  say ""
  let (pk, n) := replied (← ask x .make)
  say s!"  make, the key of the instance ({n} events)"
  let σ ← signs x 0 pk false 1 "  sign, quiet"
  if long then
    let (pk', n) := replied (← ask x .make)
    say s!"  make, another key ({n} events)"
    let _ ← ask x (.xof (.shake128, List.replicate 34 0, 0))
    say "  query of ExpandA"
    let _ ← ask x (.xof (.shake256, [1], 0))
    say "  query of H"
    let _ ← signs x 0 pk true 2 "  sign, quick"
    let _ ← signs x 0 pk true 1 "  sign, the first message again"
    let _ ← signs x 1 pk' false 3 "  sign, another key"
  if !forge then say ""; return (0, octets [1], octets σ)
  let tr ← oracle x (hash .shake256 pk 64)
  let σ ← oracle x (Fips.sign (skOf (pk.take 32) (List.replicate 32 0) tr s fun n => (t.getD n 0).val) [4] (List.replicate 32 0))
  say ""
  return (0, octets [4], octets (σ.getD []))
def counted {α : Type} (T : Rd XQ Y α) : Rd XQ Y α :=
  (T.via (fun _ q => .coin (tick (Reads.isRead q)) fun _ => .ask q fun a => .ret (a, ())) ()).map (·.1)
def expect {α : Type} (s : String) (T : Orc α) (ok : α → Bool) : Orc Unit :=
  T.bind fun r => .coin (mark (s ++ if ok r then "" else " WRONG")) .ret
def runs (K : Kind X) (name : String) : Orc Unit := .coin matLaw fun M => .coin keyLaw fun s => .coin flatT fun u => do
  let t := tOf M s
  let head (s : String) : Orc Unit := .coin (mark "") fun _ => .coin (mark s!"# {name}, {s}") .ret
  head "distinguisher on (A, As)"
  expect "  forgery: true" (start (fun _ => unifT _) t fun k => counted (decides K M k (adversary x true true s t) 0)) id
  head "distinguisher on (A, u)"
  expect "  forgery: false" (start (fun _ => unifT _) u fun k => counted (decides K M k (adversary x false true s u) 0)) (!·)
  head "solver of MSIS on a replayed signature"
  expect "  difference: 0" (start (fun _ => unifT _) t fun k => counted (shortens K M k (adversary x false false s t) 0))
    fun v => (List.range (Params.cols + t.length)).all (v · == 0)
noncomputable def place : Processor.Place := ⟨2 ^ 20, 2 ^ 21, 2 ^ 22, [5, 6, 7, 8].map (· * 2 ^ 20), [0, 16, 32], 64,
  fun l => if l = Machine.x64.sp then 2 ^ 24 - 8 else if l = Machine.a64.sp then 2 ^ 24 else 0⟩
def shell : Processor.Shell Entry := ⟨fun _ _ => place, fun _ _ => ⟨fun _ => 0, fun _ => 0, 0⟩, fun _ _ s => s⟩
def all (what : List String) : Orc Unit := do
  if "leaky" ∈ what then runs () leaky "leaky"
  if "x64" ∈ what then runs (false, shell) (machine OnProgram.entry (Processor.binShows OnProgram.entry)) "x86-64"
  if "a64" ∈ what then runs (true, shell) (machine OnProgram.entry (Processor.binShows OnProgram.entry)) "AArch64"
/-- The solver of SelfTargetMSIS is compiled as well. -/
def solver (K : Kind X) (A : Prog (Cmd × X) Ans Forgery) (g : Nat) (sb : Sb) (M : Mat) (t : List Modular.Fq) : Prog Bytes Y Sol :=
  ((start (fun c => .pure (sb c)) t (solves K M · A g)).via (Quant.spare inH) []).map (·.1)
end
end Drive

/-! ### The copy -/
namespace Copy
def new (c : Name) : Name := (`Copied).appendCore c
def swapped : List (Name × Name) := [(``Dist.pure, ``Run.pure), (``Dist.zero, ``Run.zero), (``Dist.bind, ``Run.bind),
  (``Problems.unifNat, ``Run.unifNat), (``Problems.draws, ``Run.draws), (``Drive.mark, ``Run.mark), (``Drive.tick, ``Run.tick),
  (``Sig.NP.eval, ``Run.eval), (``Sig.NP.pw, ``Run.pw), (``OnLists.unpack, ``Run.unpack), (``Fips.bitUnpack, ``Run.bitUnpack), (``OnLists.sigZ, ``Run.sigZ),
  (``Lang.Sim.feedP, new ``Drive.feedP)]
def refused : List Name := [``Dist.unif, ``Dist.mk, ``prodF, ``FinSum.FinT.elems, ``Classical.choice]
/-- Definitions of data outside Lean's library, but for those that the compiler unfolds. -/
def copies (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.defnInfo v) := env.find? c | return false
  if (`Run).isPrefixOf c || env.isProjectionFn c || isCasesOnRecursor env c || isNoConfusion env c || isSparseCasesOn env c || isAuxRecursor env c ||
    (← isMatcher c) || (← isMatcherLike c) || (Compiler.getImplementedBy? env c).isSome || isExtern env c then return false
  if let some i := env.getModuleIdxFor? c then
    if List.contains [`Init, `Std, `Lean] env.header.moduleNames[i.toNat]!.getRoot then return false
  return !(← isProp v.type) && !(← isTypeFormerType v.type)
partial def decision (p : Expr) : MetaM Expr := do
  if let .some i ← trySynthInstance (mkApp (mkConst ``Decidable) p) then
    if !i.getUsedConstants.any (·.getRoot == `Classical) then return i
  let some q ← unfoldDefinition? p | throwError "REFUSED: no test for {p}"
  decision q.headBeta
def kept (stored : Bool) (e : Expr) : MetaM Expr := do
  let entry (t : Expr) := List.contains [``Int, ``Bool, ``Modular.Fq, ``Sig.Fq, ``Sig.Polys.Rq, ``Sig.NP, ``Sig.ZP] t.getAppFn.constName
  let .forallE _ (.const ``Nat _) t _ ← whnfR (← inferType e) | return e
  if t.hasLooseBVars || e.isFVar && !stored then return e
  if entry t then return mkApp2 (mkConst ``Run.keep) t e
  let .forallE _ (.const ``Nat _) t _ := t | return e
  return if !t.hasLooseBVars && entry t then mkApp2 (mkConst ``Run.keep2) t e else e
def change (said : IO.Ref (Array String)) (c : Name) (v : Expr) : MetaM Expr :=
  Meta.transform v (skipConstInApp := true) (pre := fun e => do
      if (← isProof e) then return .done (mkApp (mkConst ``lcProof) (← inferType e))
      if (← isType e) then return .done e
      if e.isAppOfArity ``Classical.propDecidable 1 then
        said.modify (·.push s!"{c}: {← ppExpr e.appArg!}")
        return .visit (← decision e.appArg!)
      if e.isAppOf ``Quant.spare || e.isAppOf ``Skel.lazy then
        return .visit ((← instantiateValueLevelParams (← getConstInfo e.getAppFn.constName) []).beta e.getAppArgs)
      if e.isAppOfArity ``Processor.binOps 1 then
        return .visit (mkApp2 (mkConst ``Run.keepCode) (← whnfR (← inferType e)).bindingBody! (← unfoldDefinition e))
      if e.isAppOfArity ``Dist.map 4 then return .visit (← unfoldDefinition e)
      if e.isAppOfArity ``Dist.unif 2 && e.appArg!.isAppOfArity ``FinSum.univ 2 then
        return .visit (mkAppN (mkConst ``Problems.unifT) e.appArg!.getAppArgs)
      if e.isAppOfArity ``Problems.unifT 2 then
        match ← whnfR e.appFn!.appArg! with
        | .app (.const ``Fin _) n => return .done (mkApp (mkConst ``Run.unifFin) n)
        | .forallE _ (.app (.const ``Fin _) n) (.app (.const ``Fin _) m) _ =>
          if ← isDefEq m (mkNatLit 256) then return .done (mkApp (mkConst ``Run.unifBytes) n)
        | _ => pure ()
        throwError "REFUSED: {c} draws from all of {e.appFn!.appArg!}"
      return .continue)
    (post := fun e => do
      if e.isAppOfArity ``Sig.NP.mk 4 then
        let a := e.getAppArgs
        return .done (mkAppN e.getAppFn (a.set! 2 (mkApp2 (mkConst ``Run.keepInt) a[0]! a[2]!)))
      match e with
      | .app .. => if (← isMatcherApp e) || e.isAppOf ``Run.keep || e.isAppOf ``Run.keep2 then return .done e else
        return .done (mkAppN e.getAppFn (← e.getAppArgs.mapM (kept (e.isAppOf ``Problems.Sol.mk))))
      | .letE n t x b d => return .done (.letE n t (← kept false x) b d)
      | _ => return .done e)
partial def copy (said : IO.Ref (Array String)) (done : IO.Ref NameSet) (c : Name) : MetaM Unit := do
  if (← done.get).contains c then return
  let env ← getEnv
  let group := ((Elab.Structural.eqnInfoExt.find? env c).map (·.declNames) <|> (Elab.WF.eqnInfoExt.find? env c).map (·.declNames)).getD #[c]
  done.modify (group.foldl (·.insert ·))
  let mut defs := #[]
  for d in group do
    let i ← getConstInfoDefn d
    let v ← change said d (((Elab.Structural.eqnInfoExt.find? env d).map (·.value) <|> (Elab.WF.eqnInfoExt.find? env d).map (·.value)).getD i.value)
    let mut names : NameMap Name := swapped.foldl (fun m x => m.insert x.1 x.2) {}
    for u in v.getUsedConstants do
      if names.contains u then continue
      if (← copies u) then names := names.insert u (new u)
    let data ← IO.mkRef (#[] : Array Name)
    let v ← Meta.transform v (pre := fun e => do
      if (← isProof e) || (← isType e) then return .done e
      let .const u us := e | return .continue
      if refused.contains u || u.getRoot == `Classical then throwError "REFUSED: {d} uses {u}"
      let some w := names.find? u | return .done e
      if w == new u then data.modify (·.push u)
      return .done (.const w us))
    for u in ← data.get do copy said done u
    defs := defs.push { i with name := new d, value := v, safety := .unsafe, hints := .opaque, all := group.toList.map new }
  withOptions (debug.skipKernelTC.set · true) do addDecl (.mutualDefnDecl defs.toList)
  for d in group do
    if let some k := Compiler.getInlineAttribute? env d then
      if let .ok e := Compiler.setInlineAttribute (← getEnv) (new d) k then setEnv e
    if let some k := Compiler.getSpecializationArgs? env d then
      if let .ok e := Compiler.specializeAttr.setParam (← getEnv) (new d) k then setEnv e
    setReducibilityStatus (new d) (← getReducibilityStatus d)
  compileDecls (group.map new)
end Copy

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_meta do
  let (said, done) := (← IO.mkRef #[], ← IO.mkRef {})
  for c in [``Drive.feedP, ``Drive.all, ``Drive.solver] do Copy.copy said done c
  IO.println s!"{(← done.get).size} definitions compiled; classical decisions:"
  for s in (← said.get).toList.eraseDups do IO.println s!"  {s.replace "\n" " "}"

unsafe def main (what : List String) : IO Unit := do
  for w in what do
    Run.seed.set 0
    if (← Run.play (Copied.Drive.all [w])).isNone then IO.println "WRONG: abort"
  IO.println "end"
