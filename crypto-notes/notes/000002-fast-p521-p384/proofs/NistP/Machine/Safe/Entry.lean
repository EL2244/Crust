import NistP.Machine.Safe.Jobs
import Isa.Sym.Rel
import Isa.AbiPublic
/-!
# Safety and termination of a public function

The wrapper is run by the symbolic executor, for every alignment of the stack; what it calls is known from the safety checker.
-/
namespace Isa.Safe
open Isa.Core X86 Sym

/-- Each job may apply the contracts of those before it. -/
def checkAllWith (t : Cfg) : List Sum → List Job → Bool
  | _, [] => true
  | done, j :: r => j.sums.all (done.contains ·) && checkWith t j && checkAllWith t (j.u :: done) r

def checkAll (p : Program) : List Sum → List Job → Bool := checkAllWith (tables p)

def noAssert (fn : Fn) : Bool := fn.body.all fun | .assert _ => false | _ => true

structure Top where
  jobs : List Job
  e : Entry
  deriving Inhabited

def Top.checkAt (p : Program) (t : Top) (r : Nat) : Bool :=
  let js := t.e.jobs p.data.length r
  match checkR p js.1 (js.1.uses.map (·.f)), checkR p js.2 (js.2.uses.map (·.f)) with
  | some (c1, f1), some (c2, f2) => noAssert f1 && noAssert f2 && abiCheckP t.e.sig p.data.length t.e.m r c1 c2
  | _, _ => false

/-- The signature of a function of public data: buffers apart, nothing cleared. -/
def publicSig (entry : Nat) (args : List Arg) (stack : Nat) : Sig := { entry, args, stack, «alias» := false, clears := false }

def Top.check (p : Program) (name : String) (args : List Arg) (stack : Nat) (t : Top) : Bool :=
  p.labels.lookup name == some t.e.sig.entry && t.e.sig == publicSig t.e.sig.entry args stack &&
  (t.e.first.uses ++ t.e.second.uses).all (fun u => t.jobs.any fun j => j.u.c == u.c && j.u.inB.isEmpty) &&
  t.e.m % 16 == 0 && 0 < t.e.m && (List.range (t.e.m / 16)).all fun i => t.checkAt p (16 * i + 8)

/-- Not trusted: `inferEntry` for buffers that are apart, without its final check. -/
def inferApart (p : Program) (entry : Nat) (args : List Arg) (uses : List Use) (least : Nat) : Except String Entry := do
  let (clears, status, keep) := (false, true, false)
  let (mxv, cut) : Option W × Option (Nat × Nat) := (none, none)
  let nD := p.data.length
  let ia := args.zipIdx
  let inCells := (ia.filter (!·.1.out)).flatMap fun a => cellsOf (argReg a.2) a.1.size
  let st := if status then [Watch.reg rax] else []
  -- the whole function on a large stack
  let S0 := 2 ^ 18
  let g0 : Sig := ⟨entry, args, S0, false, clears, mxv, [], none, []⟩
  let x0 ← (infer p { entry, regions := g0.regions2 nD, aligns := [(nD, 4096, 8)], pre := g0.pre1 nD, uses,
                      ins := if mxv.isSome then [] else [.reg Loc.mxcsr], only := some [] }).mapError ("whole function: " ++ ·)
  let some I := x0.job.init p | throw "bad start"
  let seen := replay (x0.job.cfg p) (fun b => b > nD && !(args.getD (b - nD - 1) default).out) x0.job.steps I {}
    { lowest := S0, written := S0 }
  let seen := { seen with cut := cut.getD seen.cut }
  let (m, x, top) := seen.mask.getD (16, 8, 0)
  let m := max m 16
  let r0 := ((List.range (m / 16)).map (16 * · + 8)).foldl (fun b r => if (r + x) % m > (b + x) % m then r else b) 8
  let top := min top (max x (top + 8 - (r0 + x) % m))
  let more := (r0 + x) % m - (8 + x) % m
  let stack := max (max least 8) ((S0 - (if seen.lowest < top then seen.lowest - more else seen.lowest) + 7) / 8 * 8)
  let g : Sig := ⟨entry, args, stack, false, clears, mxv, if clears || !keep then [] else untouched p entry, none, []⟩
  let aligns := [(nD, m, (r0 + m - stack % m) % m)]
  let mx := if mxv.isSome || x0.c.post.contains (.reg Loc.mxcsr, .inp 0) then [] else [Watch.reg Loc.mxcsr]
  let places ← inCells.mapM (watchPlace (g.pre1 nD))
  let x1 ← found p { entry, regions := g.regions1 nD, aligns, nArg := places.length, pub := [], outs := [], steps := 0,
                     pre := g.pre1 nD ++ places.mapIdx (fun i pl => (pl, .inp i)), uses := [] }
  let outCells := (ia.filter (·.1.out)).flatMap fun a => cellsOf (argReg a.2) a.1.size
  let x2 ← (infer p { entry, regions := g.regions2 nD, aligns, pre := g.pre1 nD, ins := inCells ++ mx,
                      outs := some (outCells ++ st), uses }).mapError ("function: " ++ ·)
  pure ⟨g, m, r0, top - (S0 - stack), x1.job, x2.job⟩

/-- Not trusted: the wrapper around the job `NAME_body`. -/
def findEntry (p : Program) (jobs : List (String × Job)) (name : String) (args : List Arg) (stack : Nat) : Except String Entry := do
  let some body := jobs.lookup (name ++ "_body") | throw s!"no job for {name}"
  let some entry := p.labels.lookup name | throw s!"no label {name}"
  inferApart p entry args [⟨0, body.u.c, 0, body.u.nOut⟩] stack

/-- The public functions (symbol, arguments, stack) are safe, by the jobs of the text. -/
def safeSearch (p : Program) (text : String) (entries : List (String × List Arg × Nat)) : Bool :=
  match findJobs { prog := p, dataLabels := [], notes := [], lines := [] } text with
  | .error e => dbgTrace e fun _ => false
  | .ok jobs =>
    checkAll p [] (jobs.map (·.2)) && entries.all fun x =>
      match findEntry p jobs x.1 x.2.1 x.2.2 with
      | .ok e => Top.check p x.1 x.2.1 x.2.2 ⟨jobs.map (·.2), e⟩
      | .error e => dbgTrace e fun _ => false

/-- The jobs and wrappers are given. -/
def safeGiven (p : Program) (entries : List (String × List Arg × Nat)) (r : List Job × List (String × Entry)) : Bool :=
  checkAll p [] r.1 && entries.all fun x => Top.check p x.1 x.2.1 x.2.2 ⟨r.1, (r.2.lookup x.1).getD default⟩

/-- Jobs and wrappers to check instead of the search: none here.  No proof rests on them. -/
def safeRecorded (_p : Program) (_text : String) (_entries : List (String × List Arg × Nat)) : List Job × List (String × Entry) :=
  ([], [])

/-- The public functions (symbol, arguments, stack) are safe, by the jobs of the text, or by recorded ones. -/
def safeLibrary (p : Program) (text : String) (entries : List (String × List Arg × Nat)) : Bool :=
  safeSearch p text entries || safeGiven p entries (safeRecorded p text entries)

/-- The function at the symbol returns for all contents of its buffers, as the convention demands, and keeps to its
buffers and to the given number of bytes of stack. -/
def SafePublic (env : Env) (p : Program) (name : String) (args : List Arg) (stack : Nat) : Prop :=
  ∃ entry, p.labels.lookup name = some entry ∧ SysVCall env p (publicSig entry args stack) fun _ _ _ => True

end Isa.Safe
