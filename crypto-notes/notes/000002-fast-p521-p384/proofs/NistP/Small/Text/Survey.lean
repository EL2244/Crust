import NistP.Small.Text.Kernel
import NistP.Kernel.For.Plan
/-! # What the checks on paths are given, found on samples (a search) -/
namespace NistP.Small.Text
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym NistP.SmallBase.Trace
open Isa.Sym (Trie)

abbrev Stocks := Atoms × List Law × List Known
def survey (l : List Plot.Sample) : Stocks := (Plot.survey l).getD ({}, [], [])

def tree (K : Consts) (a n : ℕ) (look : SmallBase.Trace.Atom → Option ℕ) (S : Sig (Option Poly) (Option DT)) (early : Bool) : BT := BT.of look (Expect.api (Expect.lift (Expect.cap S)) K a n early)
def plain (look : SmallBase.Trace.Atom → Option ℕ) : RTree (Option DT) → Option (ℕ × List (Option DT))
  | .ret n v => some (bitsAny look n 0, v)
  | _ => none

def overSurvey (D : Dump) (hunt : ℕ → ℕ → Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Trie (ℕ × List Lane)) (inl : Trie Fn) (jobs : List Job) (r : ℕ) (l : List (Program × ℕ × ℕ)) : Stocks :=
  survey <| l.map fun (P, a, l) => let n := min l D.form.size
    .mk (hunt a n) (context {} le means .nil (keyed (infos D n r)) .nil) (·.ok inl 4 means) (givenOver D a n) (pathEnv P rules (taken a (jobs.map (·.sum) ++ outsides D n r)) (entry D a l)) (entry D a l)
      fun look S => ((tree D.consts a n look S false).paths, overAims a (outBytes D.form.size a) (bitsAny look (Expect.fine S) 0) (tree D.consts a n look S true) (tree D.consts a n look S false))

/-- calls: program, function, length; runs and writers: the programs with their drivers -/
def portableSurvey (D : Dump) (hunt : ℕ → ℕ → Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Trie (ℕ × List Lane)) (inl : Trie Fn) (jobs : List Job) (calls : List (Program × ℕ × ℕ))
    (runs writers : List (Program × ℕ)) : Stocks :=
  let c := context {} le means .nil .nil .nil
  let sums := jobs.map (·.sum)
  survey <| List.flatten [
    calls.map fun (P, a, l) => let n := min l D.form.size; .mk (hunt a n) c (·.ok inl 4 means) (given D a n) (pathEnv P rules (taken a sums) (entry D a l)) (entry D a l) fun look S =>
      ((tree (D.consts true) a n look S false).paths, portableAims a (outBytes D.form.size a) D.form.size (D.constant 4) (tree (D.consts true) a n look S true) (tree (D.consts true) a n look S false)),
    runs.map fun (P, i) => .mk (hunt 0 0) c (·.ok inl 4 means) (D.run i).given (pathEnv P rules sums (whole (D.run i) i 0)) (whole (D.run i) i 0) fun look S =>
      ([[]], runAims (D.run i).want (if i = 3 then [.data 0 [0]] else (D.run i).want) (plain look (Expect.program S (D.consts true) i)) (if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else []) D.form.size (D.constant 4)),
    writers.map fun (P, i) => .mk (hunt 0 0) c (·.ok inl 4 means) D.writer.given (pathEnv P rules sums (writes D i)) (writes D i) fun look S =>
      ([[]], writerAims (entriesWant D i) (plain look (Expect.writer S D.consts i)))]

/-! The checks with compiled code, for the controls -/
def passes (s : Stocks) : Bool := s.1.size != 0
def callPasses (P : Program) (D : Dump) (T : Table) (jobs : List Job) (le : ℕ → ℕ → Bool) (ms : Array (List Lane)) (z : Aids) (a l : ℕ) : Bool :=
  passes (portableSurvey D (fun a n => { D, z, seam := 0, pub := fun _ => 0, size := sizes D a n }) le (keyed ((List.range T.length).map fun i => (i, width T i, ms.getD i [])))
    (pickTable [z.failed, z.status, z.byte, z.mark, z.table].contains T 0) jobs [(P, a, l)] [] [])
def overPasses (P : Program) (D : Dump) (T : Table) (parts : List Fn) (jobs : List Job) (z : Aids) (lanes : List (ℕ × ℕ × List Lane)) (le : ℕ → ℕ → Bool) (a l : ℕ) : Bool :=
  unitsOk P T jobs && passes (overSurvey D (fun a n => { D, z, seam := T.length, pub := let w := (tableWords D a).2.1; fun key => 72 + key * w, size := sizes D a n }) le (keyed lanes)
    (pickTable (fun i => T.length ≤ i || [z.failed, z.status, z.byte, z.mark].contains i) (T ++ parts.map some) 0) jobs (T.length + parts.length) [(P, a, l)])

def zerosOf (set : ℕ) (memIn : List ℕ) (ws : List Way) : Zeros :=
  let w := ws.headD default
  let p := Plot.Path.of w.rev
  ⟨w.rev.zipIdx.filterMap fun
    | ((i, .app f l k), d) => if f == set && l.all (· == .c 0) then (Plot.lawOf p.body (p.own w.base) ⟨.const [], [], Plot.nodes' i k⟩ false).map fun x => (x.1, x.2.1, [d]) else none
    | _ => none, Plot.ropeOf (memIn.map Isa.Atom.n).toArray⟩

def leftPaths (D : Dump) (a n : ℕ) : List (List (List Bool)) :=
  let l := Expect.paths (Expect.api unit D.consts a n)
  [l.flatMap fun π => if settledAt D a n π then [π] else [π ++ [true], π ++ [false]], l]
def leftPasses (P : Program) (D : Dump) (sums : List Sum) (a n : ℕ) (but : ℕ → Bool) : Bool :=
  runWays P rules sums (entry D a n true) (leftPaths D a n) Plot.fan (fans 27 (cellsOf (outBytes D.form.size a)) but fun _ => true)
def refusalPasses (P : Program) (D : Dump) (a n : ℕ) : Bool :=
  runWays P rules [] (entry D a n) [[[]]] (fun _ => ()) (refusing (72 + (tableWords D a).1 + (tableWords D a).2.1 + (tableWords D a).2.2) (outBytes D.form.size a))
def clearingPasses (P : Program) (T : Table) (jobs : List Job) (set : ℕ) (r : Run) (i : ℕ) : Bool :=
  runWays P rules (jobs.map (·.sum)) (whole r i 0) [[[]]] (zerosOf set r.memIn) (clearing (pickTable (· == set) T 0) r.memIn (cellsOf r.out))

end NistP.Small.Text
