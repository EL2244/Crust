import NistP.Small.Rust.Watch
import NistP.Small.Check.Prep
/-! # Controls: the checks refuse the crate with a fault.  Each text gets the curve that its own Curve::new makes. -/
namespace NistP.Small.Rust.Faults
open NistP.Edge NistP.Small.Text

/-- The text with change i of faults.txt: "~a b" replaces the lines from a up to b by those that follow. -/
def changed (text : String) (i : ℕ) : String := Id.run do
  let old := (text.splitOn "\n").toArray
  let mut (out, next) := (#[], 0)
  for l in ((((include_str "faults.txt").splitOn "~fault\n").getD (i + 1) "").splitOn "\n").dropLast do
    if l.startsWith "~" then
      let x := ((l.drop 1).toString.splitOn " ").map (·.toNat!)
      out := out ++ old.extract next x[0]!; next := x[1]!
    else out := out.push l
  return "\n".intercalate (out ++ old.extract next old.size).toList

/-- The status, the curve and the store that Curve::new leaves in text t -/
def new (b : Build) (cpu : ℕ) (t : String) := let f := s!"fastp_run_{b.field}"; made (b.crate (maker (b.D cpu).form.size cpu b.pad f) t) "fastp_new" (ownWords + 1 + storeWords)
/-- The text is changed and is read, and its Curve::new does not end. -/
def unmade (b : Build) (i cpu : ℕ) : Bool := let t := changed b.lowered i; t != b.lowered && !(Llvm.read t 0 fun _ _ => none).1.funcs.isEmpty && !(b.crate (fun _ => "") t).funcs.isEmpty && (new b cpu t).isNone

/-- Whether case a passes; nothing if the text is unchanged or makes no curve, or, for time and Watch, if its calls do not end. -/
def judged (b : Build) (free : List ℕ) (passes : Program → ℕ → ℕ → ℕ → Bool) (builds forgets : Program → ℕ → ℕ → Bool) (i cpu a n : ℕ) : Option Bool := do
  let (t, D, f, crate, pad) := (changed b.lowered i, b.D cpu, s!"fastp_run_{b.field}", b.crate, b.pad)
  guard (t != b.lowered)
  let 0 :: l ← new b cpu t | none
  let (c, p) := (l.take ownWords, (l.drop ownWords).take (b.head cpu).2.length)
  let call (a : ℕ) (shown : Bool) (more := 0) := crate (fun o => caller D c p pad 3 a n shown o more ++ shim f (runsFor D a (min n D.form.size)) free (paces D cpu a)) t
  let watch (a : ℕ) (mode : Watch.Mode) : Option Bool := do
    let P := Watch.rust b cpu a n mode t (c, p)
    guard (Watch.ending b cpu a n mode P)
    pure (Watch.passes b cpu a n mode P)
  if 60 ≤ a then return ← watch (a - 60) .unfit
  if 50 ≤ a then return ← watch (a - 50) .known
  if 40 ≤ a then
    let (b, a) := ({ b with head := fun _ => (c, p) }, a - 40)
    guard (b.ending cpu a n (b.text cpu a n t))
    return b.passes cpu a n (b.text cpu a n t)
  if 30 ≤ a then return ← watch (a - 30) .derived
  if 20 ≤ a then return passes (call (a - 20) false 9) cpu (a - 20) n
  if 10 ≤ a then return ← watch (a - 10) .kept
  pure (if a < 6 then passes (call a false) cpu a n else if a < 8 then builds (crate (fun o => preparer D c p pad 3 (3 * (a - 6)) o ++ Prep.shim D f (3 * (a - 6)) free (Prep.paceOf cpu)) t) cpu (3 * (a - 6)) else forgets (call 2 true) cpu n)

end NistP.Small.Rust.Faults
