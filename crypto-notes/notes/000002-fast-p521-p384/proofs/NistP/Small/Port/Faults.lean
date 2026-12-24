import NistP.Small.Port.Clears
import NistP.Small.Port.Returns
import NistP.Small.Port.Watch
import NistP.Small.Port.Steady
import NistP.Small.Port.Main384
import NistP.Small.Port.Main521
/-! # Controls: the checks refuse the portable code with a fault.  Each text gets the curve that its own Curve::new makes. -/
namespace NistP.Small.Port.Faults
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

/-- Whether the units have the forms that Port.program asks for, and use addresses as Rust.blind allows; if not, the program is empty. -/
def shaped (i : ℕ) (b := "x86") : Bool := let t := changed (lowered b) i; fit t "384" 6 && Rust.blind t ((units "384" 6).map (·.2.1)) != ""

/-- The text is changed and has the forms asked for, and its Curve::new fails. -/
def unmade (i : ℕ) (b := "x86") : Bool := let t := changed (lowered b) i
  t != lowered b && fit t "384" 6 && Rust.blind t ((units "384" 6).map (·.2.1)) != "" &&
    (Rust.made (idle (R384.crate b 0 (Rust.maker 48 0 5 "fastp_none") fun _ => t)) "fastp_new" ((Rust.ownWords + 1) + Rust.storeWords)).all (·.head? != some 0)

/-- The one entry of the table for the start becomes a call of fetch (a search). -/
def started (L first fetch : ℕ) (g : Isa.Fn) : Isa.Fn := Id.run do
  let mut place : Array ℕ := Array.range g.nIn
  let mut (next, out) := (g.nIn, #[])
  for s in g.body do
    let move : Isa.Atom → Isa.Atom := fun | .n i => .n place[i]! | a => a
    let t : Isa.Stmt := match s with
      | .op o a b c => .op o (move a) (move b) (move c)
      | .cat l => .cat (l.map fun x => { x with src := move x.src })
      | .sel x l => .sel (move x) (l.map move)
      | .app f l k => .app f (l.map move) k
      | .assert a => .assert (move a)
    if let .app f l@(.n e :: _) k := t then if first ≤ e && e < g.nIn && l.length == L + 1 && k == L then
      out := out ++ #[.app fetch ((List.range' (e - L) (2 * L)).map .n ++ l.drop L) (2 * L), .app f ((List.range' (next + L) L).map .n ++ l.drop L) L]
      for j in [0:2 * L] do place := place.set! (e - L + j) (next + j)
      place := place ++ Array.range' (next + 2 * L) L; next := next + 3 * L; continue
    out := out.push t
    place := place ++ Array.range' next s.width
    next := next + s.width
  return ⟨g.nIn, out.toList, g.outs.map fun | .n i => .n place[i]! | a => a⟩
def passes (P : Program) (D : Dump) (T : Word.Table) (jobs : List Edge.Sym.Job) (le : ℕ → ℕ → Bool) (ms : Array (List Lane)) (z : Aids) (fetch : ℕ → ℕ) (a n : ℕ) : Bool :=
  let (L, first) := (D.form.limbs, 72 + (tableWords D a).1)
  let ms := ms.map (·.map fun (L : Lane) => { L with ins := L.ins.map fun | Arg.bits d 0 64 => Arg.bits d 0 33 | a => a })      -- this checker knows a digit in 33 bits at most
  callOk P D T jobs le ms z (started L first (fetch 1) ∘ tidy L first fetch) (fun i => [1, 128, 256].any (fetch · == i)) a n

/-- The caller with a public word in W[26] -/
def muted (driver : String) : String := driver.replace "  int status = (int)" "  int status = 0;\n  W[26] = 0;\n  status = (int)"

/-- Whether case a passes; nothing if the text is unchanged or makes no curve. -/
def judged384 (i a n : ℕ) (b := "x86") (as : String → String := id) : Option Bool := do
  let (b, a) := if a > 20 then ("a64", a - 20) else (b, a)
  let edit := (changed · i)
  guard (edit (lowered b) != lowered b)
  let 0 :: l ← Rust.made (idle (R384.crate b 0 (Rust.maker 48 0 5 "fastp_none") edit)) "fastp_new" ((Rust.ownWords + 1) + Rust.storeWords) | none
  let (c, p) := (l.take Rust.ownWords, (l.drop Rust.ownWords).take (R384.image b 0).2.length)
  let call (a : ℕ) (shown := false) := (as <| Rust.caller C384.portable384 c p 5 3 a n shown ·)
  pure <| match a with
    | 6 | 7 => R384.builds (R384.crate b 0 (Rust.preparer C384.portable384 c p 5 3 (3 * (a - 6))) edit) (3 * (a - 6))
    | 8 => textForgets (R384.crate b 0 (call 2 true) edit) C384.portable384 R384.T R384.jobs.2 2 n
    | 9 => steadyOk (R384.whole b 0 (call 2) (Llvm.carried ∘ edit)) C384.portable384 2 n
    | 17 | 18 | 19 => let a := [0, 1, 5][a - 17]!; steadyOk (R384.whole b 0 (call a) (Llvm.carried ∘ edit)) C384.portable384 a n
    | 10 => R384.makes (R384.crate b 0 (Init.maker C384.portable384 0 5 p.length) edit) (c, p)
    | 11 => clearsOk (R384.crate b 0 (call 1 true) edit) R384.T R384.jobs.2 (Text.entry C384.portable384 1 0 true) ecdhPaths (afterEcdh C384.portable384) []
    | 12 => clearsOk (R384.crate b 0 (showing C384.portable384 c p 5 3) edit) R384.T R384.jobs.2 (shownPeer C384.portable384) Prep.paths (afterPeer C384.portable384 5) (asBefore C384.portable384 5)
    | 13 => clearsOk (R384.crate b 0 (prepared C384.portable384 c p 5 3 true) edit) R384.T R384.jobs.2 (Text.entry C384.portable384 5 0 true) [[true], [false]] (afterPrepared C384.portable384 true) []
    | 14 => leavesOk (R384.crate b 0 (seeded C384.portable384 c p 5 3) edit) R384.T R384.jobs.2 (Text.entry C384.portable384 1 0 true) ecdhPaths 27 (workOut C384.portable384 1) fun j => j < Seam.words C384.portable384 2 || Rust.onceWords + fieldAt ≤ j && j < Rust.onceWords + memoryWords
    | 15 => leavesOk (R384.crate b 0 (prepared C384.portable384 c p 5 3 true) edit) R384.T R384.jobs.2 (Text.entry C384.portable384 5 0 true) [[true], [false]] (workIn C384.portable384 5) (workOut C384.portable384 5) fun _ => false
    | 16 => leavesOk (R384.crate b 0 (seededPeer C384.portable384 c p 5 3) edit) R384.T R384.jobs.2 (peerEntry C384.portable384) Prep.paths 4 (Seam.words C384.portable384 3 + 18) fun _ => false
    | _ => passes (R384.crate b 0 (call a) edit) C384.portable384 R384.T R384.jobs.2 format384.le R384.ms R384.aids R384.fetch a n
def judged521 (i a n : ℕ) (b := "x86") (as : String → String := id) : Option Bool := do
  let (b, a) := if a > 20 then ("a64", a - 20) else (b, a)
  let edit := (changed · i)
  guard (edit (lowered b) != lowered b)
  let 0 :: l ← Rust.made (idle (R521.crate b 0 (Rust.maker 66 0 5 "fastp_none") edit)) "fastp_new" ((Rust.ownWords + 1) + Rust.storeWords) | none
  let (c, p) := (l.take Rust.ownWords, (l.drop Rust.ownWords).take (R521.image b 0).2.length)
  let call (a : ℕ) (shown := false) := (as <| Rust.caller C521.portable521 c p 5 3 a n shown ·)
  pure <| match a with
    | 6 | 7 => R521.builds (R521.crate b 0 (Rust.preparer C521.portable521 c p 5 3 (3 * (a - 6))) edit) (3 * (a - 6))
    | 8 => textForgets (R521.crate b 0 (call 2 true) edit) C521.portable521 R521.T R521.jobs.2 2 n
    | 9 => steadyOk (R521.whole b 0 (call 2) (Llvm.carried ∘ edit)) C521.portable521 2 n
    | 17 | 18 | 19 => let a := [0, 1, 5][a - 17]!; steadyOk (R521.whole b 0 (call a) (Llvm.carried ∘ edit)) C521.portable521 a n
    | 10 => R521.makes (R521.crate b 0 (Init.maker C521.portable521 0 5 p.length) edit) (c, p)
    | 11 => clearsOk (R521.crate b 0 (call 1 true) edit) R521.T R521.jobs.2 (Text.entry C521.portable521 1 0 true) ecdhPaths (afterEcdh C521.portable521) []
    | 12 => clearsOk (R521.crate b 0 (showing C521.portable521 c p 5 3) edit) R521.T R521.jobs.2 (shownPeer C521.portable521) Prep.paths (afterPeer C521.portable521 5) (asBefore C521.portable521 5)
    | 13 => clearsOk (R521.crate b 0 (prepared C521.portable521 c p 5 3 true) edit) R521.T R521.jobs.2 (Text.entry C521.portable521 5 0 true) [[true], [false]] (afterPrepared C521.portable521 true) []
    | 14 => leavesOk (R521.crate b 0 (seeded C521.portable521 c p 5 3) edit) R521.T R521.jobs.2 (Text.entry C521.portable521 1 0 true) ecdhPaths 27 (workOut C521.portable521 1) fun j => j < Seam.words C521.portable521 2 || Rust.onceWords + fieldAt ≤ j && j < Rust.onceWords + memoryWords
    | 15 => leavesOk (R521.crate b 0 (prepared C521.portable521 c p 5 3 true) edit) R521.T R521.jobs.2 (Text.entry C521.portable521 5 0 true) [[true], [false]] (workIn C521.portable521 5) (workOut C521.portable521 5) fun _ => false
    | 16 => leavesOk (R521.crate b 0 (seededPeer C521.portable521 c p 5 3) edit) R521.T R521.jobs.2 (peerEntry C521.portable521) Prep.paths 4 (Seam.words C521.portable521 3 + 18) fun _ => false
    | _ => passes (R521.crate b 0 (call a) edit) C521.portable521 R521.T R521.jobs.2 format521.le R521.ms R521.aids R521.fetch a n

/-- Whether function a passes Watch; nothing if the text is unchanged, makes no curve, or its calls do not end. -/
def watched (i a n : ℕ) (mode : Watch.Mode) : Option Bool := do
  let (b, edit) := (build384 "x86", (changed · i))
  guard (edit b.lowered != b.lowered)
  let 0 :: l ← Rust.made (idle (R384.crate "x86" 0 (Rust.maker 48 0 5 "fastp_none") edit)) "fastp_new" ((Rust.ownWords + 1) + Rust.storeWords) | none
  let P := Watch.rust b 0 a n mode (edit b.lowered) (l.take Rust.ownWords, (l.drop Rust.ownWords).take (b.head 0).2.length)
  guard (Watch.ending b 0 a n .kept P)
  pure (Watch.passes b 0 a n mode P)

/-- Whether function a returns what its run gave; nothing if the text is unchanged or makes no curve. -/
def returning (i a n : ℕ) : Option Bool := do
  let edit := (changed · i)
  guard (edit (lowered "x86") != lowered "x86")
  let 0 :: l ← Rust.made (idle (R384.crate "x86" 0 (Rust.maker 48 0 5 "fastp_none") edit)) "fastp_new" ((Rust.ownWords + 1) + Rust.storeWords) | none
  pure (returnsOk (noting (R384.crate "x86" 0 (noted C384.portable384 (l.take Rust.ownWords) ((l.drop Rust.ownWords).take (R384.image "x86" 0).2.length) 5 3 a n) edit)) C384.portable384 R384.T R384.jobs.2 a n)

/-- with local objects born as bytes 0xa5, and undef as such, public_key and sign pass as well. -/
#control junk : ([(0, 0), (2, 48)].all fun c => passes (R384.crate "x86" 0 (Rust.caller C384.portable384 (R384.image "x86" 0).1 (R384.image "x86" 0).2 5 3 c.1 c.2) id 165) C384.portable384 R384.T R384.jobs.2 format384.le R384.ms R384.aids R384.fetch c.1 c.2) = true

end NistP.Small.Port.Faults
