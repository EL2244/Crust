import OnBinary.Lifted
import Signer.JoinCode
import Fast
import Fips.KeccakFast
/-! Runs the simulation of leakage that the reductions contain (addLeak, then toMachine) on calls of the binaries under Keccak, compares
the result with the events of the processor model, and prints the cost. Arguments: x64 or a64, the number of keys, and
again for the transformers as they are defined, without the tables of checked procedures and decoded operations. A line shows: call, verdict, reveals and replies, blocks of
64 bytes hashed by the call and by the erased run, work of the erased run (erasedWork), its events, events and words of the machine, and
milliseconds for the model, the erased run and the transformers. -/
open MlDsa MlDsa.Processor MlDsa.Signer Skel
open OnProgram (entry)

namespace Cost
/-- f, with a table of some of its values. -/
def tabled {α : Type} (f : Nat → α) (t : List (Nat × α)) (k : Nat) : α := match t.lookup k with | some v => v | none => f k
theorem tabled_eq {α : Type} (f : Nat → α) (l : List Nat) : tabled f (l.map fun k => (k, f k)) = f := by
  funext k
  unfold tabled
  split
  · next v e =>
    obtain ⟨a, b, z, -⟩ := List.lookup_eq_some_iff.1 e
    obtain ⟨j, -, y⟩ := List.mem_map.1 (z ▸ List.mem_append_right a List.mem_cons_self : (k, v) ∈ l.map fun k => (k, f k))
    cases y; rfl
  · rfl
section
open Small
/-- Data.leaks, with G for the leakage of the procedures. As it is defined, it runs lowering and validator again at each call of a procedure. -/
def leaksBy (D : Data) (G : Nat → Option Frag) (e : Entry) (P : Small.Place) : Tr :=
  let (p, vec) := (entry e, D.laid srcBin)
  match lowFn (D.cfg vec) true p, frameOf (D.cfg vec) true p.head p.body, D.tbl (Lang.key p.head.name), D.gate p.head with
  | some (_, flow), some (y, _), some i, some (g, a, ops) =>
    (flow (Dyn.enter ⟨P.code, P.io, 0, []⟩ P.work y P.arr) fun _ => .done).comp
      (entryLeak D.T P (onStack D.T p.head) g.w g.w' D.stack a ops (leaks D.T P.code G (D.outs P) (i.deep + 1) (Lang.key p.head.name)))
  | _, _, _, _ => .done
def data : Bool → Data | false => BinX64.data | true => BinA64.data
def frags (i : Bool) : Nat → Option Frag := (data i).frags ((data i).laid srcBin) srcBin
end
/-- The values of f below n, in an array. -/
def listed {α : Type} (f : Nat → α) (t : Array α) (k : Nat) : α := match t[k]? with | some v => v | none => f k
theorem listed_eq {α : Type} (f : Nat → α) (n : Nat) : listed f ((Array.range n).map f) = f := by
  funext k
  unfold listed
  split
  · next v e => simp only [Array.getElem?_map, Array.getElem?_range, Option.map_eq_some_iff] at e; grind
  · rfl
def showsBy (i : Bool) (ops : Nat → Option Small.Mop) (G : Nat → Option Small.Frag) : Trs Entry := Small.Bridge.Lift.shows (smallView i) ops (leaksBy (data i) G)
theorem shows_eq (keys : List Nat) (n i) : showsBy i (listed (binOps i) ((Array.range n).map (binOps i)))
    (tabled (frags i) (keys.map fun k => (k, frags i k))) = binShows entry i := by
  rw [tabled_eq, listed_eq]; cases i <;> rfl

/-- The events of the run from x, as Call.Runs gives them. -/
partial def runs (c : Call) (R : Rights) (code : Array (Option Fast.Known)) (x : Fast.Held) (acc : Array Ev) : Array Ev :=
  if x.rip.toNat = c.P.back then acc ++ c.last x.state else
  match Fast.move c R code KeccakFast.oracle x with
  | some (l, t) => runs c R code t (acc ++ l)
  | none => acc.push .fault

/-- A layout with some bytes between the ranges; gap moves the workspace. -/
def place (B : Binary Entry) (gap : Nat) (e : Entry) (lens : List Nat) : Place :=
  let up (a : Nat) := (a + 63) / 32 * 32
  let io := up (0x1000 + B.I.bytes.length)
  let (arr, top) := lens.foldl (fun (l, a) n => (l ++ [a], up (a + n))) ([], up (io + 128 + (B.entry e).2))
  let P : Place := ⟨0x1000, io, io + 64 + gap, arr, [7, 0x100, 0x110], 0x200, fun _ => 0⟩
  let args := (B.call entry e P (lens.map (.replicate · 0)) id true).args
  let set := (B.T.sp, up (top + B.I.stack) - if B.T.link = none then 8 else 0) :: B.T.link.toList.map (·, P.back) ++ B.T.args.zip args
  { P with regs := fun l => .ofNat 64 ((set.lookup l).getD (0x1234567 * l + 99)) }
/-- Flags, free registers and unused memory hold a function of the secrets, at the start and after each call out. -/
def shell (B : Binary Entry) (gap : Nat) : Shell Entry where
  place := place B gap
  start e ins :=
    let c := B.call entry e (place B gap e (ins.map (·.length))) ins id true
    let noise := ins.flatten.foldl (fun a b => (a * 31 + b) % 2 ^ 61) 1
    let fill (m : Array Nat) (a : Nat) (b : List Nat) := b.zipIdx.foldl (fun m x => m.setIfInBounds (a + x.2) x.1) m
    let words (m : Array Nat) (a : Nat) (b : List Nat) := b.zipIdx.foldl (fun m x => Small.store m (a + 8 * x.2) x.1 8) m
    let m := (Array.range (c.top + 256)).map fun a => (noise / 7 + a * a) % 256
    let m := words (words (fill m c.P.code c.I.bytes) c.P.io c.P.shell) (c.top + c.over) (c.args.drop c.T.args.length)
    let m := (c.P.arr.zip ins).foldl (fun m x => fill m x.1 x.2) (if c.T.link = none then words m c.top [c.P.back] else m)
    ⟨fun l => if l ∈ c.T.held ++ c.T.link.toList ++ c.T.args then c.P.regs l else .ofNat 64 (noise + l), fun a => .ofNat 8 (m.getD a.toNat 0),
      .ofNat 64 (c.P.code + c.entry)⟩
  junk _ ins s := let noise := (ins.map (·.getD 31 0 + 1)).prod + (ins.getD 2 []).getD 40 0
    { s with reg := fun l => s.reg l * 3 + .ofNat 64 noise, mem := fun a => s.mem a * 5 + .ofNat 8 noise }

/-- The tree that addLeak feeds. -/
def tree (c : Cmd) : Lang.Sim := Lang.eraseEntry (opened (entry c.entry)) [] (Join.msgOf c).nat (Join.skLen c) 32
theorem gives_lift {α : Type} {O : Lang.Oracle} {h : Cmd → Ans} (e : ∀ p, h (.xof p) = .y (O p)) (U : Orc α) (v) (g : Gives O U v) :
    Gives h (lift U) v := by
  induction U with
  | ret => exact g
  | ask p k ih => rw [lift, Gives, e]; exact ih _ g
  | coin => exact g
theorem tree_gives {O : Lang.Oracle} {h : Cmd → Ans} (e : ∀ p, h (.xof p) = .y (O p)) {c : Cmd} (hc : Join.isCall c) {x l} (z : h c = .seen (x :: l)) :
    Gives h (addLeak (fun e => opened (entry e)) () c) (.seen ((tree c).feedO O (x :: l)).1, ()) := by
  have k : ∀ T : Lang.Sim, Gives h (.ask c (Join.erased T)) (.seen (T.feedO O (x :: l)).1, ()) := fun T => by
    rw [Gives, z]; exact (gives_lift e _ _ (Lang.feedP_gives O T (x :: l))).map fun r => (Ans.seen r.1, ())
  exact Join.addLeak_call (code := fun e => opened (entry e)) () hc ▸ k (tree c)
/-- The feed with a count of its queries. As a Prog it costs a factor of the number of queries more, since each query passes all pending binds. -/
def erased (c : Cmd) (l : List Ev) : Ans × Nat :=
  let r := ((tree c).feed (m := StateM (KeccakFast.Cache × Nat)) (fun q (h, n) => let (y, h) := h.ask q; (y, h, n + 1)) l).run ({}, 0)
  (.seen r.1.1, r.2.2)
def flat : Ev → Nat × List Nat
  | .leak l => (0, l) | .hash d l n => (1, d.ctorIdx :: n :: l) | .reveal l => (2, l) | .reply a b => (3, a.length :: a ++ b) | .fault => (4, [])
def seen : Ans → List Ev | .seen l => l | _ => []
def same (a b : List Ev) : Bool := a.length == b.length && (a.zip b).all fun x => flat x.1 == flat x.2
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t ← IO.monoMsNow; let x ← IO.lazyPure f; pure (x, (← IO.monoMsNow) - t)
def words : Ev → List Nat | .reveal w => w | _ => []

/-- One call: the reply, and whether the simulation gives the events of the model and the controls differ. -/
def call (i : Bool) (ops : Nat → Option Small.Mop) (G : Nat → Option Small.Frag) (name : String) (cmd : Cmd) (ins : List Bytes) (controls : Bool) : IO ((Bytes × Bytes) × Bool) := do
  let (B, e) := (signer entry i, cmd.entry)
  let H := shell B 0
  let c := H.call B entry e ins
  let s := H.start e ins
  let code := Fast.table c s
  let model (code : Array (Option Fast.Known)) := (runs c c.rights code (Fast.hold (c.top + 256) s) #[]).toList
  let (real, t0) ← timed fun _ => model code
  let marks := (Lang.noLeak real).map outside
  let machine (H : Shell Entry) (a : Ans) := seen (toMachine (fun _ => showsBy i ops G) () (cmd, i, H) a).1
  let ((a, asks), t1) ← timed fun _ => erased cmd marks
  let (u, t2) ← timed fun _ => machine H a
  let real' := real.map outside
  let ok := same u real' && !real.any (·.isFault)
  let hashed := (real'.map fun | .hash _ _ n => (n + 63) / 64 | _ => 0).sum
  let work := (opened (entry e)).erasedWork KeccakFast.oracle (ins.take 2 ++ (ins.drop 2).map (.replicate ·.length 0)) (marks.map words)
  IO.println s!"{name} {if ok then "same" else "DIFFERENT"} {marks.length} {hashed} {asks} {work} {(seen a).length} {u.length} {(u.map (flat · |>.2.length)).sum} {t0} {t1} {t2}"
  (← IO.getStdout).flush
  unless controls do return (reply real, ok)
  let moved := same (machine (shell B 16) a) real'
  let other := match marks with | .reveal (x :: w) :: l => .reveal ((x ^^^ 1) :: w) :: l | l => l
  let changed := same (machine H (erased cmd other).1) real'
  let planted := e = .keygen && same u ((model (code.mapIdx fun k x => if ops k matches some (.alu .mul 32 ..) then x.map fun y => { y with μ.leaks := [.reg c.T.res] } else x)).map outside)
  IO.println s!"control {name}: another place {if moved then "SAME" else "differs"}, another first reveal {if changed then "SAME" else "differs"}"
  if e = .keygen then IO.println s!"control {name}: a machine that shows a register at products of 32 bits {if planted then "SAME" else "differs"}"
  return (reply real, ok && !moved && !changed && !planted)
end Cost

def main (args : List String) : IO UInt32 := do
  let i := args[0]! = "a64"
  let again := args.contains "again"
  let keys := if again then [] else (Small.srcBin.E ++ Small.srcBin.L).map (·.1) ++ [1, 2] ++ Small.srcBin.H.map (·.1)
  let (table, t) ← Cost.timed fun _ => keys.map fun k => (k, Cost.frags i k)
  let G := Cost.tabled (Cost.frags i) table
  let (image, _) ← Cost.timed fun _ => (binImage i).bytes.toArray
  let op := Small.Bridge.Lift.op (smallTarget i) image
  let (decoded, _) ← Cost.timed fun _ => (Array.range (if again then 0 else image.size)).map op
  let ops := Cost.listed op decoded
  IO.println s!"check of {keys.length} procedures {t}"
  let mut good := true
  for k in [0:args[1]!.toNat!] do
    let noise (n j : Nat) := KeccakFast.bytes .shake256 [k, j] n
    let ((_, sk), ok) ← Cost.call i ops G "keygen" .make [[], [], [], noise 32 0] (k = 0 && !again)
    good := good && ok
    for (name, quick, ext, n) in [("sign", false, false, 66), ("quick", true, false, 66), ("sign_mu", false, true, 64), ("quick_mu", true, true, 64),
        ("quick_long", true, false, 65536)].take (if again then 1 else 5) do
      let (msg, rnd) := (noise n 1, noise 32 2)
      let (_, ok) ← Cost.call i ops G name (.sign 0 quick ext (msg.map (.ofNat 256)) fun j => .ofNat 256 (rnd.getD j 0)) [[], msg, sk, rnd]
        (k = 0 && name = "quick")
      good := good && ok
  return if good then 0 else 1
