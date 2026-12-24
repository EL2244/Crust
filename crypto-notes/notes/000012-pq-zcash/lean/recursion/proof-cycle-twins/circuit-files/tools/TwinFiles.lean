import TwinCircuits.RegistryEnds
import tools.Parts
import tools.PoolAdvice
import tools.FrameAdvice
import tools.Setting
/-! Twin files made from the fixed files, with the advice that the tests read. The tests do not trust any of it. -/
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
namespace Tools
open CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.BackendDecider RecursiveGate TwinCircuits TwinCircuits.FileTests RecursiveVerifier
def byId {α} (d : α) (l : List (Nat × α)) (i : Nat) : α := (l.lookup i).getD d
/-- values by id, each computed once -/
structure Tab (α : Type) where (d : α) (l : List (Nat × α))
instance {α} : CoeFun (Tab α) fun _ => Nat → α := ⟨fun t => byId t.d t.l⟩
@[noinline] def each {α} (d : α) (l : List Nat) (f : Nat → α) : Tab α := let t := l.map fun i => (i, Task.spawn fun _ => f i); ⟨d, t.map fun x => (x.1, x.2.get)⟩
/-- the fixed files and their advice, as the recursive design's check loads them -/
structure Fixed where
  z : DerivationTables.Fs
  ct : Nat → CarryBlocks.Ct
  t : Nat → Trace
  sv : AdQ
  key : LedgerRules.ChainCircuits.W4
def wideCt (b : Nat → ByteArray) : Tab CarryBlocks.Ct := let ct := each {} [16, 17, 18] fun i => CarryBlocks.ctAdv (b i); ⟨fun _ => none, ct.l.map fun x => (x.1, fun j => x.2[j]?)⟩
def loadFixed [DerivationTables.Shp] (c : CompiledCircuits.Cfg) (dir : String) : IO Fixed := do
  let rd := fun (x : String) => IO.FS.readBinFile s!"{dir}/{x}"
  let b := byId .empty (← ids.mapM fun i => do pure (i, ← rd s!"c.{i}")); let a0 ← readAdv dir 0; let a := byId a0 (← ids.mapM fun i => do pure (i, ← readAdv dir i))
  let t := byId (readTrace false .empty) (← ids.mapM fun i => do pure (i, readTrace (DerivationTables.wide i) (← rd s!"t.{i}")))
  let f := each noAd ids fun i => frameAd (t i) (frameStm c i); let v := each noAd.2 ids fun i => if kids i = [] then noAd.2 else textLay (t i) (textOf i)
  let ct := wideCt b
  pure ⟨⟨← rd "k", b, adP a f v fun i => (t i).xb, adC a⟩, ct, t, (a 3).inner, of4 (words (← rd "key"))⟩
/-- f is called on the place of every entry's column, in words from the start of the file -/
@[specialize] def foldCols {σ} (b : ByteArray) (f : σ → Nat → Nat → σ) (s : σ) : σ := let O := offs b
  (List.range 64).foldl (fun s q => let o := O[q]!; let r := wd b o; Nat.fold (wd b (o + 1)) (fun e _ s => f s q (o + 2 + r + 4 * e)) s) s
/-- the file with its columns renamed; columns are counted from the zone's end -/
def move (ν : Nat → Nat) (b : ByteArray) : ByteArray := let z := 256 * wd b 1
  foldCols b (fun y _ p => let c := wd b p - z; let d := ν c; if d = c then y else (List.range 4).foldl (fun y j => y.set! (8 * p + j) ((d + z) >>> (8 * j)).toUInt8) y) b
/-- the columns that some row reads, in any copy -/
def readCols (b : ByteArray) (cap : Nat) : ByteArray := let z := 256 * wd b 1; let k := nc b; let t := wd b 5
  foldCols b (fun m q p => let c := wd b p; if q < 32 ∧ t ≤ c / 256 then Nat.fold k (fun n _ m => m.set! (c - z + 256 * n) 1) m else m.set! (c - z) 1) ⟨.replicate (256 * cap) 0⟩
/-- Extra words for the columns l: words from lo to hi of a block that nothing reads, at the same place in every copy. -/
def extra (b : ByteArray) (cap lo hi : Nat) (used : ByteArray) (l : List Nat) : Std.HashMap Nat Nat := Id.run do
  let k := nc b; let t := if k = 1 then cap else wd b 5 - wd b 1
  let mut M : Std.HashMap Nat Nat := {}; let mut p := lo; let mut q := 256 * t + lo
  for c in l do
    if c / 256 < t then
      while used.get! p = 1 ∨ hi ≤ p % 256 do p := if hi ≤ p % 256 then 256 * (p / 256 + 1) + lo else p + 1
      M := M.insert c p; p := p + 1
    else
      let n := (c / 256 - t) % k; let c0 := c - 256 * n
      if !M.contains c0 then
        while hi ≤ q % 256 ∨ (List.range k).any (fun n => used.get! (q + 256 * n) = 1) do q := if hi ≤ q % 256 then 256 * (q / 256 + k) + lo else q + 1
        M := M.insert c0 q; q := q + 1
      M := M.insert c (M[c0]! + 256 * n)
  pure M
/-- The map ν for one circuit, and the advice on the text with gates. -/
def gateWords (b : ByteArray) (cap : Nat) (wide : Bool) (t : Trace) (s : NodeText.S) (used : ByteArray) : Std.HashMap Nat Nat × GenericNodeText.AdC :=
  let a := genericAd t s; let l := (gts s).flatMap fun g => (g.1.zip g.2.1).map fun x => (col a.var x.1, vn x.2 - 1)
  let M := extra b cap (193 + wide.toNat) (208 + 4 * wide.toNat) used (l.map fun x => raw t.xb x.1)
  let N := Std.HashMap.ofList (l.map fun x => (x.1, M[raw t.xb x.1]!))
  let vars := t.vars.map fun _ f => (f.map fun e => (N.getD e.1 e.1, e.2)).mergeSort fun a b => a.1 ≤ b.1
  (M, genericAd { t with vars := l.foldl (fun v x => v.insert x.2 (vr N[x.1]!)) vars } s)
/-- the output words of gate blocks, and the input words that copy them -/
def innerWords (y : ByteArray) (xb : Nat → Bool) (cap : Nat) (s : NodeText.S) (var : Nat → Kv) (kg : Bool) : ByteArray := Id.run do
  let mut J := mark cap (outs s var kg); let E := (tab0 y xb).filterMap fun | ⟨[], [a, b]⟩ => if a.2 = b.2 then some (a.1, b.1) else none | _ => none
  for _ in [0:4] do for (a, b) in E do if J.get! a = 1 ∨ J.get! b = 1 then J := (J.set! a 1).set! b 1
  let k := nc y; let t := wd y 5 - wd y 1
  if 1 < k then for c in [256 * t:256 * cap] do if J.get! (c - 256 * ((c / 256 - t) % k)) = 1 then J := J.set! c 1
  pure J
/-! The inner proofs' calls as gates. -/
def sorted (x : Kv) : Kv := (x.mergeSort fun a b => a.1 ≤ b.1).foldr (fun e l => add [e] l) []
/-- the rows of an inner verifier's calls, on the columns of the file -/
def placed (m : HiddenVerifierText.Map) (rows : List Rq) : Array Rq := let f := fun (x : Kv) => sorted (x.map fun e => (m.c e.1, e.2)); (rows.map fun q => (q.1.map fun p => (f p.1, f p.2), f q.2)).toArray
/-- the output words of those calls: a call has a counter that some row reads, and gives both halves if its control word says so -/
def taggedOuts (rows : Array Rq) : List Nat :=
  let B := rows.foldl (fun (B : Std.HashSet Nat) q => q.2.foldl (fun B e => if e.1 % 256 = 166 then B.insert (e.1 / 256) else B) B) {}
  let H := rows.foldl (fun (H : Std.HashSet Nat) q => match q with | ([], [(168, k), (c, _)]) => if c % 256 = 167 ∧ k = 0x8100001b00000040 then H.insert (c / 256) else H | _ => H) {}
  (B.toList.mergeSort (· ≤ ·)).flatMap fun j => List.range' (256 * j + if H.contains j then 180 else 184) (if H.contains j then 8 else 4)
/-- Steps for sliceOk: bits, then control words, then counters from the top of each path down. -/
def sliceSteps (rows : Array Rq) : List Dv × List (Nat × St) := Id.run do
  let mut ds := #[]; let mut l : Array (Nat × St) := #[]; let mut m : Array (Nat × St) := #[]; let mut Φ := f0; let ctl := fun (x : Kv) => x.filter (·.1 % 256 = 167); let less := fun c (x : Kv) => x.filter (·.1 ≠ c)
  for h : i in [0:rows.size] do match rows[i], rows.getD (i + 1) ([], []) with
    | ([([a], p), ([b], _), ([c], _)], _), _ => if [a] = p then
        ds := ds.push (Dv.tri [a] [b] [c]); l := l ++ [(a.1, St.bit), (b.1, St.bit), (c.1, St.bit)]
    | ([([(a, 1)], [(b, 1)])], [(c, 1)]), _ => if a = b ∧ b = c then l := l.push (a, .bit)
    | ([([(168, a), (c, 1)], [(168, b), _])], []), _ => l := l.push (c, .two a b)
    | ([(a, b)], t), ([(d, t')], u) => if t = t' then
        if let [(up, _)] := ctl u then
          if let [(lo, _)] := less up (ctl t) then m := m ++ [(up, St.mu2 a b t d (less up u)), (lo, St.mul a b (less lo t))]
    | _, _ => pure ()
  l := l ++ m
  for s in l do Φ := step (fun _ => true) Φ s
  for _ in [0:16] do for q in rows do
    if let ([], x) := q then
      if let [(c, 1)] := x.filter (!Φ.contains ·.1) then
        if c % 256 = 166 ∨ x.all fun e => e.1 = c ∨ e.1 = 168 then
          let s := St.lin (if c % 256 = 166 then 0xfffe000000000000 else .allOnes 64) (less c x)
          if let some v := s.val Φ then Φ := Φ.insert c v; l := l.push (c, s)
  pure (ds.toList, l.toList)
/-- the constant counters below 257 -/
def counters (b : ByteArray) : Std.HashMap Nat Nat := (tableC b).foldl (fun M r => match r with
    | ⟨[], [(c, x)]⟩ => if c % 256 = 166 ∧ x.c0 = 1 then M.insert (c / 256) 0 else M
    | ⟨[], [(168, k), (c, x)]⟩ => if c % 256 = 166 ∧ x.c0 = 1 ∧ k.c0.toNat < 257 then M.insert (c / 256) k.c0.toNat else M
    | _ => M) ∅
/-- a set of twin files: the files, their key, and the advice -/
structure Twins where
  y : Nat → ByteArray
  key : LedgerRules.ChainCircuits.W4
  ct : Nat → CarryBlocks.Ct
  a : Nat → NodeText.S → GenericNodeText.AdC
  x : Gt.Hx
  /-- words moved for proof calls and for the inner proofs' calls -/
  moved : Nat → Nat × Nat
/-- kg: the keys come from a gate; H: the ids whose inner proofs' calls are gates too; bad alters a map before the files are made -/
def twins [DerivationTables.Shp] (c : CompiledCircuits.Cfg) (x : Fixed) (kg : Bool) (H : List Nat) (bad : Nat → Std.HashMap Nat Nat → Std.HashMap Nat Nat := fun _ => id) : Twins :=
  let g := gtH c x.z x.ct (fun i => genericAd (x.t i)) x.key; let R := g.R; let P := x.z.b; let fn := fun (M : Std.HashMap Nat Nat) c => M.getD c c
  let s := each {} ids fun i => (GenericNodeText.txt (tvT kg) R g.X i).2
  let rows := each #[] H fun i => placed (if i = 5 then x.z.d.q else if i = 1 then x.z.e.h else x.sv).hm ((inner c (i = 3) ⟨[], [], []⟩ [])[1]?.elim [] (·.rows))
  let w := each ({}, genericAd (x.t 0) {}) ids fun i => gateWords (P i) (cap i) (DerivationTables.wide i) (x.t i) (s i) (readCols (P i) (cap i))
  let u := each {} H fun i => extra (P i) (cap i) 193 208 ((w i).1.fold (fun U _ d => U.set! d 1) (readCols (P i) (cap i))) (taggedOuts (rows i))
  let N := each {} ids fun i => if H = [] then bad i (w i).1 else (w i).1; let U := each {} H fun i => bad i (u i); let ν := fun i => fn (N i); let μ := fun i => fn (U i)
  let b := each .empty ids fun i => move (ν i) (P i); let Q := each .empty H fun i => move (μ i) (P i); let y := each .empty ids fun i => if i ∈ H then move (μ i) (b i) else b i
  let n := each {} H fun i => counters (b i); let ct := wideCt y; let sl := each ([], []) H fun i => sliceSteps (rows i)
  let J := each .empty ids fun i => innerWords (y i) (x.t i).xb (cap i) (s i) (w i).2.var kg
  ⟨y, of4 (regKeyWide x.z.k (DerivationTables.reg y)), ct, fun i _ => (w i).2, ⟨H, fun _ => false, fun _ => c.cut.R, P, Q, b, J, ν, μ, fun i j => (n i).getD j 257, fun _ => 0, fun _ => x.sv, sl⟩,
    fun i => ((N i).size, (U i).size)⟩
end Tools
