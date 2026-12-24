import tools.CappedParts
import Std.Data.HashSet
/-! The advice for capOk. Nothing here is trusted: wrong advice makes the test fail. -/
namespace Tools
open CompiledCircuits CompiledCircuits.Cfg RecursiveVerifier RecursiveVerifier.NodeText TowerField List Std
abbrev Ad := Prog × Lay
def noAd : Ad := (⟨#[], [], [], []⟩, ⟨fun _ => [], fun _ => 0, fun _ _ => []⟩)
def read {α} (r : Rd α) (p : String) : IO α := do pure ((r.run (← IO.FS.readBinFile p)).run 0).1
/-- the file a.ID: each part's op list and layout, then the places of the history verifier's blocks and words -/
def partAdvice : Rd (HashMap String Ad × HiddenVerifierText.Map) := do
  let _ ← word; let _ ← word
  let l ← many do let s := String.ofList ((← many word).toList.map Char.ofNat); let p ← prog; pure (s, p, ← lay)
  let b := HashMap.ofList (← many do pure (← word, ← word)).toList; let w := HashMap.ofList (← many do pure (← word, ← word)).toList
  pure (.ofList l.toList, ⟨(b.getD · 0), (w.getD · 0)⟩)
def varOf : Tm → Option Nat | .app (.var i) _ => some i | _ => none
/-- The layout of a node's text, from the words, blocks and adders that the prover took, in their order (the file t.ID). A variable without a word of its own lies in the first call that reads it. -/
def frame (N : Nd) (words blocks adders : Array Nat) : Ad := Id.run do
  let ev := (run N).2.ev
  let own : HashSet Nat := ev.foldl (fun s e => match e with | .w v => s.insert v | _ => s) {}
  let mut var : HashMap Nat Kv := {}; let mut blk : HashMap Nat Nat := {}; let mut w := 0; let mut b := 0; let mut a := 0
  for e in ev do
    match e with
    | .w v => var := var.insert v (vr words[w]!); w := w + 1
    | .a v => blk := blk.insert v adders[a]!; a := a + 1
    | .k => b := b + 1
    | .c v _ nd n l =>
      let B := 256 * blocks[b]!; blk := blk.insert v blocks[b]!; b := b + 1
      let at' := fun i => if i = 0 then vr (B + 166) else if i < 5 then vr (B + 175 + i) else if !nd then vr (B + 163 + i) else if i < 10 then vr (B + 174 + i) else [(B + 158 + i, 1), (B + 162 + i, 1), (B + 170 + i, 1)]
      for (t, i) in l.zipIdx do
        if let some x := varOf t then if !own.contains x && !var.contains x then var := var.insert x (at' i)
      for i in [0:n] do var := var.insert (v + i) (vr (B + if i < 4 then 184 + i else 176 + i))
    | _ => pure ()
  for ((ids, _), j) in N.kids.zipIdx do
    let o := 1000 * j + 1000
    if ids.length = 1 then var := var.insert (o + 500) (ck 1)
    var := var.insert o (ids.zipIdx.foldr (fun x s => add (scl (.ofNat 64 x.1) (var.getD (o + 500 + x.2) [])) s) [])
  if !N.tp then for i in [0:4] do var := var.insert (300 + i) (var.getD (1006 + i) [])
  let p := toProg (stm N) ((ports N).map fun t => ((var.getD ((varOf t).getD 0) []).headD (0, 0)).1)
  let last := fun (l : List Nat) => match p.ops[l.getLastD 0]! with | .app (.cst c) _ => blk.getD c.toNat 0 | _ => 0
  let reg := p.ops.map fun | .app (.call ..) l | .app (.node _) l | .app .alu l => last l | _ => 0
  pure (p, ⟨(var.getD · []), (reg.getD · 0), fun _ _ => []⟩)
/-- a register as a constant plus multiples of bits, if the op list shows it to be one -/
partial def bitSum (p : Prog) (L : Lay) (r : Nat) (c : K) : Option (K × List ((Opc × List Kv) × List (Nat × K))) := let dig := fun r i j => some (0, [((Opc.dig 0, [L.var i, L.var (i + 1), L.var (i + 2), [], [], L.f r 5, L.f r 6]), [(j, c)])])
  match p.ops[r]! with
  | .app (.cst k) _ => some (kmul k c, [])
  | .app (.sc k) [a] => bitSum p L a (kmul k c)
  | .app .xor l => l.foldlM (fun s a => do let y ← bitSum p L a c; pure (s.1 ^^^ y.1, y.2 ++ s.2)) (0, [])
  | .app .not [a] => do let y ← bitSum p L a c; pure (y.1 ^^^ c, y.2)
  | .app (.bit i) _ => some (0, [((.bit 0, [L.var i]), [(0, c)])])
  | .app (.bit1 i) _ => some (0, [((.bit1 0, [L.var i]), [(0, c)])])
  | .app (.dig i) _ => dig r i 0
  | .out j a => match p.ops[a]! with
    | .app (.dig i) _ => dig a i j
    | .app .bits _ => some (0, [((.bit 0, [L.f a j]), [(0, c)])])
    | _ => none
  | _ => none
open MaskedVerifierText in
/-- The counters on one path of the history verifier, from the top down: each is the one above plus bits of the position. (t, k): the column below and its constant; z: the word at the top. -/
def path (m : HiddenVerifierText.Map) (l : Nat) (z : K × List Nat) : List Gp → Nat → Nat → K → List CounterCensus.Ce
  | [], _, t, k => [⟨t, k ^^^ z.1, z.2, []⟩]
  | .cap c :: _, _, t, k => [⟨t, k ^^^ z.1, z.2, [((.bit 0, [vr (m.c c)]), [(0, 1)])]⟩]
  | .one b :: s, n, t, k => let u := m.c (256 * b + 166); let ku := tg 5 l (2 * n) 0
    path m l z s (n + 1) u ku ++ [⟨t, k ^^^ ku, [u], [((.bit1 0, [(lb 0 b).map fun e => (m.c e.1, e.2)]), [(0, .twoPow 64 (ht s))])]⟩]
  | .tri lo up p q r :: s, n, t, k => let u := m.c (256 * up + 166); let ku := tg 5 l (2 * n + 1) 0; let h := ht s; let f := fun (x : Kv) => x.foldr (fun e y => add [(m.c e.1, e.2)] y) []
    let x := f (scl HiddenVerifierText.i1 [(256 * lo + 167, 1), (256 * up + 167, 1), (q, e2), (p, e1), (r, e1)]); let d := (Opc.dig 0, [vr (m.c p), vr (m.c q), vr (m.c r), [], [], add (f (lb 0 up)) (scl 5 x), x])
    path m l z s (n + 1) u ku ++ [⟨m.c (256 * lo + 166), tg 5 l (2 * n) 0 ^^^ ku, [u], [(d, [(5, .twoPow 64 h), (6, kmul 5 (.twoPow 64 h))])]⟩, ⟨t, k ^^^ ku, [u], [(d, [(0, .twoPow 64 (h + 2)), (1, .twoPow 64 (h + 1)), (2, .twoPow 64 h)])]⟩]
open MaskedVerifierText in
def paths (t : Text) (m : HiddenVerifierText.Map) : List CounterCensus.Ce := t.sp.flatMap fun s => s.ix.flatMap fun x => x.qs.flatMap fun q =>
  let d := t.dp s.l; let J : K := .ofNat 64 (2 ^ d * q.j); let c0 := m.c (256 * q.c0 + 166); let k := tg 4 s.l 0 0
  path m s.l (q.ck.elim (J, []) fun w => (J ^^^ .ofNat 64 (2 ^ d * (q.j % 4)), [m.c w])) q.gs 0 c0 k ++ q.cs.zipIdx.map fun b => ⟨m.c (256 * b.1 + 166), tg 4 s.l (b.2 + 1) 0 ^^^ k, [c0], []⟩
/-- For the census: which control words are unread, the constant in each tagged counter, and each other counter as a sum of bits. -/
def census (b : ByteArray) (cap : Nat) (parts : List Ad) (more : List CounterCensus.Ce) : CounterCensus.Adv := Id.run do
  let read : HashSet Nat := (CounterCensus.lcs (glueC b)).foldl (fun s l => l.foldl (fun s e => if e.1 % 256 = 167 then s.insert (e.1 / 256) else s) s) {}
  let mut k : HashMap Nat K := {}; let mut ces : Array CounterCensus.Ce := #[]
  for r in tableC b do
    if r.ps.isEmpty ∧ r.c.length ≤ 3 then if let some (_, x) := r.c.find? (·.1 = 168) then for e in r.c do if e.1 % 256 = 166 ∧ x.c0.msb then k := k.insert (e.1 / 256) x.c0
    if let ([], [(168, x), (j, y)]) := (r.ps, r.c) then if y.c0 = 1 then ces := ces.push ⟨j, x.c0, [], []⟩
    if let ([], [(j, _)]) := (r.ps, r.c) then ces := ces.push ⟨j, 0, [], []⟩
  for (p, L) in parts do
    for (o, r) in p.ops.zipIdx do
      match o with
      | .app (.call ..) (t :: _) | .app (.node _) (t :: _) | .app (.tri _) (t :: _) => if let some y := bitSum p L t 1 then ces := ces.push ⟨256 * L.blk r + 166, y.1, [], y.2⟩
      | _ => pure ()
  pure ⟨(!read.contains ·), ces.toList ++ more, (k.getD · 0)⟩
end Tools
