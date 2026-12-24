import Advice.Views
/-! The decompiler: from the op list of a program that verifies a batch, to the body of that verifier and the advice of the matcher.
It follows the events of the reference (messages, roots, challenges, openings), and copies the arithmetic as it finds it. -/
namespace Advice
open TowerProofs TowerProofs.ByteImages SlotProgramsModel

abbrev Terms := List (ℕ × ℕ × Q)

/-- the matcher's advice, in the order of the routine -/
structure Tape where
  inp : Array Fm := #[]
  ar : Array (List Fm × ℕ) := #[]
  mux : Array (List Fm) := #[]
  /-- call numbers, by the key of counter and arguments -/
  call : Std.HashMap UInt64 ℕ := {}

def callKey (t : TowerField.K) (a : List Fm) : UInt64 := (List.range 6).foldl (fun h g => mixHash h (hash (key (nf (a.getD g []))))) (hash t.toNat)

/-- the state counts the inputs, products and path steps that are used up -/
def Tape.adv (t : Tape) (find : Row → ℕ) : Adv (ℕ × ℕ × ℕ) where
  next := fun (i, a, m) => fun
    | .inp => ((i + 1, a, m), [t.inp.getD i []], 0)
    | .dot .. | .div .. => ((i, a + 1, m), t.ar.getD a ([], 0))
    | .mux .. => ((i, a, m + 1), t.mux.getD m [], 0)
    | .call c _ x => ((i, a, m), [], t.call.getD (callKey c x) 0)
    | _ => ((i, a, m), [], 0)
  find := find
  note := fun s _ => s

structure Decompiled where
  body : Array HI := #[]
  /-- registers so far -/
  regs : ℕ := 0
  /-- by word: its register + 1, or 0 -/
  reg : Array ℕ
  /-- by form: its register + 1, or 0 -/
  formReg : Array ℕ
  /-- an output word of a challenge's call is a register plus another word -/
  sub : Std.HashMap ℕ (ℕ × ℕ) := {}
  /-- by word y: a form in views of y alone, and the word that holds its inverse -/
  unit : Std.HashMap ℕ (Fm × Fm) := {}
  V : Array Fm := #[]
  tape : Tape := {}
  /-- words since the last challenge, the places of the roots among them, and those of the earlier rounds -/
  pending : ℕ := 0
  roots : List ℕ := []
  ro : Array (List ℕ) := #[]
  /-- the first op after the body -/
  stop : ℕ := 0

namespace Decompile
variable (R : Raw) (μ : ℕ → ℕ)
abbrev M := StateM Decompiled

def place (x : ℕ) : Fm := pl (lc R x)
def counter (p : ℕ) : TowerField.K := (R.P.ct.getD (p / 8) default).c
def callNumber (o : ℕ) : ℕ := lc R o / 4096 * 2 + lc R o % 2

/-- by word: the form + 1 of the row that copies a value to an argument of the next call, or 0 -/
def copies : Array ℕ := Id.run do
  let mut cp := Array.replicate R.loc.size 0
  let mut run : List (ℕ × ℕ) := []
  for o in R.op do
    match o with
    | .row p 0 (some x) _ => run := (x, R.P.sc.getD p 0) :: run
    | .cl _ a _ =>
      for (x, f) in run do
        if a.contains x then cp := cp.setIfInBounds x (f + 1)
      run := []
    | _ => run := []
  return cp
/-- the terms that stand at the argument x of a call -/
def source (cp : Array ℕ) (x : ℕ) : Terms := match cp.getD x 0 with
  | 0 => [(x, 0, 1)]
  | f + 1 => (R.fw.getD f []).filter (·.1 ≠ x)
def toFm (l : Terms) : Fm := tr (l.map fun t => (lc R t.1, μ t.2.1, t.2.2))
def calls (cp : Array ℕ) : Std.HashMap UInt64 ℕ := R.op.foldl (init := {}) fun H => fun
  | .cl p a o => H.insertIfNew (callKey (counter R p) (a.map fun x => toFm R μ (source R cp x))) (callNumber R o)
  | _ => H

def emit (i : HI) (n : ℕ) : M ℕ := modifyGet fun s => (s.regs, { s with body := s.body.push i, regs := s.regs + n })
def setReg (x r : ℕ) : M Unit := modify fun s => { s with reg := s.reg.setIfInBounds x (r + 1) }
def setVar (v r : ℕ) : M Unit := modify fun s => { s with V := (s.V ++ Array.replicate (v + 1 - s.V.size) []).set! v (pl r) }
def input (x : ℕ) : M Unit := modify fun s => { s with tape := { s.tape with inp := s.tape.inp.push (place R x) } }
def advise (e : List Fm) (c : ℕ) : M Unit := modify fun s => { s with tape := { s.tape with ar := s.tape.ar.push (e, c) } }
def absorb (n : ℕ) : M Unit := modify fun s => { s with pending := s.pending + n }
def root : M Unit := modify fun s => { s with roots := s.roots ++ [s.pending / 2], pending := s.pending + 2 }

/-- adds up the terms on the same word and view -/
def collect : Terms → Terms
  | [] => []
  | t :: l => let l := collect l
    match l.find? fun u => u.1 = t.1 ∧ u.2.1 = t.2.1 with
    | none => t :: l
    | some u => let l := l.filter fun u => ¬ (u.1 = t.1 ∧ u.2.1 = t.2.1); if t.2.2 = u.2.2 then l else (t.1, t.2.1, t.2.2 + u.2.2) :: l
/-- terms on words as terms on registers and a constant; none if a word has no register -/
def onRegisters (s : Decompiled) (l : Terms) : Option (List (Q × ℕ × ℕ) × Q) := Id.run do
  let mut ts : List (Q × ℕ × ℕ) := []
  let mut c : Q := 0
  let mut rest : Terms := []
  for t in l do
    if t.1 = 0 then c := c + t.2.2 * vw R.P.view t.2.1 1
    else match s.reg.getD t.1 0 with
      | 0 => rest := t :: rest
      | r + 1 => ts := (t.2.2, μ t.2.1, r) :: ts
  for _ in [0:2 * rest.length] do  -- the lowest word first: a low output word leads to a high one
    let t :: _ := (rest.filter (s.sub.contains ·.1)).mergeSort (·.1 ≤ ·.1) | break
    let (r, y) := s.sub.getD t.1 (0, 0)
    ts := (t.2.2, μ t.2.1, r) :: ts
    rest := collect ((y, t.2) :: rest.filter fun u => ¬ (u.1 = t.1 ∧ u.2.1 = t.2.1))
  return if rest.isEmpty then some (ts.reverse, c) else none
/-- a register for the terms l; fresh = even if a word's own register would do -/
def register (l : Terms) (fresh := false) : M (Option ℕ) := do
  match onRegisters R μ (← get) l with
  | none => pure none
  | some ([(k, 0, r)], c) => if k = 1 ∧ c = 0 ∧ !fresh then pure (some r) else some <$> emit (.ar (.form [(k, 0, r)] c)) 1
  | some (ts, c) => some <$> emit (.ar (.form ts c)) 1
def formRegister (f : ℕ) : M (Option ℕ) := do
  match (← get).formReg.getD f 0 with
  | r + 1 => pure (some r)
  | 0 =>
    let r ← register R μ (R.fw.getD f [])
    if let some r := r then modify fun s => { s with formReg := s.formReg.setIfInBounds f (r + 1) }
    pure r

/-- a row becomes a sum of products or a zero test, unless it names a word that the body does not hold -/
def row (p n : ℕ) (out : Option ℕ) : M Unit := do
  let c := (R.fw.getD (R.P.sc.getD p 0) []).filter (some ·.1 ≠ out)
  let s ← get
  let known := fun f => s.formReg.getD f 0 ≠ 0 || (onRegisters R μ s (R.fw.getD f [])).isSome
  unless (onRegisters R μ s c).isSome && (List.range' p n).all (fun i => known (R.P.sa.getD i 0) && known (R.P.sb.getD i 0)) do return
  let ps ← (List.range' p n).mapM fun i => do pure ((← formRegister R μ (R.P.sa.getD i 0)).getD 0, (← formRegister R μ (R.P.sb.getD i 0)).getD 0)
  let k := (← if out.isSome then register R μ c else formRegister R μ (R.P.sc.getD p 0)).getD 0
  match out with
  | none => discard (emit (.ar (.enf ps k)) 0)
  | some x => setReg x (← emit (.ar (.dot ps k)) 1); advise [place R x] 0

/-- what shows that the numerator a is not zero: a form in its views, the inverse of that form, and the place of a -/
def nonzero (unit : Std.HashMap ℕ (Fm × Fm)) (a : Terms) : List Fm × ℕ := match a with
  | [(y, _, _)] => ((unit[y]?.map fun u => [u.1, u.2]).getD [], lc R y)
  | _ => ([], 0)
def noteUnit (unit : Std.HashMap ℕ (Fm × Fm)) (x : ℕ) (a b : Terms) : Std.HashMap ℕ (Fm × Fm) := match a, b with
  | [(0, 0, k)], t :: l => if k = 1 ∧ t.1 ≠ 0 ∧ l.all (·.1 = t.1) then unit.insert t.1 (toFm R μ b, place R x) else unit
  | _, _ => unit
def divide (x a b : ℕ) : M Unit := do
  let some ra ← formRegister R μ a | return
  let some rb ← formRegister R μ b | return
  setReg x (← emit (.ar (.div ra rb)) 1)
  let z := nonzero R (← get).unit (R.fw.getD a [])
  advise (place R x :: z.1) z.2
  modify fun s => { s with unit := noteUnit R μ s.unit x (R.fw.getD a []) (R.fw.getD b []) }

/-- the first op from i on that f accepts -/
partial def seek {α} (f : Op → Option α) (i : ℕ) : Option (ℕ × α) := match R.op[i]? with
  | none => none
  | some o => match f o with | some a => some (i, a) | none => seek f (i + 1)
def isRead : Op → Option ℕ | .rd x .. => some x | _ => none
def isCall : Op → Option (List ℕ × ℕ) | .cl _ a o => some (a, o) | _ => none
def isMux : Op → Option (ℕ × ℕ) | .mx x b .. => some (x, b) | _ => none

/-- zero words up to the last word of a block -/
def fill : M Unit := do
  for _ in [0:3 - (← get).pending % 4] do
    discard (emit (.cns [0]) 0); absorb 1
/-- the calls after op i that squeeze out more words -/
partial def squeezes (i : ℕ) : ℕ := match seek R (fun | .cl p .. => some p | _ => none) (i + 1) with
  | some (j, p) => if (counter R p).toNat % 256 = 3 then squeezes j + 1 else 0
  | none => 0
/-- op i is the call that draws a challenge -/
def coin (i : ℕ) (a : List ℕ) (o G v n : ℕ) : M Unit := do
  let rd := (← get).ro.size
  if G = 0 then fill; discard (emit (.cns [Q.of (rd * 2 ^ 32)]) 0)
  let k := max ((n + 3 - (if G = 0 then 2 else 1)) / 4) (squeezes R i)
  let r ← emit (.coin ((List.range k).map (ModelParams.kk rd))) (2 + 4 * k)
  let high := fun (r o : ℕ) (a : List ℕ) (s : Std.HashMap ℕ (ℕ × ℕ)) => (s.insert (o + 2) (r, a.getD 0 0)).insert (o + 3) (r + 1, a.getD 1 0)
  modify fun s => { s with sub := high r o a s.sub, ro := s.ro.push s.roots, roots := [], pending := 0 }
  let mut j := i
  for q in [0:k] do
    let some (j', a, o) := seek R isCall (j + 1) | break
    j := j'
    let r := r + 2 + 4 * q
    modify fun s => { s with sub := high (r + 2) o a ((s.sub.insert o (r, o + 2)).insert (o + 1) (r + 1, o + 3)) }
  for q in [0:n] do setVar (v + q) (r + if G = 0 ∨ q = 0 then q else q + 1)

/-- op i reads the first word of the first column of table l, whose tree has depth dp -/
def opening (cp : Array ℕ) (i l nw dp : ℕ) (qs : List (ℕ × ReferenceVerifier.LV)) (v : ℕ) : M Unit := do
  let keys := fun (a : List ℕ) => do pure ((← register R μ (source R cp (a.getD 0 0)) true).getD 0, (← register R μ (source R cp (a.getD 1 0)) true).getD 0)
  let mut j := i
  let mut words := #[]
  let mut out : Array (Qy ℕ) := #[]
  for (top, bits) in qs do
    for _ in [0:nw] do
      let some (j', x) := seek R isRead j | return
      j := j' + 1; words := words.push x; input R x
    let some (j', a, _) := seek R isCall j | return
    j := j'
    let k ← keys a
    let mut steps := #[]
    for _ in bits do
      let some (j', x, b) := seek R isMux j | return
      let some (j', a, _) := seek R isCall j' | return
      j := j'
      modify fun s => { s with tape := { s.tape with mux := s.tape.mux.push ((List.range' x 4).map (place R)) } }
      steps := steps.push ((← formRegister R μ b).getD 0, ← keys a)
    out := out.push ⟨dp - bits.length, top, k.1, k.2, steps.toList⟩
  let h := (qs.headD (0, [])).2.length
  let upper := (List.range (dp - h)).map fun x => (List.range (2 ^ (dp - h - 1 - x))).map (Tag.ky (l - 1 + 256 * (h + 1 + x)))
  let r ← emit (.opn l nw out.toList upper) (nw * qs.length)
  for q in [0:words.size] do setReg words[q]! (r + q); setVar (v + q) (r + q)

/-- the events that no op marks: the statement and the constants after it; S = the words of the statement -/
def silent (S : Array ℕ) : List ReferenceVerifier.Ins → M (List ReferenceVerifier.Ins)
  | .stm _ v n :: l => do
    let r ← emit .stm n
    root
    for q in [0:n] do setReg (S.getD q 0) (r + q); setVar (v + q) (r + q)
    silent S l
  | .lag n :: l => do
    for t in List.range' (if n = 3 then 1 else 2) n do discard (emit (.cns [Q.of t]) 0)
    absorb n
    silent S l
  | .snd _ 0 :: l | .chk _ :: l | .nz _ :: l => silent S l
  | l => pure l

/-- ns = words of the statement, dp l = depth of the tree of table l -/
def run (ns : ℕ) (dp : ℕ → ℕ) (ref : List ReferenceVerifier.Ins) : M Unit := do
  let cp := copies R
  let S := (R.op.extract 0 ns).filterMap isRead
  S.forM (input R)
  let mut ev ← silent S ref
  let mut skip := 0
  let mut i := ns
  for o in R.op.extract ns R.op.size do
    if skip > 0 then skip := skip - 1
    else match o, ev with
      | .rd x nb _, ev' =>
        if (← get).reg.getD x 0 = 0 then
          match ev' with
          | .snd v n :: l =>
            let r ← emit .snd 1
            setReg x r; setVar v r; input R x; absorb 1
            ev ← silent S (.snd (v + 1) (n - 1) :: l)
          | .com :: l =>
            discard (emit .com 0); root; input R x
            if let some (.rd y ..) := R.op[i + 1]? then input R y
            skip := 1
            ev ← silent S l
          | .coin .. :: _ => (if nb < 16 then fill else pure ()); setReg x (← emit .snd 1); input R x; absorb 1  -- a word that the reference does not name, or the nonce, whose range row follows
          | .opn l nw qs v :: l' => opening R μ cp i l nw (dp l) qs v; ev ← silent S l'
          | _ => break
      | .cl p a x, .coin G v n :: l => if (counter R p).toNat % 256 = 2 then coin R i a x G v n; ev ← silent S l
      | .row p n out _, _ => if out.all (cp.getD · 0 = 0) then row R μ p n out
      | .dv x a b _, _ => divide R μ x a b; skip := 1
      | .mx .., _ => skip := 2
      | _, _ => pure ()
    i := i + 1
  discard (emit .fin 0)
  modify fun s => { s with stop := i, tape := { s.tape with call := calls R μ cp } }
end Decompile

def decompile (R : Raw) (μ : ℕ → ℕ) (ns : ℕ) (dp : ℕ → ℕ) (ref : List ReferenceVerifier.Ins) : Decompiled :=
  ((Decompile.run R μ ns dp ref).run { reg := .replicate R.loc.size 0, formReg := .replicate R.fw.size 0 }).2
end Advice
