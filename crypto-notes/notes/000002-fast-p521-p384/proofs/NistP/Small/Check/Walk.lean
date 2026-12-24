import NistP.Small.Check.Step
/-! # The functions outside, the first states and the last tests for Check/Step (not trusted: Small/Step) -/
namespace NistP.Small.Step
open NistP.Edge NistP.Small.Taint Isa.Sym

def Heap.open (h : Heap) (p : Ptr) : Bool := match h.get p.blk with
  | some B => B.all A.open Word.open p.lo (Nat.sub p.hi p.lo)
  | none => false
def Heap.mark (nD : Nat) (c : Bool) (h : Heap) : Option Ptr → Heap
  | none => h
  | some p => bif Nat.ble nD p.blk then match h.get p.blk with
      | some B => h.set p.blk (B.fill p.lo (Nat.sub p.hi p.lo) (level c) (bif c then .pub else .sec))
      | none => h
    else h
/-- Taint.outside -/
def watching (nD : Nat) (far : String) (opens : Bool) (f : String) (args : List Val) (h : Heap) : Option (V × Heap) :=
  bif f == far then
    match (places args).all h.open with
    | true => some (.pub, (h.mark nD true (memory args)).mark nD true (output args))
    | false => some (.pub, (h.mark nD false (memory args)).mark nD opens (output args))
  else none

def Heap.zero (h : Heap) : Option Ptr → Option Heap
  | none => some h
  | some p => match h.get p.blk with
    | some B => bif B.ok { p with off := p.lo } (Nat.sub p.hi p.lo) 1 && B.writable then some (h.set p.blk (B.fill p.lo (Nat.sub p.hi p.lo) (.known (.byte 0)) (.num 0))) else none
    | none => none

def _root_.NistP.Small.Taint.Far.reply : Far → String → List Val → Heap → Option (V × Heap)
  | .none, _, _, _ => Option.none
  | .says v, _, _, h => some (.int v, h)
  | .blank, _, args, h => ((h.zero (memory args)).bind (·.zero (output args))).map (.int 0, ·)
  | .failing, _, args, h => ((h.zero (memory args)).bind (·.zero (output args))).map (.int (output args).isSome.toNat, ·)
  | .idle, _, args, h => (h.zero (output args)).map (.int (output args).isNone.toNat, ·)
def _root_.NistP.Small.Taint.Far.run (X : Far) (f : String) (args : List Val) (h : Heap) : Option (V × Heap) := bif f == "undefined" then Option.none else X.reply f args h

/-- An object of n bytes, of which those of the stretches (first byte and number) are public. -/
def shown (n : Nat) (l : List (Nat × Nat)) : Blk := l.foldr (fun r B => B.fill r.1 r.2 .pub .pub) ⟨n, true, 8, .leaf .sec⟩
/-- An object of n bytes as painted says. -/
def coloured (n : Nat) (w : Bool) (l : List (Nat × Nat × UInt8)) : Blk := l.foldr (fun r B => B.fill r.1 r.2.1 (.known (.byte r.2.2)) (eight (.int r.2.2.toNat))) ⟨n, w, 8, .leaf (.num 0)⟩

/-- The words l lie in the object from word i on. -/
def holds (B : Blk) : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: r => (match B.load8 (Nat.mul 8 i) with | some (.int y) => Nat.beq x y | _ => false) && Nat.ble (Nat.mul 8 (Nat.succ i)) B.size && holds B (Nat.succ i) r

/-- The number of steps to the end (a search). -/
def count (E : Env) (g : G) : Nat := Id.run do
  let mut (g, n) := (g, 0)
  for _ in [0:1000000000] do
    match step E g with
    | some x => (g, n) := (x, n + 1)
    | none => break
  return n

/-- Small functions without loops, which are run in one step (a choice). -/
def marked (P : Program) : List String := 
  let once (c : Code) : Code := match c with | .seq a (.seq b (.seq c (.loop l _))) => if returns l then .seq a (.seq b (.seq c l)) else .loop l .unset | c => c
  let rounds (l : List String) := (P.funcs.filter fun f => small 400 [once f.2.body] && (names f.2.body []).all (".bytes" :: "undefined" :: l).contains).map (·.1)
  rounds (rounds (rounds (rounds (rounds (rounds [])))))
where
 returns : Code → Bool | .seq _ b => returns b | .ite _ a b => returns a && returns b | .ret _ => true | _ => false
 small : Nat → List Code → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, c :: r => match c with
    | .loop .. | .scope .. | .alloca _ | .brk | .cont | .apart .. => false
    | .set _ a | .cast _ _ a | .span a | .load _ a | .probe _ a | .ret a => small n (a :: r)
    | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .seq a b | .arg a b => small n (a :: b :: r)
    | .call (.fn _) b => small n (b :: r)
    | .call .. => false
    | .copy _ a b c | .fill a b c | .ite a b c => small n (a :: b :: c :: r)
    | _ => small n r

inductive Own | shown (n : Nat) (l : List (Nat × Nat)) | coloured (n : Nat) (w : Bool) (l : List (Nat × Nat × UInt8)) | unset (n : Nat)
def Own.blk : Own → Blk | .shown n l => Step.shown n l | .coloured n w l => Step.coloured n w l | .unset n => ⟨n, true, 8, .leaf .unset⟩
def isInt (n : Nat) : V → Bool | .int k => Nat.beq k n | _ => false
/-- Two calls look alike, and n bytes of the second object from first on are public; or a call ends with this value, and the first object begins with the words l. -/
inductive Aim | alike (far : String) (opens : Bool) (first n : Nat) | ends (X : Far) (v : Nat) (l : List Nat)
structure Job where
  aim : Aim
  f : String
  args : List Val
  own : List Own
def Aim.env (nD m : Nat) (t : Trie (String × Func × How)) : Aim → Env
  | .alike far opens first n => ⟨false, nD, lookIn m t, watching nD far opens, fun _ h => (h.get (Nat.succ nD)).any (·.all A.open Word.open first n)⟩
  | .ends X v l => ⟨true, nD, lookIn m t, X.run, fun r h => isInt v r && (l.isEmpty || (h.get nD).any (holds · 0 l))⟩
def Job.first (j : Job) (nD m : Nat) (t : Trie (String × Func × How)) (c : Many Blk) : Option G :=
  bif Nat.ble (nD + j.own.length) room then begin j.f j.args (heapOf nD c (j.own.map Own.blk)) (j.aim.env nD m t) else none

def isDone : Option G → Bool | some .done => true | _ => false
def steps (E : Env) : Nat → G → Option G
  | 0, g => some g
  | n + 1, g => match step E g with | some g => steps E n g | none => none
def Job.count (j : Job) (nD m : Nat) (t : Trie (String × Func × How)) (c : Many Blk) : Nat := ((j.first nD m t c).map (Step.count (j.aim.env nD m t))).getD 0
def Job.takes (j : Job) (nD m : Nat) (t : Trie (String × Func × How)) (c : Many Blk) (n : Nat) : Bool := (j.first nD m t c).any fun g => isDone (steps (j.aim.env nD m t) n g)
def short (nD m : Nat) (t : Trie (String × Func × How)) (c : Many Blk) : List Job → List Nat → Bool
  | [], _ => true
  | j :: r, n :: l => j.takes nD m t c n && short nD m t c r l
  | _, _ => false
/-- For tests; the proofs take the steps in pieces. -/
def accepts (P : Program) (l : List Job) : Bool :=
  let m := modulus P
  let (t, c) := (table m (marked P) P.funcs, constants P)
  short P.data.length m t c l (l.map (·.count P.data.length m t c))

def alike (P : Program) (far : String) (opens : Bool) (f : String) (nIn nOut first : Nat) (seen : List (Nat × Nat)) : Job :=
  ⟨.alike far opens first (nOut - first), f, arguments P nIn nOut, [.shown nIn seen, .shown nOut []]⟩
def going (P : Program) (f : String) (nIn nOut : Nat) (w : Far × List (Nat × Nat × UInt8) × Nat) : Job :=
  ⟨.ends w.1 w.2.2 [], f, arguments P nIn nOut, [.coloured nIn true w.2.1, .coloured nOut true []]⟩

end NistP.Small.Step
