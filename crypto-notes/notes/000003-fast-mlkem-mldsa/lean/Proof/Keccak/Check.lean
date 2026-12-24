import Proof.Keccak.Form
import Spec.Real
import Proof.Twin.Sponge
import Isa.Sym.Trie
/-!
# A checker for word functions that compute rounds of Keccak

States are numbered; each is loaded from words, or follows from an earlier one by adding words or by a round.
A node is known as a constant, as a named word (rotated, plus a constant), or as a sum of masked forms in the
words of one step: the lanes before it, and for a round its constant and the 25 products of χ.
A hint for each statement names the step, the product and the lane that the node is claimed to be.
-/
namespace PQ.Keccak
open Isa Isa.Sym PQ.Spec

inductive Desc where
  | load (l : List Atom)
  | absorb (s : Nat) (l : List Atom)
  | round (s : Nat) (rc : Atom)
  | view (s : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Name where
  | atom (a : Atom)
  | lane (s k : Nat)
  | form (s F : Nat)      -- a sum of rotated lanes of state s
  deriving DecidableEq, Repr, Inhabited

abbrev Sum := List (W × Nat)

inductive V where
  | none
  | c (w : W)
  | nm (n : Name) (r : Nat) (c : W)
  | lin (s : Nat) (l : Sum) (c : W)
  deriving DecidableEq, Repr, Inhabited

def ones : W := 0xffffffffffffffff#64

def sameAtom : Atom → Atom → Bool
  | .n i, .n j => Nat.beq i j
  | .c u, .c v => Nat.beq u.toNat v.toNat
  | _, _ => false

def sameW (a b : W) : Bool := Nat.beq a.toNat b.toNat

def sameName : Name → Name → Bool
  | .atom a, .atom b => sameAtom a b
  | .lane s k, .lane t j => Nat.beq s t && Nat.beq k j
  | .form s F, .form t G => Nat.beq s t && Nat.beq F G
  | _, _ => false

/-! ## The lanes after θ, ρ and π as forms -/

def column (x : Nat) : Nat :=
  Nat.xor (unit x 0) (Nat.xor (unit (x + 5) 0) (Nat.xor (unit (x + 10) 0) (Nat.xor (unit (x + 15) 0) (unit (x + 20) 0))))

/-- The position from which π takes lane k. -/
def source (k : Nat) : Nat := (k % 5 + 3 * (k / 5)) % 5 + 5 * (k % 5)

def spread (j : Nat) : Nat :=
  rotF (Nat.xor (unit j 0) (Nat.xor (column ((j % 5 + 4) % 5)) (rotF (column ((j % 5 + 1) % 5)) 1))) (Keccak.offsets.getD j 0)

def moved (k : Nat) : Nat := spread (source k)

/-- The position d further on in the row of k. -/
def along (k d : Nat) : Nat := (k % 5 + d) % 5 + 5 * (k / 5)

/-! ## Names of lanes -/

/-- The word n is lane k of state s, or, as inner says, of the state of which s has this lane. -/
def via (P : Trie Desc) (n : Name) (k : Nat) (inner : Nat → Bool) (s : Nat) : Bool :=
  sameName n (.lane s k) ||
  match P.get s with
  | some (.load l) => Nat.blt k 25 && sameName n (.atom (l.getD k (.c 0)))
  | some (.absorb s' l) => Nat.blt k 25 && Nat.ble l.length k && inner s'
  | some (.view s') => inner s'
  | _ => false

def same (P : Trie Desc) (n : Name) (k s : Nat) : Bool := via P n k (via P n k (via P n k fun _ => false)) s

def indexOf (a : Atom) : List Atom → Nat → Nat
  | [], i => i
  | b :: r, i => if sameAtom a b then i else indexOf a r (Nat.succ i)

def guess (P : Trie Desc) (n : Name) (s : Nat) : Nat :=
  match n with
  | .lane _ k => k
  | .form _ _ => 25
  | .atom a =>
    match P.get s with
    | some (.load l) => indexOf a l 0
    | some (.absorb s' _) => (match P.get s' with | some (.load l) => indexOf a l 0 | _ => 25)
    | _ => 25

def find (P : Trie Desc) (n : Name) (s : Nat) : Option Nat :=
  let k := guess P n s
  if Nat.blt k 25 && same P n k s then some k else none

/-- The number of the word n among those of step t. -/
def resolve (P : Trie Desc) (t : Nat) (n : Name) : Option Nat :=
  match P.get t with
  | some (.load _) => find P n t
  | some (.view s) => find P n s
  | some (.round s rc) => if sameName n (.atom rc) then some 25 else find P n s
  | some (.absorb s l) =>
    (match find P n s, n with
     | some k, _ => some k
     | none, .atom a =>
       let k := indexOf a l 0
       if Nat.blt k 25 && sameAtom a (l.getD k (.c 0)) then some (25 + k) else none
     | _, _ => none)
  | none => none

/-- A form and a constant whose sum is the named word. -/
def plus (F v : Nat) : Atom → Nat × W
  | .c w => (F, w)
  | .n _ => (Nat.xor F (unit v 0), 0#64)

def target (P : Trie Desc) (t k : Nat) : Option ((Nat × W) × Name) :=
  if Nat.blt k 25 then
    match P.get t with
    | some (.load l) => some ((unit k 0, 0#64), .atom (l.getD k (.c 0)))
    | some (.absorb _ l) => some (plus (unit k 0) (25 + k) (l.getD k (.c 0)), .lane t k)
    | some (.round _ rc) =>
      some (plus (Nat.xor (moved k) (Nat.xor (moved (along k 2)) (unit (26 + k) 0))) 25 (if Nat.beq k 0 then rc else .c 0), .lane t k)
    | _ => none
  else none

/-! ## Sums -/

def addMask (m : W) (F : Nat) : Sum → Sum
  | [] => [(m, F)]
  | (n, G) :: r => if sameW m n then (if Nat.beq F G then r else (m, Nat.xor F G) :: r) else (n, G) :: addMask m F r

def takeForm (F : Nat) : Sum → W × Sum
  | [] => (0#64, [])
  | (n, G) :: r => if Nat.beq F G then (n, r) else ((takeForm F r).1, (n, G) :: (takeForm F r).2)

def add (m : W) (F : Nat) (l : Sum) : Sum :=
  match takeForm F l with
  | (n, r) => if sameW m n then r else addMask (m ^^^ n) F r

def sumXor : Sum → Sum → Sum
  | [], b => b
  | (m, F) :: r, b => sumXor r (add m F b)

def sumRot (k : Nat) : Sum → Sum
  | [] => []
  | (m, F) :: r => (m.rotateLeft k, rotF F k) :: sumRot k r

def sumAnd (c : W) : Sum → Sum
  | [] => []
  | (m, F) :: r => add (m &&& c) F (sumAnd c r)

abbrev Aff := Sum × W

def Aff.xor (a b : Aff) : Aff := (sumXor a.1 b.1, a.2 ^^^ b.2)
def Aff.mask (a : Aff) (c : W) : Aff := (sumAnd c a.1, a.2 &&& c)
def Aff.rot (a : Aff) (k : Nat) : Aff := (sumRot k a.1, a.2.rotateLeft k)

/-- The state whose lanes are the first words of step t. -/
def base (P : Trie Desc) (t : Nat) : Option Nat :=
  match P.get t with
  | some (.load _) => some t
  | some (.absorb s _) | some (.round s _) | some (.view s) => some s
  | none => none

def lanesBelow (n : Nat) : Nat := Nat.mul (Nat.div (Nat.sub limit 1) (Nat.sub (Nat.pow 2 64) 1)) (Nat.sub (Nat.pow 2 n) 1)

def lanesOnly : Nat := lanesBelow 25

/-- The form F in the lanes of state s can be read in step t. -/
def inStep (P : Trie Desc) (t s F : Nat) : Bool :=
  Nat.beq (Nat.land F lanesOnly) F && match base P t with | some b => Nat.beq b s | none => false

/-- A form in the lanes after n words were added, as a form in the lanes before and these words. -/
def lift (n F : Nat) : Nat := Nat.xor F (Nat.shiftLeft (Nat.land F (lanesBelow n)) 25)

def formIn (P : Trie Desc) (t s F : Nat) : Option Nat :=
  if inStep P t s F then some F else
    match P.get t with
    | some (.absorb _ l) =>
      if Nat.beq s t && Nat.beq (Nat.land F lanesOnly) F && Nat.ble l.length 25 then some (lift l.length F) else none
    | _ => none

def toAff (P : Trie Desc) (t : Nat) : V → Option Aff
  | .none => none
  | .c w => some ([], w)
  | .nm (.form s F) r c => (formIn P t s F).map fun G => ([(ones, rotF G r)], c)
  | .nm n r c => (resolve P t n).map fun k => ([(ones, unit k r)], c)
  | .lin s l c => if Nat.beq s t then some (l, c) else none

structure Hint where
  step : Nat          -- the step in whose words the node is written
  q : Nat             -- the product, and its rotation
  r : Nat
  lane : Nat          -- one more than the lane that the node is, up to rotation; 0 for none
  by_ : Nat
  states : List Nat   -- of a call: the caller's numbers of the states of the function
  deriving Repr, Inhabited

def isRound (P : Trie Desc) (t : Nat) : Bool :=
  match P.get t with
  | some (.round _ _) => true
  | _ => false

/-- The two forms are the factors of product q, rotated by r. -/
def factors (q r F G : Nat) : Bool :=
  Nat.beq F (rotF (moved (along q 1)) r) && Nat.beq G (rotF (moved (along q 2)) r)

def mul (P : Trie Desc) (h : Hint) : Aff → Aff → Option Aff
  | ([], c), b => some (b.mask c)
  | a, ([], c) => some (a.mask c)
  | ([(m, F)], c), ([(n, G)], d) =>
    if isRound P h.step && Nat.blt h.q 25 && (factors h.q h.r F G || factors h.q h.r G F) then
      some (add (m &&& n) (unit (26 + h.q) h.r) (add (m &&& d) F (add (n &&& c) G [])), c &&& d)
    else none
  | _, _ => none

def mulO (P : Trie Desc) (h : Hint) : Option Aff → Option Aff → Option Aff
  | some a, some b => mul P h a b
  | _, _ => none

def addIf (b : Bool) (x : Option Aff) (acc : Option Aff) : Option Aff :=
  if b then (match x, acc with | some x, some acc => some (x.xor acc) | _, _ => none) else acc

def bit (i k : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight i k) 1) 1

/-- A function of three bits as a polynomial. -/
def tern (P : Trie Desc) (h : Hint) (i : Nat) (a b c : Option Aff) : Option Aff :=
  let t := bit i
  addIf (t 0 ^^ t 1 ^^ t 2 ^^ t 3 ^^ t 4 ^^ t 5 ^^ t 6 ^^ t 7) (mulO P h (mulO P h a b) c) <|
  addIf (t 0 ^^ t 2 ^^ t 4 ^^ t 6) (mulO P h a b) <|
  addIf (t 0 ^^ t 1 ^^ t 4 ^^ t 5) (mulO P h a c) <|
  addIf (t 0 ^^ t 1 ^^ t 2 ^^ t 3) (mulO P h b c) <|
  addIf (t 0 ^^ t 4) a <| addIf (t 0 ^^ t 2) b <| addIf (t 0 ^^ t 1) c <|
  some ([], if t 0 then ones else 0#64)

def valueOf (E : Trie V) : Atom → V
  | .c w => .c w
  | .n i => (E.get i).getD .none

/-- The bits from pos to pos + len - 1. -/
def run1 (pos len : Nat) : W := BitVec.ofNat 64 (Nat.shiftLeft (Nat.sub (Nat.pow 2 len) 1) pos)

def catAff (P : Trie Desc) (t : Nat) (E : Trie V) : List Slice → Nat → Option Aff
  | [], _ => some ([], 0#64)
  | s :: r, pos =>
    match toAff P t (valueOf E s.src), catAff P t E r (pos + s.len) with
    | some a, some b =>
      if Nat.ble (s.lo + s.len) 64 && Nat.ble (pos + s.len) 64 then
        some (((a.rot (pos + 64 - s.lo)).mask (run1 pos s.len)).xor b)
      else none
    | _, _ => none

/-- The value, by its name where the hint gives one. -/
def close (P : Trie Desc) (h : Hint) : Option Aff → V
  | none => .none
  | some ([], c) => .c c
  | some ([(m, F)], c) =>
    (match h.lane with
     | 0 => .lin h.step [(m, F)] c
     | k + 1 =>
       match target P h.step k with
       | some ((T, d), n) =>
         if sameW m ones && Nat.beq F (rotF T h.by_) then .nm n h.by_ (c ^^^ d.rotateLeft h.by_) else .none
       | none => .none)
  | some (l, c) => .lin h.step l c

def ternV (P : Trie Desc) (h : Hint) (i : Nat) (a b c : V) : V :=
  close P h (tern P h i (toAff P h.step a) (toAff P h.step b) (toAff P h.step c))

def opV (P : Trie Desc) (h : Hint) (o : Op) (a b c : V) (twice : Bool) : V :=
  match a, b, c with
  | .c x, .c y, .c z => .c (o.eval x y z)
  | _, _, _ =>
    match o, a, b with
    | .xor, .nm n r x, .c y => .nm n r (x ^^^ y)
    | .xor, _, _ => ternV P h 0x3c a b (.c 0)
    | .and, _, _ => ternV P h 0xc0 a b (.c 0)
    | .or, _, _ => ternV P h 0xfc a b (.c 0)
    | .tern i, _, _ => ternV P h i a b c
    | .mux, .c x, _ => if sameW x 0#64 then c else b
    | .add, _, _ => if twice then close P h ((toAff P h.step a).map fun a => (a.rot 1).mask (run1 1 63)) else .none
    | _, _, _ => .none

def turn (k : Nat) : V → V
  | .nm n r c => .nm n (Nat.mod (r + k) 64) (c.rotateLeft k)
  | .lin s l c => .lin s (sumRot k l) (c.rotateLeft k)
  | .c c => .c (c.rotateLeft k)
  | .none => .none

def catV (P : Trie Desc) (h : Hint) (E : Trie V) (l : List Slice) : V :=
  match l with
  | [s, t] =>
    if sameAtom s.src t.src && Nat.beq t.lo 0 && Nat.beq s.lo t.len && Nat.beq (s.lo + s.len) 64 && Nat.beq h.lane 0 then
      turn s.len (valueOf E s.src)
    else close P h (catAff P h.step E l 0)
  | _ => close P h (catAff P h.step E l 0)

/-! ## Calls -/

/-- What a function does: if its inputs are as ins says, for some words under the names, its results are as outs says. -/
structure Summary where
  prog : List Desc
  ins : List V
  outs : List V
  deriving Repr, Inhabited

def sameSum : Sum → Sum → Bool
  | [], [] => true
  | (m, F) :: l, (n, G) :: r => sameW m n && Nat.beq F G && sameSum l r
  | _, _ => false

def readsAs (P : Trie Desc) (t : Nat) (l : Sum) (c : W) (v : V) : Bool :=
  match toAff P t v with
  | some (r, d) => sameSum l r && sameW c d
  | none => false

/-- The value found is the value claimed. -/
def agrees (P : Trie Desc) : V → V → Bool
  | .none, _ => true
  | .c w, .c x => sameW w x
  | .nm n r c, .nm m s d => Nat.beq (r % 64) (s % 64) && sameW c d &&
      (sameName n m || match n, m with
        | .lane t k, _ => same P m k t
        | .form t F, .form s G => Nat.beq F G && (match P.get t with | some (.absorb s' []) => Nat.beq s s' | _ => false)
        | _, _ => false)
  | .lin t l c, v => readsAs P t l c v
  | u, .lin t l d => readsAs P t l d u
  | _, _ => false

def agreeAll (P : Trie Desc) (E : Trie V) : List V → List Atom → Bool
  | [], _ => true
  | _ :: _, [] => false
  | v :: r, a :: as => agrees P v (valueOf E a) && agreeAll P E r as

/-- A candidate for the caller's name of the word under an input. -/
def bind : V → V → Name
  | .nm _ _ c, .c d => .atom (.c (c ^^^ d))
  | _, .nm n _ _ => n
  | _, _ => .atom (.c 0)

def bindAll (E : Trie V) : List V → List Atom → List Name
  | v :: r, a :: as => bind v (valueOf E a) :: bindAll E r as
  | _, _ => []

def mapAtom (ns : Trie Name) : Atom → Name
  | .c w => .atom (.c w)
  | .n j => (ns.get j).getD (.atom (.c 0))

def mapName (ns : Trie Name) (μ : Trie Nat) : Name → Name
  | .atom a => mapAtom ns a
  | .lane s k => .lane ((μ.get s).getD 0) k
  | .form s F => .form ((μ.get s).getD 0) F

def sameAtoms (ns : Trie Name) : List Atom → List Atom → Bool
  | [], [] => true
  | a :: l, b :: r => sameName (mapAtom ns a) (.atom b) && sameAtoms ns l r
  | _, _ => false

def loads (P : Trie Desc) (ns : Trie Name) (s : Nat) (l : List Atom) : Nat → Bool
  | 0 => true
  | k + 1 => same P (mapAtom ns (l.getD k (.c 0))) k s && loads P ns s l k

def embeds (P : Trie Desc) (ns : Trie Name) (μ : Trie Nat) : Nat → List Desc → Bool
  | _, [] => true
  | t, d :: r =>
    (match d, P.get ((μ.get t).getD 0) with
     | .load l, some _ => loads P ns ((μ.get t).getD 0) l 25
     | .absorb s l, some (.absorb s' l') => Nat.beq ((μ.get s).getD 0) s' && sameAtoms ns l l'
     | .round s rc, some (.round s' rc') => Nat.beq ((μ.get s).getD 0) s' && sameName (mapAtom ns rc) (.atom rc')
     | .view s, _ => Nat.beq ((μ.get s).getD 0) ((μ.get t).getD 0)
     | _, _ => false) && embeds P ns μ (t + 1) r

def mapV (ns : Trie Name) (μ : Trie Nat) : V → V
  | .c w => .c w
  | .nm n r c =>
    (match mapName ns μ n with
     | .atom (.c w) => .c (w.rotateLeft r ^^^ c)
     | m => .nm m r c)
  | .lin t l c => .lin ((μ.get t).getD 0) l c
  | .none => .none

/-- Sums pass between functions in the words of a round only. -/
def plainV (Q : Trie Desc) : V → Bool
  | .lin t .. => isRound Q t
  | _ => true

def setAll (E : Trie V) : Nat → Nat → List V → Trie V
  | 0, _, _ => E
  | _ + 1, _, [] => E
  | n + 1, i, v :: r => setAll (E.set i v) n (i + 1) r

def callV (P : Trie Desc) (T : List (Nat × Summary)) (h : Hint) (E : Trie V) (f : Nat) (args : List Atom) : List V :=
  match T.lookup f with
  | none => []
  | some S =>
    let ns := Trie.ofList (bindAll E S.ins args)
    let μ := Trie.ofList h.states
    if (S.ins ++ S.outs).all (plainV (Trie.ofList S.prog)) && agreeAll P E (S.ins.map (mapV ns μ)) args && embeds P ns μ 0 S.prog then S.outs.map (mapV ns μ) else []

def keep (E : Trie V) (i : Nat) : V → Trie V
  | .none => E
  | v => E.set i v

def step (P : Trie Desc) (T : List (Nat × Summary)) (h : Hint) (E : Trie V) (i : Nat) : Stmt → Trie V
  | .op o a b c => keep E i (opV P h o (valueOf E a) (valueOf E b) (valueOf E c) (sameAtom a b))
  | .cat l => keep E i (catV P h E l)
  | .app f args k => setAll E k i (callV P T h E f args)
  | _ => E

/-- Evaluates E before it is passed on, so that a kernel does not nest all steps of a run. -/
def forced (E : Trie V) (k : Trie V → Trie V) : Trie V :=
  match E with
  | .nil => k .nil
  | .node v l r => k (.node v l r)

def run (P : Trie Desc) (T : List (Nat × Summary)) : List Stmt → List Hint → Nat → Trie V → Trie V
  | s :: r, h :: hs, i, E => forced (step P T h E i s) fun E => run P T r hs (Nat.add i s.width) E
  | _, _, _, E => E

def check (T : List (Nat × Summary)) (S : Summary) (f : Fn) (hs : List Hint) : Bool :=
  Nat.ble S.ins.length f.nIn &&
  agreeAll (Trie.ofList S.prog) (run (Trie.ofList S.prog) T f.body hs f.nIn (Trie.ofList S.ins)) S.outs f.outs

end PQ.Keccak
