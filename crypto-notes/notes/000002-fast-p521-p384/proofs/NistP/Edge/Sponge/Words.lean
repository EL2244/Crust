import NistP.Edge.Rules
import NistP.Edge.Ops
import NistP.Edge.Sponge.Cells
/-!
# Running code on words that are not known

An evaluator for pieces of code whose branches and places are fixed by numbers that are known, and which compute on
64-bit words by xor, and, or and shifts.  It gives each word as a term in the words at the start.  Proved sound for `Wp`.
-/
namespace NistP.Edge.Words

inductive Term where
  | var (i : Nat) | const (n : Nat) | not (a : Term)
  | xor (a b : Term) | and (a b : Term) | or (a b : Term) | shl (a : Term) (n : Nat) | shr (a : Term) (n : Nat)
  deriving DecidableEq, Repr, Inhabited

def Term.den (σ : Nat → UInt64) : Term → UInt64
  | .var i => σ i
  | .const n => UInt64.ofNat n
  | .not a => ~~~ a.den σ
  | .xor a b => a.den σ ^^^ b.den σ
  | .and a b => a.den σ &&& b.den σ
  | .or a b => a.den σ ||| b.den σ
  | .shl a n => a.den σ <<< UInt64.ofNat n
  | .shr a n => a.den σ >>> UInt64.ofNat n

def Term.beq : Term → Term → Bool
  | .var i, u => match u with | .var j => Nat.beq i j | _ => false
  | .const i, u => match u with | .const j => Nat.beq i j | _ => false
  | .not a, u => match u with | .not c => a.beq c | _ => false
  | .xor a b, u => match u with | .xor c d => a.beq c && b.beq d | _ => false
  | .and a b, u => match u with | .and c d => a.beq c && b.beq d | _ => false
  | .or a b, u => match u with | .or c d => a.beq c && b.beq d | _ => false
  | .shl a i, u => match u with | .shl c j => Nat.beq i j && a.beq c | _ => false
  | .shr a i, u => match u with | .shr c j => Nat.beq i j && a.beq c | _ => false

theorem Term.eq_of_beq : ∀ {a b : Term}, a.beq b = true → a = b := by
  intro a
  induction a <;> intro b h <;> cases b <;> simp only [Term.beq, Bool.and_eq_true, Nat.beq_eq, Bool.false_eq_true] at h <;>
    simp_all <;> grind

/-- Tables in which a table lookup takes few steps. -/
inductive Tab (α : Type) where
  | leaf | node (v : α) (l r : Tab α)
  deriving Repr, Inhabited

namespace Tab
variable {α : Type}
def get : Tab α → Nat → Option α
  | leaf, _ => none
  | node v l r, n => cond (Nat.beq n 0) (some v) (cond (Nat.beq (n % 2) 1) (l.get (n / 2)) (r.get (n / 2 - 1)))
def set : Tab α → Nat → α → Tab α
  | leaf, _, _ => leaf
  | node v l r, n, x =>
    cond (Nat.beq n 0) (node x l r) (cond (Nat.beq (n % 2) 1) (node v (l.set (n / 2) x) r) (node v l (r.set (n / 2 - 1) x)))
def map (f : α → α) : Tab α → Tab α
  | leaf => leaf
  | node v l r => node (f v) (l.map f) (r.map f)
def build : Nat → (Nat → α) → Tab α
  | 0, _ => leaf
  | d + 1, f => node (f 0) (build d fun k => f (2 * k + 1)) (build d fun k => f (2 * k + 2))
def make (n : Nat) (f : Nat → α) : Tab α := build (n.log2 + 1) f

theorem get_set : ∀ (t : Tab α) (n k : Nat) (x : α), (t.set n x).get k = if n = k then (t.get k).map (fun _ => x) else t.get k
  | leaf, _, _, _ => by simp [get, set]
  | node v l r, n, k, x => by
    have hl := get_set l (n / 2) (k / 2) x
    have hr := get_set r (n / 2 - 1) (k / 2 - 1) x
    simp only [set, Bool.cond_eq_ite, Nat.beq_eq]
    split <;> (try split) <;> simp only [get, Bool.cond_eq_ite, Nat.beq_eq, hl, hr] <;> grind
theorem get_map (f : α → α) : ∀ (t : Tab α) (k : Nat), (t.map f).get k = (t.get k).map f
  | leaf, _ => rfl
  | node v l r, k => by simp only [map, get, Bool.cond_eq_ite, get_map f l, get_map f r]; grind
theorem get_build : ∀ (d : Nat) (f : Nat → α) (k : Nat) (x : α), (build d f).get k = some x → x = f k
  | 0, _, _, _, h => by cases h
  | d + 1, f, k, x, h => by
    simp only [build, get, Bool.cond_eq_ite, Nat.beq_eq] at h
    split at h
    · cases h; subst_vars; rfl
    · split at h
      · rw [get_build d _ _ _ h]; congr 1; omega
      · rw [get_build d _ _ _ h]; congr 1; omega
end Tab

inductive SVal where
  | keep                           -- a variable that has its value of the start
  | junk
  | num (n : Nat)
  | word (t : Term)
  | ptr (k lo hi off : Nat)        -- in region k
  deriving DecidableEq, Repr, Inhabited

/-- Variables, and regions of words: the first is written, the others that are given are read, then local objects. -/
structure St where
  vars : Tab SVal
  regs : List (Nat × Tab (Option Term))      -- the number of words, and the words
  deriving Repr, Inhabited

/-- The number of variables and of given regions, the regions of constant objects, and names for terms that are stored. -/
structure Ctx where
  vars : Nat
  given : Nat
  globs : List (Nat × Nat)
  name : Nat → Term → Term := fun _ t => t

inductive Out where
  | val (w : SVal) | brk
  deriving DecidableEq, Repr, Inhabited

def SVal.term : SVal → Option Term
  | .word t => some t
  | .num n => if n < 2 ^ 64 then some (.const n) else none
  | _ => none

def u64 (t : Ty) : Bool := t.bits == 64 && !t.signed

def binop (o : Op) (t : Ty) : SVal → SVal → Option SVal
  | .num a, .num b => (o.eval t a b).map .num
  | a, b =>
    match o, a.term, b.term, b with
    | .xor, some x, _, .num 18446744073709551615 => some (.word (.not x))
    | .xor, some x, some y, _ => some (.word (.xor x y))
    | .and, some x, some y, _ => some (.word (.and x y))
    | .or, some x, some y, _ => some (.word (.or x y))
    | .shl, some x, _, .num n => if u64 t && t.wraps && n < 64 then some (.word (.shl x n)) else none
    | .shr, some x, _, .num n => if u64 t && n < 64 then some (.word (.shr x n)) else none
    | _, _, _, _ => none

def SVal.outlive (n : Nat) : SVal → SVal
  | .ptr k lo hi off => if k < n then .ptr k lo hi off else .junk
  | w => w

def Out.outlive (n : Nat) : Out → Out
  | .val w => .val (w.outlive n)
  | .brk => .brk

def St.len (S : St) (k : Nat) : Nat := (S.regs.getD k (0, .leaf)).1
def St.at (S : St) (k j : Nat) : Option Term := if j < S.len k then ((S.regs.getD k (0, .leaf)).2.get j).getD none else none
def St.put (S : St) (k j : Nat) (t : Term) : St :=
  { S with regs := S.regs.set k (S.len k, (S.regs.getD k (0, .leaf)).2.set j (some t)) }

/-- Goes on with a value. -/
def andThen (r : Option (Out × St)) (f : SVal → St → Option (Out × St)) : Option (Out × St) :=
  match r with
  | some (.val w, S) => f w S
  | r => r

/-- Goes on with a value; nothing else may come. -/
def withVal (r : Option (Out × St)) (f : SVal → St → Option (Out × St)) : Option (Out × St) :=
  match r with
  | some (.val w, S) => f w S
  | _ => none

abbrev Res := Option (Out × St)

section
variable (C : Ctx) (r : Code → St → Res)

def doGet (x : Nat) (S : St) : Res :=
  match (S.vars.get x).getD .keep with
  | .keep | .junk => none
  | w => if x < C.vars then some (.val w, S) else none
def doSet (x : Nat) (e : Code) (S : St) : Res := withVal (r e S) fun w S =>
  if x < C.vars ∧ w ≠ .keep then some (.val w, { S with vars := S.vars.set x w }) else none
def doBin (o : Op) (t : Ty) (a b : Code) (S : St) : Res :=
  withVal (r a S) fun x S => withVal (r b S) fun y S => (binop o t x y).map fun w => (.val w, S)
def doCast (s t : Ty) (a : Code) (S : St) : Res := withVal (r a S) fun x S =>
  match x with
  | .num n => some (.val (.num (t.pat (s.val n))), S)
  | .word w => if u64 s && t.bits == 64 then some (.val (.word w), S) else none
  | _ => none
def doStep (size : Int) (t : Ty) (p i : Code) (S : St) : Res := withVal (r p S) fun x S => withVal (r i S) fun y S =>
  match x, y with
  | .ptr k lo hi off, .num n =>
    if (lo : Int) ≤ off + size * t.val n ∧ off + size * t.val n ≤ hi then
      some (.val (.ptr k lo hi (off + size * t.val n).toNat), S) else none
  | _, _ => none
def doNarrow (p : Code) (n : Nat) (S : St) : Res := withVal (r p S) fun x S =>
  match x with
  | .ptr k lo hi off => if lo ≤ off ∧ off + n ≤ hi then some (.val (.ptr k off (off + n) off), S) else none
  | _ => none
def doLoad (p : Code) (S : St) : Res := withVal (r p S) fun x S =>
  match x with
  | .ptr k lo hi off => if lo ≤ off ∧ off + 8 ≤ hi ∧ off % 8 = 0 then (S.at k (off / 8)).map fun t => (.val (.word t), S) else none
  | _ => none
def doStore (p e : Code) (S : St) : Res := withVal (r p S) fun x S => withVal (r e S) fun y S =>
  match x, y.term with
  | .ptr k lo hi off, some t =>
    if lo ≤ off ∧ off + 8 ≤ hi ∧ off % 8 = 0 ∧ (k = 0 ∨ C.given ≤ k) then
      some (.val y, S.put k (off / 8) (C.name (off / 8) t)) else none
  | _, _ => none
def doScope (x n al : Nat) (body : Code) (S : St) : Res :=
  if x < C.vars ∧ n % 8 = 0 ∧ al % 8 = 0 then
    (r body ⟨S.vars.set x (.ptr S.regs.length 0 n 0), S.regs ++ [(n / 8, .make (n / 8) fun _ => none)]⟩).map fun r =>
      (r.1.outlive S.regs.length, ⟨r.2.vars.map (·.outlive S.regs.length), r.2.regs.take S.regs.length⟩)
  else none
def doIte (c a b : Code) (S : St) : Res := withVal (r c S) fun x S =>
  match x with
  | .num n => if n = 0 then r b S else r a S
  | _ => none
def doLoop (body next : Code) (S : St) : Res :=
  match andThen (r body S) fun _ S => r next S with
  | some (.val _, S) => r (.loop body next) S
  | some (.brk, S) => some (.val .junk, S)
  | none => none

def one (c : Code) (S : St) : Res :=
  match c with
  | .unset => some (.val .junk, S)
  | .num n => some (.val (.num n), S)
  | .glob g => (C.globs.lookup g).map fun k => (.val (.ptr k 0 (8 * S.len k) 0), S)
  | .get x => doGet C x S
  | .set x e => doSet C r x e S
  | .bin o t a b => doBin r o t a b S
  | .cast s t a => doCast r s t a S
  | .step size t p i => doStep r size t p i S
  | .narrow p n => match n with | .num n => doNarrow r p n S | _ => none
  | .load n p => if n = 8 then doLoad r p S else none
  | .store n p e => if n = 8 then doStore C r p e S else none
  | .scope x n al body => match n with | .num n => doScope C r x n al body S | _ => none
  | .seq a b => andThen (r a S) fun _ S => r b S
  | .ite c a b => doIte r c a b S
  | .loop body next => doLoop r body next S
  | .brk => some (.brk, S)
  | _ => none
end

def ex (C : Ctx) : Nat → Code → St → Res
  | 0 => fun _ _ => none
  | f + 1 => one C (ex C f)

end NistP.Edge.Words
