import Proof.Left.Check
import NistP.Edge.Memory
/-! # The relation between a state of the checker and the states of two runs -/
namespace PQ.Left
open NistP.Edge

/-- What the relation uses of a memory. -/
structure View where
  size : Nat
  extent : Nat → Nat
  cell : Nat → Nat → Cell

def view (m : Mem) : View := ⟨m.size, m.extent, m.cell⟩
def View.read (m : View) (b off n : Nat) : List Cell := (List.range n).map fun i => m.cell b (off + i)

/-- The number of blocks at the call, the blocks of the arguments, the constant data, the bytes of arguments that are equal at the return,
and the arguments. -/
structure Ctx where
  size : Nat
  blk : Nat → Nat
  data : Nat
  const : Nat → Nat → Cell
  wide : Nat → Nat
  after : Nat → Nat → Prop
  given : Nat → Val
  le : data ≤ size
  old : ∀ j b, size ≤ b → (given j).outlive b = given j

variable (Γ : Ctx)

def Ctx.at : Ref → Nat
  | .arg j => Γ.blk j
  | .glob g => g
  | .loc i => Γ.size + i

def Ctx.Real : Ref → Prop
  | .arg j => Γ.blk j < Γ.size
  | .glob g => g < Γ.data
  | .loc _ => True

def V.Is : V → Val → Prop
  | .k n, x => x = .int n
  | .ptr r o, x => Γ.Real r ∧ ∃ p, x = .ptr p ∧ p.blk = Γ.at r ∧ ∀ k, o = some k → p.off = k
  | .fn f, x => x = .fn f
  | .text j, x => x = Γ.given j ∧ (Γ.given (j + 1) = .int 0 ∨ Γ.Real (.arg j) ∧ ∃ p, x = .ptr p ∧ p.blk = Γ.blk j ∧ p.off = 0)
  | .length j, x => x = Γ.given (j + 1)
  | _, _ => True

def Vals (l : List V) (x : List Val) : Prop := l.length = x.length ∧ ∀ (i : Nat) a y, l[i]? = some a → x[i]? = some y → a.Is Γ y
def Same (l : List V) (x x' : List Val) : Prop := ∀ (i : Nat) a, l[i]? = some a → a.isHigh = false → x[i]? = x'[i]?

def Res.Is : Res → End → Prop
  | .ok l, e => ∃ x, e = .ok x ∧ Vals Γ l x
  | .brk, e => e = .error .brk
  | .cont, e => e = .error .cont
  | .ret a, e => ∃ x, e = .error (.ret x) ∧ a.Is Γ x

def Res.Same : Res → End → End → Prop
  | .ok l, .ok x, .ok x' => Left.Same l x x'
  | .ret a, e, e' => a.isHigh = false → e = e'
  | _, _, _ => True

def Obj.Differs (o : Obj) (i : Nat) : Prop := o.high.testBit i = true ∨ o.rest = true ∧ o.size ≤ i

/-- What holds of the memory of each run. -/
structure Holds (s : S) (m : View) : Prop where
  size : m.size = Γ.size + s.locs.length
  const : ∀ g, g < Γ.data → m.cell g = Γ.const g ∧ m.extent g = Γ.wide g
  extent : ∀ r o, s.obj r = some o → Γ.Real r → o.out = true → o.free = false → m.extent (Γ.at r) = o.size
  apart : ∀ r r' o, s.obj r = some o → o.out = true → Γ.Real r → Γ.Real r' → r ≠ r' → Γ.at r ≠ Γ.at r' ∨ m.extent (Γ.at r) = 0
  facts : ∀ x ∈ s.facts, Γ.Real x.r ∧ ∃ y, decode (m.read (Γ.at x.r) x.off x.n) = some y ∧ x.v.Is Γ y
  low : ∀ x ∈ s.facts, x.v.isHigh = false
  after : ∀ j o i, s.args[j]? = some o → o.after.testBit i = true ∨ o.fixed.testBit i = true → Γ.after j i

/-- The bytes that may not differ are equal. -/
structure Equal (s : S) (m m' : View) : Prop where
  cells : ∀ r o i, s.obj r = some o → Γ.Real r → ¬o.Differs i → m.cell (Γ.at r) i = m'.cell (Γ.at r) i
  facts : ∀ x ∈ s.facts, m.read (Γ.at x.r) x.off x.n = m'.read (Γ.at x.r) x.off x.n

/-- A byte that is not written again differs, against the premise on the return. -/
def Bad (s : S) (m m' : View) : Prop :=
  ∃ j o i, s.args[j]? = some o ∧ Γ.Real (.arg j) ∧ o.fixed.testBit i = true ∧ m.cell (Γ.blk j) i ≠ m'.cell (Γ.blk j) i

/-- From `s` to `t`, for the memories alone: under `A`, equal memories stay equal, and `Q` holds. -/
structure Moves (s : S) (m m' : View) (t : S) (n n' : View) (A Q : Prop) : Prop where
  one : Holds Γ t n
  two : Holds Γ t n'
  top : t.locs.length = s.locs.length
  bad : Bad Γ s m m' → Bad Γ t n n'
  eq : Equal Γ s m m' → A → Bad Γ t n n' ∨ Equal Γ t n n' ∧ Q

variable {Γ}

theorem Moves.trans {s t u m m' n n' k k'} {A B Q R : Prop} (h : Moves Γ s m m' t n n' A Q) (g : Moves Γ t n n' u k k' B R) (a : A → Q → B) :
    Moves Γ s m m' u k k' A (Q ∧ R) :=
  ⟨g.one, g.two, g.top.trans h.top, g.bad ∘ h.bad, fun e x => (h.eq e x).elim (.inl ∘ g.bad) fun y => (g.eq y.1 (a x y.2)).imp_right fun z => ⟨z.1, y.2, z.2⟩⟩

theorem Moves.mono {s t m m' n n'} {A B Q R : Prop} (h : Moves Γ s m m' t n n' A Q) (a : B → A) (q : B → Q → R) : Moves Γ s m m' t n n' B R :=
  ⟨h.one, h.two, h.top, h.bad, fun e x => (h.eq e (a x)).imp_right fun y => ⟨y.1, q x y.2⟩⟩

theorem Moves.refl {s m m'} {A : Prop} (h : Holds Γ s m) (h' : Holds Γ s m') : Moves Γ s m m' s m m' A True := ⟨h, h', rfl, id, fun e _ => .inr ⟨e, trivial⟩⟩

/-- `n` differs from `m` at most in block `b`, at the offsets in `W`. -/
structure Changed (m n : View) (b : Nat) (W : Nat → Prop) : Prop where
  size : n.size = m.size
  extent : n.extent = m.extent
  cell : ∀ c o, n.cell c o = m.cell c o ∨ c = b ∧ o < m.extent b ∧ W o

/-- A configuration of a run. -/
structure Conf where
  v : Array Val
  m : Mem

variable (Γ)

structure Both (s : S) (c c' : Conf) : Prop where
  one : Holds Γ s (view c.m)
  two : Holds Γ s (view c'.m)
  vars : Vals Γ s.vars c.v.toList
  vars' : Vals Γ s.vars c'.v.toList

/-- From `s` to `t`, with the variables. -/
structure Steps (s : S) (c c' : Conf) (t : S) (d d' : Conf) (A Q : Prop) : Prop where
  mem : Moves Γ s (view c.m) (view c'.m) t (view d.m) (view d'.m) (Same s.vars c.v.toList c'.v.toList ∧ A) (Same t.vars d.v.toList d'.v.toList ∧ Q)
  vars : Vals Γ t.vars d.v.toList
  vars' : Vals Γ t.vars d'.v.toList

/-- `t` says no more than `s`. -/
def Le (s t : S) : Prop := ∀ c c', Both Γ s c c' → Steps Γ s c c' t c c' True True

def Res.Le (a b : Res) : Prop := ∀ e, (a.Is Γ e → b.Is Γ e) ∧ ∀ e', a.Is Γ e → a.Is Γ e' → a.Same e e' → b.Same e e'

variable {Γ}

theorem Steps.both {s t c c' d d' A Q} (h : Steps Γ s c c' t d d' A Q) : Both Γ t d d' := ⟨h.mem.one, h.mem.two, h.vars, h.vars'⟩

theorem Steps.trans {s t u c c' d d' e e'} {A B Q R : Prop} (h : Steps Γ s c c' t d d' A Q) (g : Steps Γ t d d' u e e' B R) (a : A → Q → B) :
    Steps Γ s c c' u e e' A (Q ∧ R) :=
  ⟨(h.mem.trans g.mem fun x y => ⟨y.1, a x.2 y.2⟩).mono id fun _ y => ⟨y.2.1, y.1.2, y.2.2⟩, g.vars, g.vars'⟩

theorem Steps.mono {s t c c' d d'} {A B Q R : Prop} (h : Steps Γ s c c' t d d' A Q) (a : B → A) (q : B → Q → R) : Steps Γ s c c' t d d' B R :=
  ⟨h.mem.mono (fun x => ⟨x.1, a x.2⟩) fun x y => ⟨y.1, q x.2 y.2⟩, h.vars, h.vars'⟩

theorem Steps.refl {s c c'} {A : Prop} (h : Both Γ s c c') : Steps Γ s c c' s c c' A True :=
  ⟨(Moves.refl h.one h.two).mono id fun x _ => ⟨x.1, trivial⟩, h.vars, h.vars'⟩

/-- What the checker assumes of a flow. -/
def Agree (h : List Nat) (i i' : List Bytes) : Prop := ∀ (j k : Nat), (h.getD j 0).testBit k = false → (i.getD j [])[k]? = (i'.getD j [])[k]?

def Flow.Ok (F : Flow) (μ : Meaning) : Prop :=
  ∀ h known o i i' u u', F h known = some o → h.length = μ.sig.inSizes.length → i.map (·.length) = μ.sig.inSizes → i'.map (·.length) = μ.sig.inSizes →
    Agree h i i' → (∀ (j : Nat) n, known[j]? = some (some n) → n < 2 ^ 64 ∧ Spec.Keccak.little (i.getD j []) = n) → μ.post i u → μ.post i' u' →
    u.map (·.length) = μ.sig.outSizes → u'.map (·.length) = μ.sig.outSizes → o.length = μ.sig.outSizes.length ∧ Agree o u u'

/-- Each contract that a call may fit has a row. -/
def Lists (R : String → Meaning → Prop) (rows : String → List V → Option (List Row)) : Prop :=
  ∀ f a l μ, rows f a = some l → R f μ → admits μ.sig.params a = true → ∃ g ∈ l, g.params = μ.sig.params ∧ g.status = μ.sig.status ∧ g.flow.Ok μ

/-- The external functions satisfy the contracts `R`, are local, and are defined only where a contract applies. -/
structure Tame (R : String → Meaning → Prop) (X : Outside) : Prop where
  obeys : ∀ f μ, R f μ → Obeys X f μ ∧ Local X f μ
  one : ∀ f μ μ' m m' args, R f μ → R f μ' → μ.sig.Fits m args true → μ'.sig.Fits m' args true → μ = μ'
  only : ∀ f args m r, X f args m = some r → ∃ μ, R f μ ∧ μ.sig.Fits m args true ∧ (∃ ins, Fills (μ.sig.inCells m args) ins) ∧
    ∀ ins, Fills (μ.sig.inCells m args) ins → μ.pre ins

end PQ.Left
