import TCB.Means
import TCB.Big
/-! # The statement about a C function -/
namespace PQ
open NistP.Edge

def plainCell (c : Cell) : Prop := c = .unset ∨ ∃ x, c = .byte x

/-- The buffers hold no pointers. -/
def Sig.Plain (g : Sig) (m : Mem) (args : List Val) : Prop :=
  ∀ n a i o j pub p, (Param.buffer n a i o j pub, Val.ptr p) ∈ g.params.zip args → ∀ k, k < n → plainCell (m.cell p.blk (p.off + k))

/-- Every byte of a buffer for secret results is unchanged or zero (buffers with clobbered spans excepted). -/
def Sig.Spared (g : Sig) (args : List Val) (m m' : Mem) : Prop :=
  ∀ n a i o p, (Param.buffer n a i o [] false, Val.ptr p) ∈ g.params.zip args → o ≠ [] → ∀ k, k < n →
    m'.cell p.blk (p.off + k) = m.cell p.blk (p.off + k) ∨ m'.cell p.blk (p.off + k) = .byte 0

/-- A call with valid arguments, whose inputs are initialised and satisfy the precondition, terminates. It gives its results or fails, and
writes only results and clobbered spans. `T` relates the trace to the number of blocks in memory, the arguments and the leakage of the contract. -/
def ServesWith (P : Program) (X : Outside) (Λ : Leak) (name : String) (μ : Meaning)
    (T : Nat → List Val → List Bytes → List Event → Prop) : Prop :=
  ∀ m args ins, P.Loaded m → μ.sig.Fits m args → μ.sig.Plain m args → μ.sig.inCells m args = ins.map cells → μ.pre ins →
    ∃ v m' l, Ev P X Λ (.call name args) #[] m (.ok [v]) #[] m' l ∧ T m.size args (μ.seen ins) l ∧
      ((∃ outs, μ.post ins outs ∧ μ.sig.outCells m' args v = outs.map cells ∧
        if μ.sig.status then ∃ n, n < 2 ^ 64 ∧ v = .int n else v = .unset) ∨
        v = .int 0 ∧ μ.fails ins ∧ μ.sig.Spared args m m') ∧
      m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧
      ∀ b o, m'.cell b o = m.cell b o ∨ μ.sig.Writes args b o ∧ plainCell (m'.cell b o)

/-- In constant time: the trace is a function of these three. -/
def Steady (P : Program) (X : Outside) (Λ : Leak) (name : String) (μ : Meaning) : Prop :=
  ∃ shown : Nat → List Val → List Bytes → List Event, ServesWith P X Λ name μ fun n a s l => l = shown n a s

/-- Strings as events of a trace. -/
def spelled (l : List Bytes) : List Event := l.flatMap fun b => .word b.length :: b.map (.word ·.toNat)

/-- The areas of a signature as events of a trace. -/
def Sig.touched (g : Sig) (m : Mem) (args : List Val) : List Event :=
  (((g.params.zip args).mapM fun x : Param × Val => x.1.areas m x.2).getD []).flatten.map fun a => .touch a.at'.blk a.at'.off a.size

/-- A routine leaks its areas and the leakage of its contract, provided that this does not depend on uninitialised memory. -/
def Shows (Λ : Leak) (name : String) (μ : Meaning) : Prop :=
  ∀ m args s, μ.sig.Fits m args true → (∃ ins, Fills (μ.sig.inCells m args) ins) →
    (∀ ins, Fills (μ.sig.inCells m args) ins → μ.seen ins = s) → Λ name args m = spelled s ++ μ.sig.touched m args

/-- In a signature, a string of any length. -/
def Param.free : Param := .buffer 0 1 [(0, 0)] [] [] false

def isFree : Param → Bool
  | .buffer 0 1 [(0, 0)] [] [] false => true
  | _ => false

/-- `g'` is `g` with a length chosen for each string of arbitrary length. -/
def Like (g g' : Sig) : Prop :=
  g'.status = g.status ∧ g'.params.length = g.params.length ∧
    ∀ x ∈ g.params.zip g'.params, if isFree x.1 then ∃ n, x.2 = .input n else x.2 = x.1

/-- Under any round function π and any external functions that satisfy the contracts `R π`, each function of `api π` satisfies its contract. One function,
chosen before all of these, gives the trace from the number of blocks in memory, the arguments, the leakage of the contract and its view of π. -/
def Blind (P : Program) (R api : Perm → String → Meaning → Prop) : Prop :=
  ∃ shown : String → Sig → Nat → List Val → List Bytes → View → List Event,
    ∀ (π : Perm) X Λ, (∀ f μ, R π f μ → Obeys X f μ ∧ Shows Λ f μ) → ∀ f μ, api π f μ → ∀ g, Like μ.sig g →
      ServesWith P X Λ f { μ with sig := g } fun n a s l => l = shown f g n a s (μ.view s)

end PQ
