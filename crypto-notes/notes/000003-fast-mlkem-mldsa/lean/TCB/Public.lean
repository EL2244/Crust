import TCB.Serves
import Gen.Text.Cleared
/-!
# The statement about the public functions

`api.c` selects a target by the number `cpu`, and calls the function of the target between the entry code and the exit code.
-/
namespace PQ
open NistP.Edge

/-- The conditions of a call in `ServesWith`. -/
def Meaning.Admits (μ : Meaning) (P : Program) (m : Mem) (args : List Val) (ins : List Bytes) : Prop :=
  P.Loaded m ∧ μ.sig.Fits m args ∧ μ.sig.Plain m args ∧ μ.sig.inCells m args = ins.map cells ∧ μ.pre ins

/-- What `ServesWith` says of the value and the memory after the call. -/
def Meaning.Gives (μ : Meaning) (m : Mem) (args : List Val) (ins : List Bytes) (v : Val) (m' : Mem) : Prop :=
  ((∃ outs, μ.post ins outs ∧ μ.sig.outCells m' args v = outs.map cells ∧
    if μ.sig.status then ∃ n, n < 2 ^ 64 ∧ v = .int n else v = .unset) ∨
    v = .int 0 ∧ μ.fails ins ∧ μ.sig.Spared args m m') ∧
  m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧
  ∀ b o, m'.cell b o = m.cell b o ∨ μ.sig.Writes args b o ∧ plainCell (m'.cell b o)

namespace Api

/-- `api.c` on one architecture; for each value of `cpu` the target, the entry code, if any, and the exit code. -/
structure Arch where
  text : Program
  target : Nat → String
  enter : Nat → Option String
  leave : Nat → String

def x86 (text : Program) : Arch where
  text := text
  target cpu := match cpu % 256 with | 1 => "avx2" | 2 => "avx512y" | 3 => "avx512" | 7 => "zen" | _ => "portable"
  enter _ := some "fastpq_edge_enter_x86"
  leave cpu := match cpu % 256 with
    | 1 => "fastpq_edge_leave_avx2" | 2 | 3 | 7 => "fastpq_edge_leave_avx512" | _ => "fastpq_edge_leave_sse2"

/-- Bit 8 says that the processor has DIT, bit 9 that it has the barrier SB. -/
def a64 (text : Program) : Arch where
  text := text
  target cpu := match cpu % 256 with | 4 => "neon" | 5 => "sha3" | 6 => "apple" | 8 => "v2" | _ => "portable"
  enter cpu := if cpu.testBit 8 then some (if cpu.testBit 9 then "fastpq_edge_enter_dit_sb" else "fastpq_edge_enter_dit") else none
  leave cpu := if cpu.testBit 8 then "fastpq_edge_leave_dit" else "fastpq_edge_leave_neon"

def enters : List String := ["fastpq_edge_enter_x86", "fastpq_edge_enter_dit", "fastpq_edge_enter_dit_sb"]
def leaves : List String :=
  ["fastpq_edge_leave_sse2", "fastpq_edge_leave_avx2", "fastpq_edge_leave_avx512", "fastpq_edge_leave_dit", "fastpq_edge_leave_neon"]

/-- What `api.c` is linked with: the C code of a target, its external functions, and the mode that the entry code finds. The observer sees
`view` of each event. -/
structure Below where
  P : Program
  X : Outside
  Λ : Leak
  mode : Nat
  view : Event → Event

/-- `Steady`, if `view` is the identity. -/
def Below.Serves (B : Below) (f : String) (μ : Meaning) : Prop :=
  ∃ shown : Nat → List Val → List Bytes → List Event, ServesWith B.P B.X B.Λ f μ fun n a s l => l.map B.view = shown n a s

variable (A : Arch) (B : Below) (cpu : Nat)

/-- The last clause of `Build.Proved` and `Port.Proved`, for the target that `cpu` selects. -/
def Offers (api : String → String → Meaning → Prop) : Prop :=
  ∀ f μ, api (A.target cpu) f μ → ∀ g, Like μ.sig g → B.Serves f { μ with sig := g }

/-- A call out of `api.c`. As the claims `enter` and `leave` state, the entry code returns the mode, the exit code the low half of its second
argument, and neither changes the memory of C. Any other call runs in the target. -/
def Answers (f : String) (args : List Val) (m : Mem) (v : Val) (m' : Mem) (l : List Event) : Prop :=
  if f ∈ enters then args = [] ∧ v = .int B.mode ∧ m' = m ∧ l = []
  else if f ∈ leaves then (∃ s r, args = [.int s, .int r] ∧ v = .int (r % 2 ^ 32)) ∧ m' = m ∧ l = []
  else Ev B.P B.X B.Λ (.call f args) #[] m (.ok [v]) #[] m' l

/-- A call of a function of `api.c` ends with the value `v`, the memory `m'` and the trace `l`. -/
def Runs (f : String) (args : List Val) (m : Mem) (v : Val) (m' : Mem) (l : List Event) : Prop :=
  ∃ X Λ, (∀ g a n w n', X g a n = some (w, n') → Answers B g a n w n' (Λ g a n)) ∧
    Ev A.text X Λ (.call f args) #[] m (.ok [v]) #[] m' l

/-- How a function gets `cpu`: as first argument, which it may also store in the key of `n` bytes that it prepares at argument `j`, or from
the prepared key or the hash state at argument `j`. -/
inductive Way where
  | given | stores (j n : Nat) | key (j : Nat) | state (j : Nat)
  deriving DecidableEq

/-- Prepared keys are the buffers aligned to 64 bytes, hash states those aligned to 8. -/
def way (g : Sig) : Way :=
  (g.params.zipIdx.findSome? fun
    | (.buffer _ 64 _ _ [] _, j) => some (.key j)
    | (.buffer n 64 .., j) => some (.stores j n)
    | (.buffer _ 8 .., j) => some (.state j)
    | _ => none).getD .given

def first : Way → List Val
  | .given | .stores .. => [.int cpu]
  | _ => []

/-- The four bytes at offset `o` of argument `j` hold the number `c`. -/
def Holds (m : Mem) (args : List Val) (j o c : Nat) : Prop :=
  ∃ p, args[j]? = some (.ptr p) ∧ some (m.read (plus p o) 4) = encode 4 (.int c)

/-- The tag of a key prepared with `cpu`: bit 31 is set, and for the portable target the low byte is cleared. -/
def tag : Nat := (if A.target cpu = "portable" then cpu / 256 * 256 else cpu) ||| 2 ^ 31

/-- Bit 31 is set, and the low byte is the value of a target of the architecture. -/
def Known (c : Nat) : Prop := c.testBit 31 ∧ (A.target c = "portable" → c % 256 = 0)

/-- A prepared key begins with its tag. A hash state has `cpu` after its 200 bytes. -/
def Finds (m : Mem) (args : List Val) : Way → Prop
  | .key j => Holds m args j 0 cpu ∧ Known A cpu
  | .state j => Holds m args j 200 cpu
  | _ => True

/-- A key gets its tag, or is cleared if the preparation fails. -/
def Seals (m' : Mem) (args : List Val) (r : Nat) : Way → Prop
  | .stores j n => if r = 0 then ∃ p, args[j]? = some (.ptr p) ∧ m'.read p n = .replicate n (.byte 0) else Holds m' args j 0 (tag A cpu)
  | _ => True

def clear : String := "fastpq_edge_clear_portable"

/-- The calls out of `api.c` and of `clear`, the accesses to memory and the sizes of new objects, without local objects (the blocks from `n` on)
of at most four bytes. The latest event is first. -/
def outer (n : Nat) (l : List Event) : List Event := l.filter fun
  | .call f _ => (A.text.funcs.lookup f).isNone || f == clear
  | .touch b _ k => b < n || 4 < k
  | .word k => 4 < k
  | .turn _ => false

/-- An access to `n` bytes at offset `o` of argument `j`. -/
def access (args : List Val) (j o n : Nat) : List Event :=
  match args[j]? with | some (.ptr p) => [.touch p.blk (p.off + o) n] | _ => []

def Way.reads (args : List Val) : Way → List Event
  | .key j => access args j 0 4
  | .state j => access args j 200 4
  | _ => []

def Way.writes (args : List Val) (r : Nat) : Way → List Event
  | .stores j n => access args j 0 (if r = 0 then n else 4)
  | _ => []

/-- In this order: `cpu` is read, the entry code is called, then the function of the target, the key is sealed, for the portable target
`clear` is called and a new object of the size listed for `f` is accessed whole, and the exit code is called with the mode and the status `r`. -/
def Encloses (f : String) (w : Way) (m : Mem) (args : List Val) (r : Nat) (l : List Event) : Prop :=
  let g := f ++ "_" ++ A.target cpu
  ∃ a v m' l' before after, ∃ e ∈ Text.cleared, f = "fastpq_" ++ e.1 ∧ Ev B.P B.X B.Λ (.call g a) #[] m (.ok [v]) #[] m' l' ∧
    l = after ++ l' ++ .call g a :: before ∧ outer A m.size before = (A.enter cpu).toList.map (.call · []) ++ w.reads args ∧
    outer A m.size after = .call (A.leave cpu) [.int (if (A.enter cpu).isSome then B.mode else 0), .int r] ::
      (if A.target cpu = "portable" then [.touch m.size 0 (1024 * e.2), .word (1024 * e.2), .call clear []] else []) ++ w.writes args r

/-- `args'` is `args`, except that the pointer to an empty string may be null. -/
def Nulled (g : Sig) (args args' : List Val) : Prop :=
  args'.length = args.length ∧ ∀ i : Nat, args'[i]? = args[i]? ∨ args'[i]? = some (.int 0) ∧ g.params[i]? matches some (.buffer 0 ..)

/-- The public function `f` satisfies the contract `μ` of the function of the target. Its trace is a function of the number of blocks in memory,
the arguments, the leakage of the contract and the status `r`, which is 1 if the function of the target returns nothing. -/
def Public (f : String) (μ : Meaning) : Prop :=
  let w := way μ.sig
  ∃ shown : Nat → List Val → List Bytes → Nat → List Event, ∀ m args ins args',
    μ.Admits B.P m args ins → Finds A cpu m args w → Nulled μ.sig args args' →
    ∃ r m' l, Runs A B f (first cpu w ++ args') m (if μ.sig.status || w matches .key _ then .int r else .unset) m' l ∧
      l.map B.view = shown m.size args' (μ.seen ins) r ∧
      (if μ.sig.status then μ.Gives m args ins (.int r) m' else r = 1 ∧ μ.Gives m args ins .unset m') ∧
      Seals A cpu m' args r w ∧ Encloses A B cpu f w m args' r l

/-- For a key without a known tag, `f` returns 0, writes nothing, calls nothing outside `api.c` and reads only the place of the tag. Its
trace is a function of bit 31, the number of blocks in memory and the arguments. -/
def Refuses (f : String) (g : Sig) : Prop :=
  ∃ shown : Bool → Nat → List Val → List Event, ∀ j m args args' c,
    way g = .key j → g.Fits m args → Nulled g args args' → Holds m args j 0 c → c < 2 ^ 32 → ¬Known A c →
    let l := shown (c.testBit 31) m.size args'
    Runs A B f args' m (.int 0) m l ∧ outer A m.size l = access args' j 0 4

/-- The contracts of the functions of a target carry over to the public functions. -/
def Exposes (api : String → String → Meaning → Prop) : Prop :=
  ∀ B cpu f μ g, cpu < 2 ^ 32 → api (A.target cpu) (f ++ "_" ++ A.target cpu) μ → Like μ.sig g →
    (B.Serves (f ++ "_" ++ A.target cpu) { μ with sig := g } → Public A B cpu f { μ with sig := g }) ∧ Refuses A B f g

/-! ## Prepared keys, without their layout -/

/-- A function that takes a prepared key, and the contract `ν` of the function that takes the encoded key as argument `j` and input `i`. -/
structure Use where
  f : String
  ν : Meaning
  j : Nat
  i : Nat

/-- The contract `ν` for the encoded key `key`, with `n` bytes that are only read in its place. -/
def Use.at (u : Use) (key : Bytes) (n : Nat) : Meaning where
  sig := { u.ν.sig with params := u.ν.sig.params.set u.j (.buffer n 64 [] [] [] false) }
  pre x := u.ν.pre (x.insertIdx u.i key)
  post x := u.ν.post (x.insertIdx u.i key)
  fails x := u.ν.fails (x.insertIdx u.i key)

/-- With the cells `c` as prepared key, at any place and time, the function does what `ν` states for `key`. -/
def StandsFor (c : List Cell) (key : Bytes) (u : Use) : Prop :=
  ∀ g m args ins p, Like (u.at key c.length).sig g → let μ := { u.at key c.length with sig := g }
    μ.Admits B.P m args ins → args[u.j]? = some (.ptr p) → m.read p c.length = c →
    ∃ v m' l, Runs A B u.f args m v m' l ∧ μ.Gives m args ins v m'

/-- The signature `params` and the precondition `pre`. -/
def taking (params : List Param) (pre : List Bytes → Prop) : Meaning := { sig := { a64 := false, params }, pre, post := fun _ _ => True }

/-- `f` makes of an encoded key of `size` bytes a prepared key of `n` bytes that stands for it, also if the key is rejected. -/
def Prepares (f : String) (n size : Nat) (pre : List Bytes → Prop) (uses : List Use) : Prop :=
  ∀ m p q key, (taking [.scratch n, .input size] pre).Admits B.P m [.ptr p, .ptr q] [key] →
    ∃ v m' l, Runs A B f [.int cpu, .ptr p, .ptr q] m v m' l ∧ ∀ u ∈ uses, StandsFor A B (m'.read p n) key u

/-- `f` writes the public key of the pair that `Pair` assigns to the seed and a prepared key that stands for the private key, or returns 0. -/
def Generates (f : String) (size n seed : Nat) (pre fails : List Bytes → Prop) (Pair : Bytes → Bytes → Bytes → Prop) (uses : List Use) : Prop :=
  ∀ m o p q ξ, (taking [.output size, .scratch n, .input seed] pre).Admits B.P m [.ptr o, .ptr p, .ptr q] [ξ] →
    ∃ v m' l, Runs A B f [.int cpu, .ptr o, .ptr p, .ptr q] m v m' l ∧ (v = .int 0 ∧ fails [ξ] ∨
      v ≠ .int 0 ∧ ∃ pk sk, Pair ξ pk sk ∧ m'.read o size = cells pk ∧ ∀ u ∈ uses, StandsFor A B (m'.read p n) sk u)

end Api
end PQ
