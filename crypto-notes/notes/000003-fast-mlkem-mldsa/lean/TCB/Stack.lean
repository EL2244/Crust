import TCB.Claim
/-!
# The stack pointer at every step

A signal handler may run between any two instructions and overwrite the stack below the stack pointer, on x86-64 below the red zone of 128 bytes.
-/
namespace PQ
open Isa Isa.Core Isa.X86

/-- The byte at `a` lies in the stack area of the routine, which ends at `top`, and a handler may overwrite it. -/
def Sig.exposed (g : Sig) (top : W) (s : State) (a : W) : Bool :=
  (top - s.reg g.sp).toNat + (if g.a64 then 0 else 128) < (top - a).toNat && (top - a).toNat ≤ g.stack

/-- As `Steps`, where the exposed bytes take the values of `h t` before step `t`. At each step the stack pointer lies at most 512 bytes
below `top`, no exposed byte is accessed, and the locations `fixed` keep their values. -/
inductive Interrupted (env : Env) (g : Sig) (fixed : List Loc) (top : W) : (Nat → Loc → W) → (Nat → Mem) → State → State → List Event → Prop
  | done {u h s} : Interrupted env g fixed top u h s s []
  | step {u h s s1 e s' tr} : step env (u 0) { s with mem := fun a => if g.exposed top s a then h 0 a else s.mem a } = some (s1, e) →
      (top - s.reg g.sp).toNat ≤ 512 → (∀ k < e.size, g.exposed top s (e.addr + .ofNat 64 k) = false) → (∀ l ∈ fixed, s1.reg l = s.reg l) →
      Interrupted env g fixed top (fun t => u (t + 1)) (fun t => h (t + 1)) s1 s' tr → Interrupted env g fixed top u h s s' (e :: tr)

/-- Up to the return, every run from `s` is also a run under any handlers, with the same trace, registers and memory outside the stack area. -/
def Undisturbed (env : Env) (g : Sig) (fixed : List Loc) (u : Nat → Loc → W) (s : State) : Prop :=
  let top := s.reg g.sp
  ∀ s' tr h, Steps env u s s' tr → (∀ e ∈ tr, e.rip ≠ if g.a64 then s.reg A64.link else s.mem.word top 8 0) →
    ∃ t, Interrupted env g fixed top u h s t tr ∧ t.reg = s'.reg ∧ t.rip = s'.rip ∧
      ∀ a, t.mem a = s'.mem a ∨ 0 < (top - a).toNat ∧ (top - a).toNat ≤ g.stack

/-- The page of 4 KiB with this number lies below the last 4 GiB of the address space and apart from the areas, given by start and size. -/
abbrev Spare (page : Nat) (areas : List (W × Nat)) : Prop :=
  4096 * page + 4096 ≤ 2 ^ 64 - 2 ^ 32 ∧ ∀ a ∈ areas, a.1.toNat + a.2 ≤ 4096 * page ∨ 4096 * page + 4096 ≤ a.1.toNat

/-- `Undisturbed` for the calls that `c` and `P` allow, placed as in `Acts`, whose memory leaves some page spare. -/
def Framed (p : Program) (c : Contract) (P : List W → Prop) (g : Sig) (fixed : List Loc) : Prop :=
  ∀ env β x s u page, Loaded env p → Layout env p c β → (∀ b, (β b).toNat < 2 ^ 64 - 2 ^ 32) →
    Spare page ((c.all p).map fun r => (β r.base, r.hi)) → c.Pre env p β x s → P x → Undisturbed env g fixed u s

/-- MXCSR; x18, FPCR and DIT. -/
def modes (a64 : Bool) : List Loc := Sig.fixed { a64, params := [], mx := false }

/-- The routine at `f` is undisturbed if it satisfies a contract. -/
def FramedRoutine (p : Program) (a64 : Bool) (f : String) : Prop :=
  ∀ μ entry, μ.sig.a64 = a64 → μ.sig.wordwise = true → Acts p f μ → p.labels.lookup f = some entry →
    Framed p (μ.sig.contract p.data.length entry) (fun x => μ.pre (cut μ.sig.inSizes (μ.sig.words x))) μ.sig (modes a64)

/-- The same for entry and exit code, which changes the modes but not x18. -/
def FramedEdge (p : Program) (a64 : Bool) (f : String) : Prop :=
  let g : Sig := { a64, params := [], stack := if a64 then 0 else 8 }
  ∀ ins post P F entry, g.sp ∉ ins → Edge.Leaf p f a64 ins post P F → p.labels.lookup f = some entry →
    Framed p (Edge.contract a64 ins post p.data.length entry) P g (if a64 then [A64.xLoc 18] else [])

/-- The same for `copy`, on the calls that `Copies` allows. -/
def FramedCopy (p : Program) (a64 : Bool) (f : String) : Prop :=
  let g : Sig := { a64, params := [] }
  ∀ env (s : State) u n entry page, Edge.Copies p f a64 → p.labels.lookup f = some entry → Loaded env p → s.rip = env.sym (.code entry) →
    let (to, «from», sp) := ((s.reg (g.arg 0)).toNat, (s.reg (g.arg 1)).toNat, (s.reg g.sp).toNat)
    s.reg (g.arg 2) = .ofNat 64 n → 32 ≤ n → to + n < 2 ^ 64 → «from» + n < 2 ^ 64 → sp + 8 ≤ 2 ^ 64 →
    Spare page [(s.reg (g.arg 0), n), (s.reg (g.arg 1), n), (s.reg g.sp, 8)] → (to + 32 ≤ «from» ∨ «from» + n ≤ to) →
    (a64 = false → sp + 8 ≤ to ∨ to + n ≤ sp) → Undisturbed env g (modes a64) u s

def Edge.x86Names : List String := ["fastpq_edge_enter_x86", "fastpq_edge_leave_sse2", "fastpq_edge_leave_avx2", "fastpq_edge_leave_avx512"]
def Edge.a64Names : List String := ["fastpq_edge_enter_dit", "fastpq_edge_enter_dit_sb", "fastpq_edge_leave_dit", "fastpq_edge_leave_neon"]

/-- The labels `fastpq_…`, except for entry and exit code and for a piece of Keccak that runs in the frame of the routines that call it. -/
def routineName (f : String) : Bool :=
  f.toList.take 7 == "fastpq_".toList && !("fastpq_keccak_rounds_apple" :: Edge.x86Names ++ Edge.a64Names).contains f

/-- The functions that the C file names are its own, `memcmp` or such labels, defined in one of the assembly files. -/
def CallsRoutines (files : List Program) (P : NistP.Edge.Program) : Prop :=
  ∀ F ∈ P.funcs, ∀ f, Top.names f F.2.body →
    (P.funcs.lookup f).isSome ∨ f = "memcmp" ∨ routineName f ∧ files.any fun p => (p.labels.lookup f).isSome

end PQ
