import Small.Walk
import Processor.TrFacts
/-! The interface of part W. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- A relation N s n l s': a step of weight n with the events l. -/
abbrev Next := State → Nat → Events → State → Prop
inductive Steps (N : Next) : Nat → State → Events → State → Prop
  | refl (s) : Steps N 0 s [] s
  | step {k n s l s' u s''} : N s k l s' → Steps N n s' u s'' → Steps N (k + n) s (l ++ u) s''
/-- Steps of N; with b, the last step may be one of F. -/
def Ends (N F : Next) (b : Bool) (n : Nat) (m : State) (u : Events) (m' : State) : Prop :=
  Steps N n m u m' ∨ b = true ∧ ∃ n0 n1 u0 u1 m1, Steps N n0 m u0 m1 ∧ F m1 n1 u1 m' ∧ n = n0 + n1 ∧ u = u0 ++ u1

variable (c : Call)
/-- N has the instructions of the binary, but for those at hooks in an ideal run. -/
def Covers (N : Next) : Prop := ∀ s pc l s', s.ip = c.P.code + pc → pc < c.I.bytes.length →
  (c.ideal = true → c.I.hooks.lookup pc = none) → c.step s = some (l, s') → N s 1 l s'
/-- The memory of the machine agrees with that of the intermediate code where this may read. -/
def Agree (s : Ir.St) (m : State) : Prop :=
  s.mem.size = m.mem.size ∧ s.done = m.done ∧ ∀ a, inside (s.read ++ s.write) a 1 = true → rd s.mem a % 256 = rd m.mem a % 256
/-- Registers have their widths. -/
def Sized (m : State) : Prop := m.r.size = 64 ∧ ∀ r, m.reg r < 2 ^ (if r < 32 then 64 else 128)
/-- The machine is at the first instruction of the function i with the frame at fp, sp, return address ra and arguments vs. The
ranges of s are those of the call, and parts of the workspace below fp. m0: the memory at the start of the call. -/
structure Enters (m0 : Array Nat) (i : Info) (fp sp ra : Nat) (vs : List Nat) (s : Ir.St) (m : State) : Prop where
  ip : m.ip = c.P.code + i.at_
  regs : Sized m ∧ m.reg c.T.fp = fp ∧ m.reg c.T.sp = sp
  others : ∀ r, r ∉ c.T.free ++ c.T.own → r ≠ c.T.sp → r ≠ c.T.fp → m.reg r = rd c.P.regs r
  back : (if c.T.pushes then load m.mem sp 8 else m.reg 30) = ra ∧ ra < 2 ^ 64
  args : vs = (List.range vs.length).map fun j => load m.mem (fp + 8 * j) 8
  room : c.P.work ≤ fp ∧ fp + i.room ≤ c.P.work + c.work
  deep : c.rights.stack.1 + i.deep ≤ sp ∧ sp ≤ c.top ∧ sp % 8 = 0 ∧ (c.T.pushes = false → sp % 16 = 0)
  read : s.read = c.rights.read
  write : ∀ r ∈ s.write, r ∈ c.rights.write.drop 1 ∨ (c.P.work ≤ r.1 ∧ r.1 + r.2 ≤ fp)
  agree : Agree s m
  size : m.mem.size = m0.size
  fixed : ∀ a, inside c.rights.read a 1 = true → rd m.mem a % 256 = rd m0 a % 256
/-- It has come back to ra, and has changed the memory of the call only where s may write, in the workspace from fp on, and on the stack below sp. -/
structure Leaves (fp sp ra : Nat) (s s' : Ir.St) (m m' : State) : Prop where
  ip : m'.ip = ra
  regs : Sized m' ∧ m'.reg c.T.sp = sp + c.over ∧ ∀ r, r ∉ c.T.free ++ c.T.own → r ≠ c.T.sp → r ≠ c.T.fp → m'.reg r = m.reg r
  agree : Agree { s' with read := s.read, write := s.write } m'
  size : m'.mem.size = m.mem.size
  frame : ∀ a, inside s.write a 1 = false → ¬(fp ≤ a ∧ a < c.P.work + c.work) → ¬(c.rights.stack.1 ≤ a ∧ a < sp) →
    c.foreign a = false → rd m'.mem a = rd m.mem a
/-- A callee with the events t, exit flag b, result v and final state s' in the intermediate form runs on the machine, with the
leakage g. far: on exit it returns for its caller, to the address up. -/
def Runs (N F : Next) (m0 : Array Nat) (i : Info) (g : Tr → Nat → Nat → Nat → K Unit) (far : Bool) (vs : List Nat) (fp : Nat) (s : Ir.St)
    (t : Events) (b : Bool) (v : Option Nat) (s' : Ir.St) : Prop :=
  ∀ sp ra up m, Enters c m0 i fp sp ra vs s m → (far = true → load m.mem (sp + c.over) 8 = up ∧ sp + 16 ≤ c.top + c.over) →
    ∃ n u m', n ≤ i.cost ∧ Ends N F b n m u m' ∧
      if b && far then Leaves c fp (sp + 16 - c.over) up s s' m m' ∧ ∀ ex k, Turns (g ex fp sp ra k) t u ex
      else Leaves c fp sp ra s s' m m' ∧ (b = false → m'.reg c.T.fp = fp ∧ ∀ x ∈ v, i.res = true → m'.reg 0 = x) ∧
        ∀ ex k, Turns (g ex fp sp ra k) t u (k ())

/-- The bytes of the binary from off on, as a number. -/
def window (I : Image) (off len : Nat) : Nat := ((I.bytes.drop off).take len).foldr (fun b a => b + 256 * a) 0
/-- The check of q passed, with this leakage. -/
def Checked (T : Target) (I : Image) (tbl : Nat → Option Info) (i : Info) (q : Fn) (f : Frag) : Prop :=
  ∃ count len H, walkFn tbl i T q count len (window I i.at_ len) H = some f ∧
    i.at_ + len ≤ I.bytes.length ∧ ∀ h ∈ I.hooks, h.1 ≤ i.at_ ∨ i.at_ + len ≤ h.1 + T.span
/-- What the proofs need of a target. -/
structure Target.Ok (T : Target) : Prop where
  regs : T.sp ≠ T.fp ∧ T.sp < 32 ∧ T.sp ≠ 0 ∧ T.sp ≠ 30 ∧ T.fp < 30 ∧ T.fp ≠ 0 ∧ (T.pushes = false → 30 ∈ T.free)
  len : ∀ w m n, T.decode w = some (m, n) → 0 < n ∧ n ≤ T.span ∧ (T.pushes = true ∨ n = 4)
/-- The leakage of callees, down to depth d: G for procedures, S for the calling program and the oracles. -/
def leaks (T : Target) (base : Nat) (G : Nat → Option Frag) (S : Nat → Tr → Nat → Nat → Nat → K Unit) :
    Nat → Nat → Tr → Nat → Nat → Nat → K Unit
  | 0, f, ex, fp, sp, ra => S f ex fp sp ra
  | d + 1, f, ex, fp, sp, ra => match G f with
    | some g => fun k => g ⟨base, fp, sp - (16 - 2 * over T), ra, k (), leaks T base G S d⟩ k
    | none => S f ex fp sp ra

/-- Part W. Functions that passed the check run on the machine, if calls of the calling program and of the oracles do. -/
def Walks : Prop :=
  ∀ (c : Call) (N F : Next) (O : Oracle) (P tbl G S) (s0 ins), c.Ready s0 ins → (∀ b ∈ c.I.bytes, b < 256) → c.T.Ok → Covers c N →
    (∀ f q, P f = some (.proc q) → ∃ i g, tbl f = some i ∧ G f = some g ∧ Checked c.T c.I tbl i q g ∧
      (c.ideal = true → c.I.hooks.lookup i.at_ = none)) →
    (∀ f k, P f = some (.out k) → G f = none ∧ ∀ i ∈ tbl f, ∀ vs fp s r, out (c.env O P) k vs s = some r →
      Runs c N F s0.mem i (S f) true vs fp s r.1 r.2.1 none r.2.2) →
    (∀ f d k, P f = some (.hook d k) → G f = none ∧ ∀ i ∈ tbl f, ∀ vs fp s r, hook (c.env O P) d k vs s = some r →
      Runs c N F s0.mem i (S f) true vs fp s r.1 r.2.1 none r.2.2) →
    ∀ d f q i vs fp s t b s', P f = some (.proc q) → tbl f = some i → vs.length = q.ps.length → s.var = Ir.bind q.ps vs →
      run (c.env O P) d q fp s = some (t, b, s') →
      Runs c N F s0.mem i (leaks c.T c.P.code G S d f) false vs fp s t b (some (q.res.val s')) s'

end Small
