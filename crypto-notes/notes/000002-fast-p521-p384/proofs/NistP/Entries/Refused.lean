import NistP.Entries.Premises
import NistP.Entries.Provides
import Mathlib.Tactic.Tauto
import Isa.Include
import Mathlib.Data.Nat.ModEq
import Isa.AbiSound
/-!
# Faulty functions do not meet `SysV`

The functions of `refused.S` add one to a word.  Each but the first has one fault, and the statement itself, not only
the checker, is false of it: two calls from the state of `Witness.premises`, on inputs of bytes 0 and of bytes 0xfd, break a clause.
-/
namespace NistP.Entries.Refused
open Isa Isa.Core Isa.X86 Witness
x86_program prog "refused.S"

def sig (e : Nat) : Sig := { entry := e, args := [output 8, input 8], stack := 64, «alias» := true }
def num (l : List Byte) : Nat := l.foldr (fun b a => b.toNat + 256 * a) 0
/-- out = in + 1, status 0. -/
def specB (i : List (List Byte)) (st : W) (o : List (List Byte)) : Bool := st == 0 && o.map num == i.map fun x => (num x + 1) % 2 ^ 64
def spec (i : List (List Byte)) (st : W) (o : List (List Byte)) : Prop := specB i st o = true
def memOf (b : Byte) : Mem := fun a => if 2^60 + 2^32 * 6 ≤ a.toNat ∧ a.toNat < 2^60 + 2^32 * 6 + 8 then b else 0x11
def st (e : Nat) (b : Byte) : State := ⟨reg (sig e), memOf b, BitVec.ofNat 64 e⟩
def u0 : Nat → Loc → W := fun _ _ => 0

def safeB (r : Loc → W) (e : Event) : Bool :=
  let inside (a : W) (n : Nat) : Bool := a.toNat ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ a.toNat + n
  e.size = 0 || inside (r 4 - 64) 64 || inside (r 7) 8 || (!e.isStore && (inside (r 6) 8 || inside (r 4) 8))

/-- The clauses that the two calls keep after `n` steps: return, saved registers, result, memory, trace, registers, stack. -/
def parts (e n : Nat) : List Bool :=
  let s := st e 0; let t := st e 0xfd; let g := sig e
  match run (env prog) n u0 s, run (env prog) n u0 t with
  | some (s', a), some (t', b) =>
    [s'.rip == s.mem.word (s.reg 4) 8 0 && s'.reg 4 == s.reg 4 + 8, calleeSaved.all (fun l => s'.reg l == s.reg l),
     specB (g.bufs false s.reg s.mem) (s'.reg 0) (g.bufs true s.reg s'.mem) && specB (g.bufs false t.reg t.mem) (t'.reg 0) (g.bufs true t.reg t'.mem),
     a.all (safeB s.reg), decide (a = b),
     (List.range 288).all (fun l => l == 0 || s'.reg l == t'.reg l), s'.mem.bytes (s.reg 4 - 64) 64 == t'.mem.bytes (s.reg 4 - 64) 64]
  | _, _ => [false]

theorem run_none {v : Env} : ∀ {k u s}, run v k u s = none → ∀ j, run v (k + j) u s = none
  | 0, _, _, h, _ => by simp [run] at h
  | k + 1, u, s, h, j => by
    rw [Nat.add_right_comm]
    simp only [run] at h ⊢
    cases e : step v (u 0) s with
    | none => rfl
    | some r =>
      obtain ⟨s', ev⟩ := r
      simp only [e] at h ⊢
      cases f : run v k (fun t => u (t + 1)) s' with
      | none => rw [run_none f j]
      | some q => simp [f] at h

theorem pre_mem {env p} {g : Sig} {r m m' i} (k : g.Pre env p ⟨r, m, i⟩)
    (h : ∀ j d, p.data[j]? = some d → ∀ o, o < d.size →
      m' (env.sym (.data j) + BitVec.ofNat 64 o) = m (env.sym (.data j) + BitVec.ofNat 64 o)) : g.Pre env p ⟨r, m', i⟩ :=
  ⟨k.rip, k.align, k.mxcsr, k.stackRoom, fun j d hj =>
    let ⟨a, b, c, e⟩ := k.data j d hj
    ⟨a, b, fun o ho => (h j d hj o ho).trans (c o ho), e⟩, k.args⟩

theorem pre (e b) : (sig e).Pre (env prog) prog (st e b) :=
  pre_mem (premises prog (sig e) (show moderate prog (sig 0) = true by decide +kernel)).2
    fun j d hj => by simp [show prog.data = [] from rfl] at hj

theorem needs {e} (h : SysV (env prog) prog (sig e) spec) : ∃ n, (parts e n).all id = true := by
  obtain ⟨T, R, K, h⟩ := h
  obtain ⟨n, s', h1, p1, c1, f1, l1⟩ := h _ u0 (pre e 0)
  obtain ⟨k, t', h2, p2, c2, -, l2⟩ := h _ u0 (pre e 0xfd)
  have : n = k := by rw [← Abi.run_length h1, ← Abi.run_length h2]; rfl
  subst this
  obtain ⟨l1, m1⟩ := l1 rfl
  obtain ⟨l2, m2⟩ := l2 rfl
  have hm : (st e 0).mem.bytes ((sig e).floor (st e 0).reg) ((sig e).stack + 8) =
      (st e 0xfd).mem.bytes ((sig e).floor (st e 0xfd).reg) ((sig e).stack + 8) := by
    show (memOf 0).bytes (BitVec.ofNat 64 (2^62+8) - 64) 72 = (memOf 0xfd).bytes (BitVec.ofNat 64 (2^62+8) - 64) 72
    decide +kernel
  refine ⟨n, ?_⟩
  simp only [parts, h1, h2, List.all_cons, List.all_nil, id, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, and_true]
  refine ⟨⟨p1.rip, p1.rsp⟩, fun l hl => p1.saved l (.inl (List.mem_append_left _ hl)), ⟨c1, c2⟩, fun x hx => ?_, rfl, fun l _ => ?_, ?_⟩
  · have := f1 x hx
    simp only [Sig.Safe, show prog.data = [] from rfl] at this
    simp only [safeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    rcases this with a | a | ⟨i, a, b, c, d⟩ | ⟨a, b | ⟨j, d, b, -⟩⟩
    · exact .inl (.inl (.inl a))
    · exact .inl (.inl (.inr a))
    · match i, b with
      | 0, b => cases b; exact .inl (.inr c)
      | 1, b => cases b; exact .inr ⟨by cases q : x.isStore; rfl; exact absurd (d q) (by decide), .inl c⟩
      | i + 2, b => cases b
    · exact .inr ⟨a, .inr b⟩
    · simp at b
  · by_cases z : l = 0
    · exact .inl z
    · exact .inr (by rw [l1 l z, l2 l z, hm]; rfl)
  · exact (m1.trans (by rw [hm]; rfl)).trans m2.symm

def refuted (e : Nat) : Bool := (run (env prog) 16 u0 (st e 0)).isNone && (List.range 16).all fun n => !(parts e n).all id

theorem fails {e} (h : refuted e = true) : ¬ SysV (env prog) prog (sig e) spec := fun k => by
  obtain ⟨n, hn⟩ := needs k
  simp only [refuted, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, List.mem_range] at h
  by_cases c : n < 16
  · have := h.2 n c; simp [hn] at this
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    unfold parts at hn; simp only [run_none h.1 j] at hn; simp at hn

/-- The clauses that fail at the step at which the first call returns. -/
def broken (name : String) : List (List Nat) :=
  (prog.labels.lookup name).toList.flatMap fun e => (((List.range 16).map (parts e)).filter (·.head!)).map fun l =>
    (l.zipIdx.filter (!·.1)).map (·.2)

/-- The faults, each with the clauses that it breaks. -/
def faults : List (String × List (List Nat)) := [
  ("no_result", [[2]]),
  ("wrong_result", [[2]]),
  ("secret_branch", [[4, 5]]),
  ("secret_index", [[4]]),
  ("plain_load", [[4]]),
  ("secret_pdep_mask", [[4]]),
  ("secret_prefetch", [[4]]),
  ("secret_load_mask", [[3, 4]]),
  ("product_without_mxcsr", [[4]]),
  ("left_in_register", [[5]]),
  ("left_in_flags", [[5]]),
  ("left_in_mask", [[5]]),
  ("left_in_zmm31", [[5]]),
  ("left_in_upper_half", [[5]]),
  ("left_on_stack", [[6]]),
  ("left_in_status", [[2]]),
  ("rbx_changed", [[1]]),
  ("mxcsr_changed", [[1]]),
  ("read_past_input", [[3]]),
  ("store_to_input", [[3]]),
  ("store_below_stack", [[3]]),
  ("store_to_return_address", [[3]]),
  ("no_return", [])]

theorem clauses : broken "all_right" = [[]] ∧ ∀ f ∈ faults, broken f.1 = f.2 := by decide +kernel

/-- STATUS: none of 23 functions with one fault (result, status, branch, address, plain load, mask, product without MXCSR,
a secret left in registers, flags or stack, saved registers, memory, return) meets `SysV`. -/
theorem refused_all : ∀ f ∈ faults, ∃ e, prog.labels.lookup f.1 = some e ∧ ¬ SysV (env prog) prog (sig e) spec := by
  have : faults.all (fun f => (prog.labels.lookup f.1).any refuted) = true := by decide +kernel
  intro f m
  obtain ⟨e, a, b⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 this f m)
  exact ⟨e, a, fails b⟩

end NistP.Entries.Refused
