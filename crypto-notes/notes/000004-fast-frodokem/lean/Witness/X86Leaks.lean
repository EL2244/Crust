import Spec.Contracts
import Spec.X86Statements
import Witness.Faulty

/-!
# Routines that the x86-64 statements refuse

Each routine is put in the statements of the sampler. The first three return, and leak the word at
`rdi` through a jump or an address: no list of events and no regions make their calls safe. The
next loads the word after the table. These four meet no contract on the regions of the sampler. The
next two do not return to the caller, and are neither correct nor safe. The last does nothing, and
is not correct. The calls are those of `Witness/Faulty.lean`, with the buffer at 512 and the table
at 768.
-/

namespace FrodoAsm.Witness.X86Leaks

open FrodoAsm.X86 Spec.X86 Isa.Core Caller Faulty

variable {code : List Byte}

abbrev args : List (BitVec 64) := [512, 768, 128]

private theorem regions (h : code.length ≤ 64) :
    separate convention code 0 64 [(768, 24)] [(512, 128)] := by
  refine separate_of (List.pairwise_singleton ..) ?_ ?_ ?_ <;>
    simp only [List.forall_mem_singleton, convention] <;> apply Start.outside <;> simp <;> omega

theorem not_sample_safe {k v w} (hl : code.length ≤ 64) (h : leaks x86 code args k v w) :
    ¬sample_safe code := fun ⟨_, hs⟩ =>
  not_call_safe x86_served h _ (hs 512 768 128 0 64 256 _ (by decide) (regions hl) rfl)

/-- The code meets a contract on the regions of the sampler, whose `requires` can hold. -/
def contracted (code : List Byte) : Prop :=
  ∃ (c : Verus.Contract) (m : Memory), c.reads = [(768, 24)] ∧ c.writes = [(512, 128)] ∧
    c.requires m ∧ X86.meets code 0 [] c args

theorem contracted.safe (h : contracted code) (hl : code.length ≤ 64) :
    ∃ evs, call_safe convention code 0 64 256 args [(512, 128), (64, 0), (768, 24)]
      [(512, 128), (64, 0)] evs := by
  obtain ⟨⟨_, _, _, _⟩, m, rfl, rfl, hm, h⟩ := h
  refine (h 0 64 256 m ⟨hm, nofun, ?_⟩).2
  simp only [List.cons_append, List.nil_append, List.map_nil, List.append_nil, List.pairwise_cons,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, List.Pairwise.nil, and_true,
    convention]
  repeat' apply And.intro
  all_goals apply Start.outside; simp; try omega

/-- A call from which the return address is not reached is neither correct nor safe. -/
theorem refused_of (v : Byte) (hl : code.length ≤ 64)
    (hc : Call x86 code args 0 64 256 (tiny x86 code args v))
    (hT : ∀ i, i < 12 → Frodo.word (load_list 768 24 (image code v)) i ≤ 32767)
    (h : ∀ {Q}, ¬Returns x86 [(512, 128)] 64 256 Q (tiny x86 code args v)) :
    ¬sample_correct code ∧ ¬sample_safe code :=
  ⟨fun hs => h (returns_of_correct x86_served
      (hs 512 768 128 _ _ 0 64 256 (by decide) (regions hl)) hc ⟨rfl, rfl, hT⟩),
    fun ⟨_, hs⟩ => h (returns_of_safe x86_served
      (hs 512 768 128 0 64 256 _ (by decide) (regions hl) rfl) hc)⟩

/-- `cmp qword [rdi], 0; je 9; mov rcx, rax; ret`. -/
def branch : List Byte := [0x48, 0x83, 0x3f, 0x00, 0x74, 0x03, 0x48, 0x89, 0xc1, 0xc3]

/-- `mov rax, [rdi]; mov rax, [rsi + rax]; ret`. -/
def lookup : List Byte := [0x48, 0x8b, 0x07, 0x48, 0x8b, 0x04, 0x06, 0xc3]

/-- `mov rax, [rdi]; mov [rsi + rax], rdx; ret`. -/
def scatter : List Byte := [0x48, 0x8b, 0x07, 0x48, 0x89, 0x14, 0x06, 0xc3]

theorem branch_leaks : leaks x86 branch args 5 0 1 := by decide +kernel
theorem lookup_leaks : leaks x86 lookup args 4 0 8 := by decide +kernel
theorem scatter_leaks : leaks x86 scatter args 4 0 8 := by decide +kernel

theorem leaks_refused : ¬sample_safe branch ∧ ¬sample_safe lookup ∧ ¬sample_safe scatter :=
  ⟨not_sample_safe (by decide) branch_leaks, not_sample_safe (by decide) lookup_leaks,
    not_sample_safe (by decide) scatter_leaks⟩

/-- `mov rax, [rsi + 24]; ret`. -/
def overread : List Byte := [0x48, 0x8b, 0x46, 0x18, 0xc3]

theorem contracts_refused :
    ¬contracted branch ∧ ¬contracted lookup ∧ ¬contracted scatter ∧ ¬contracted overread := by
  have leak {code k v w} (h : leaks x86 code args k v w) (hl : code.length ≤ 64)
      (c : contracted code) : False :=
    (c.safe hl).elim (not_call_safe x86_served h)
  refine ⟨leak branch_leaks (by decide), leak lookup_leaks (by decide),
    leak scatter_leaks (by decide), fun c => ?_⟩
  obtain ⟨evs, h⟩ := c.safe (by decide)
  refine not_returns 3 (fun _ es => es.contains ⟨0, 792, 8, false, []⟩) (by decide +kernel)
    (fun _ _ he _ _ _ q => ?_)
    (returns_of_safe (s := tiny x86 overread args 0) x86_served h (by decide +kernel))
  exact not_inbounds _ (List.contains_iff_mem.1 he) 0 (by decide) (by decide +kernel) q.2

/-- `jmp 0`. -/
def spin : List Byte := [0xeb, 0xfe]

theorem spin_refused : ¬sample_correct spin ∧ ¬sample_safe spin :=
  refused_of 0 (by decide) (by decide +kernel) (by decide +kernel) <|
    spins (i := { mn := .s .jmp, ops := [.rel (-2)], sees := watched }) (nx := 2)
      (t := .add .next (.c (-2))) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `mov [rsp], rdi; ret`. -/
def divert : List Byte := [0x48, 0x89, 0x3c, 0x24, 0xc3]

theorem divert_refused : ¬sample_correct divert ∧ ¬sample_safe divert :=
  refused_of 6 (by decide) (by decide +kernel) (by decide +kernel) (lost 3 (by decide +kernel))

/-- `ret`: the word 2 stays, and its sample under a table of zeros is 12. -/
theorem idle_refused : ¬sample_correct [0xc3] := fun hs =>
  not_returns 2 (fun t _ => Frodo.word (load_list 512 128 t.mem) 0 == 2) (by decide +kernel)
    (fun _ _ e _ _ _ q => absurd ((beq_iff_eq.1 e).symm.trans (q.2 0 (by decide +kernel)))
      (by decide +kernel))
    (returns_of_correct (s := tiny x86 [0xc3] args 2) x86_served
      (hs 512 768 128 _ _ 0 64 256 (by decide) (regions (by decide))) (by decide +kernel)
      ⟨rfl, rfl, by decide +kernel⟩)

end FrodoAsm.Witness.X86Leaks
