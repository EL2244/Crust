import NistP.Small.A64.Whole
import NistP.Small.A64.Machine
/-! # The entry: what is read before the barrier, and which of DIT and sb it uses -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.Sym Isa.A64
set_option Elab.async false
set_option maxRecDepth 100000

def touchesDit (i : Instr) : Bool := i.mn matches .a (.mrs _ .dit) | .a (.msr .dit _) | .a (.msrImm .dit _)
/-- Early, and no access to DIT. -/
def earlyOld (i : Instr) : Bool := early i && !touchesDit i
written compiled beforeOld : Program := only earlyOld machine
theorem beforeOld_eq : only earlyOld machine = beforeOld := by kernel_decide
program_tables beforeOld

/-- The entry of a call that knows the frame (base n) and, of the memory (base n + 1), the word MODE alone. -/
def entryJob (e mode : ℕ) (dit : W) (steps : ℕ) : Job :=
  let n := machine.data.length
  { entry := e, regions := [⟨n, 0, 640, true⟩, ⟨n + 1, 1032, 1040, false⟩], aligns := [(n, 16, 0), (n + 1, 64, 0)]
    pre := [(.reg spLoc, .ptr n 640), (.reg (xLoc 1), .ptr (n + 1) 0), (.reg ditLoc, .c dit), (.cell (n + 1) 129, .c (.ofNat 64 mode))] ++
      (([0, 2, 3, 4, 5, 30].map xLoc ++ (aapcs 0).saved).zipIdx.map fun x => (.reg x.1, .inp x.2))
    nArg := 0, pub := [], outs := [], steps, uses := [] }

/-- From e, instructions with q lead to a barrier of the kind that MODE names.  They touch the frame and the word MODE alone; DIT is 1 if MODE has its bit. -/
def Enters (env : Env) (q : Instr → Bool) (e : ℕ) (m : Mode) : Prop :=
  ∃ c f j, Isa.Valid (onlyEnv q env) (only q machine) c f (fun _ => True) ∧
    c = { c with entry := e, regions := (entryJob e m.1 m.2 0).regions, aligns := (entryJob e m.1 m.2 0).aligns, pre := (entryJob e m.1 m.2 0).pre, pub := [] } ∧
    c.exit = .code j ∧ barrier machine j ∧ machine.code[j]?.map (·.mn) = some (.a (.barrier (if m.1.testBit 4 then .sb else .dsb))) ∧ (m.1.testBit 3 → (Place.reg ditLoc, Val.c 1) ∈ c.post)

def entersOk (pe : Program) (e : ℕ) (m : Mode) : Bool :=
  foundOk (fun _ => machine.code.findIdx (·.mn == .a (.barrier (if m.1.testBit 4 then .sb else .dsb)))) fun j =>
    (barrier machine j && machine.code[j]?.map (·.mn) == some (.a (.barrier (if m.1.testBit 4 then .sb else .dsb)))) &&
    reaches pe (entryJob e m.1 m.2 0) j fun r => r.2.body.all (fun | .assert _ => false | .app .. => false | _ => true) && (!m.1.testBit 3 || r.1.post.lookup (.reg ditLoc) == some (.c 1))

theorem entersOk_sound {env : Env} (hl : Loaded env machine) {q e m} (h : entersOk (only q machine) e m) : Enters env q e m := by
  unfold entersOk at h
  obtain ⟨j, h⟩ := foundOk_elim h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨b, k⟩, h⟩ := h
  unfold reaches at h
  obtain ⟨n, h⟩ := foundOk_elim h
  obtain ⟨⟨c, f⟩, x, h⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  let F : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  refine ⟨c, f.eval F, j, (check_sound (F := F) (only_loaded hl) x nofun).mono (fun y _ s hs => ?_) fun _ _ => rfl, check_shape x, h.1, b, k, fun t => lookup_mem (h.2.2.resolve_left (by simp [t]))⟩
  have := List.all_eq_true.1 h.2.1 s hs
  cases s <;> trivial

def entries : List ℕ := ["neon384", "words384", "sve384", "sve521", "neon521"].filterMap fun n => machine.labels.lookup ("Lm_run_" ++ n)

/-- STATUS: at each of the five entries, in each mode: up to the barrier the call reads the word MODE alone; the barrier is sb only if MODE has SB, and DIT is accessed only if MODE has DIT. -/
theorem enters {env : Env} (hl : Loaded env machine) : entries.length = 5 ∧ ∀ e ∈ entries, ∀ m ∈ modes, Enters env (if m.1.testBit 3 then early else earlyOld) e m := by
  have a : entries.all (fun e => (modes.filter (·.1.testBit 3)).all (entersOk before e)) = true := by kernel_decide
  have b : entries.all (fun e => (modes.filter (!·.1.testBit 3)).all (entersOk beforeOld e)) = true := by kernel_decide
  refine ⟨by kernel_decide, fun e he m hm => entersOk_sound hl ?_⟩
  split <;> rename_i t
  · exact before_eq ▸ List.all_eq_true.1 (List.all_eq_true.1 a e he) m (List.mem_filter.2 ⟨hm, t⟩)
  · exact beforeOld_eq ▸ List.all_eq_true.1 (List.all_eq_true.1 b e he) m (List.mem_filter.2 ⟨hm, by simpa using t⟩)

/-- STATUS: the text has three accesses to DIT, two of them in the entry and one at the return, one sb, and 3,241 instructions of SVE. -/
theorem counted : (machine.code.filter touchesDit).map (·.mn) = [.a (.mrs 11 .dit), .a (.msrImm .dit 1), .a (.msr .dit 30)] ∧
    (machine.code.filter (·.mn == .a (.barrier .sb))).length = 1 ∧ (machine.code.filter (!plain ·)).length = 3241 := by kernel_decide

end NistP.Small.A64
