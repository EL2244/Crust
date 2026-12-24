import Proof.Stack.Contract
import Mathlib.Order.Interval.Finset.Nat
/-! # Programs that are disturbed, and that the check refuses -/
namespace PQ.Stack
open Isa Isa.Core Isa.X86 Isa.Sym

def trial (env : Env) (g : Sig) (fixed : List Loc) (top : W) : Nat → (Nat → Loc → W) → (Nat → Mem) → State → Option State
  | 0, _, _, s => some s
  | n + 1, u, h, s => (step env (u 0) { s with mem := fun a => if g.exposed top s a then h 0 a else s.mem a }).bind fun x =>
    if (top - s.reg g.sp).toNat ≤ 512 ∧ (∀ k < x.2.size, g.exposed top s (x.2.addr + .ofNat 64 k) = false) ∧ ∀ l ∈ fixed, x.1.reg l = s.reg l
    then trial env g fixed top n (fun t => u (t + 1)) (fun t => h (t + 1)) x.1 else none

theorem trial_of {env g fixed top u h s t tr} (I : Interrupted env g fixed top u h s t tr) : trial env g fixed top tr.length u h s = some t := by
  induction I with
  | done => rfl
  | step a b c d _ ih => rw [List.length_cons, trial, a, Option.bind_some, if_pos ⟨b, c, d⟩, ih]

def load (l : List Instr) : Env where
  code a := l[a.toNat]?.map (·, a + 1)
  sym | .code i => .ofNat 64 i | .data _ => 0

def sig (a64 : Bool) : Sig := { a64, params := [], stack := 512 }

/-- The stack pointer is 4096, DIT is set, the return address is 100, and the other registers hold 7. -/
def first (a64 : Bool) : State :=
  ⟨fun l => if l = (sig a64).sp then 4096 else if l = A64.ditLoc then 1 else if l = A64.link then 100 else 7, fun a => if a = 4096 then 100 else 0, 0⟩

/-- Under a handler that writes ones, the run of the whole list breaks a rule or ends with another value in x2 or rdx. -/
def upset (a64 : Bool) (l : List Instr) : Bool :=
  let r := if a64 then A64.xLoc 2 else 2
  (run (load l) l.length (fun _ _ => 0) (first a64)).any fun x => x.2.all (·.rip != 100) &&
    (trial (load l) (sig a64) (modes a64) 4096 x.2.length (fun _ _ => 0) (fun _ _ => 1) (first a64)).all (·.reg r != x.1.reg r)

theorem disturbed {a64 l} (h : upset a64 l = true) : ¬Undisturbed (load l) (sig a64) (modes a64) (fun _ _ => 0) (first a64) := fun c => by
  obtain ⟨x, e, h⟩ := (Option.any_eq_true ..).1 h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨t, I, r, -⟩ := c x.1 x.2 (fun _ _ => 1) (steps_iff.2 ⟨_, e⟩) fun e m => by
    have := h.1 e m
    cases a64 <;> exact this
  have k := h.2
  rw [show (4096 : W) = (first a64).reg (sig a64).sp from (if_pos rfl).symm, trial_of I, Option.all_some, r] at k
  simp at k

def passes (G : Arch) (K : Trie Kind) : Nat → Nat → St → Bool
  | 0, _, _ => true
  | n + 1, pc, A => A.inside && ((K.get pc).bind (·.step G pc A)).any fun x => x.2.all (·.elim true (passes G K n · x.1))

theorem passes_of {G K} : ∀ {n pc A}, Ok G K n pc A → passes G K n pc A = true
  | 0, _, _, _ => rfl
  | n + 1, _, _, ⟨i, _, _, _, a, b, c⟩ => by
    simp only [passes, i, a, Option.bind_some, b, Option.any_some, Bool.true_and, List.all_eq_true]
    intro r m
    cases r with
    | none => rfl
    | some j => exact passes_of (c j m)

def refused (a64 : Bool) (l : List Instr) : Bool :=
  !passes (arch a64 (modes a64)) (kinds (arch a64 (modes a64)) (Trie.ofList l).meanings) l.length 0 (start a64)

theorem not_accepted {a64 l} (h : refused a64 l = true) : ¬Accepted ⟨l, [], []⟩ a64 (modes a64) 0 := fun c => by
  simp [refused, passes_of (c _)] at h

def arm (i : A64.Ins) : Instr := { mn := .a i }
def lower (n : W) := arm (.addsub true false true 32 32 (.imm n))
def raise (n : W) := arm (.addsub false false true 32 32 (.imm n))
def stack (d : W) : Operand := .mem { base := some 4, disp := d, size := 8 }
def intel (m : SMn) (ops : List Operand) : Instr := { mn := .s m, ops }

def armFaults : List (List Instr) := [
  [arm (.st 8 1 (.off 32 (-16)))],                                                                  -- a store below sp
  [arm (.addsub false false true 3 32 (.imm 0)), arm (.st 8 1 (.off 3 (-8)))],                      -- the same through a copy of sp
  [raise 16, arm .nop], [lower 528, arm .nop],                                                      -- sp leaves the stack
  [lower 16, arm (.st 8 1 (.off 32 0)), raise 16, lower 16, arm (.ld 8 false true 2 (.off 32 0))],  -- a value waits below sp
  [arm (.msrImm .dit 0), arm (.msrImm .dit 1)],
  [arm (.msr .fpcr 31)], [arm (.movw .movz true 18 0 0)]]

def intelFaults : List (List Instr) := [
  [intel .mov [stack (-136), .r 1 64]],                                                             -- a store below the red zone
  [intel .mov [.r 0 64, .r 4 64], intel .mov [.mem { base := some 0, disp := -136, size := 8 }, .r 1 64]],
  [intel .add [.r 4 64, .imm 8], intel .nop []], [intel .mov [.r 4 64, .r 1 64], intel .nop []],
  [intel .sub [.r 4 64, .imm 8], intel .mov [stack (-128), .r 1 64], intel .add [.r 4 64, .imm 8], intel .sub [.r 4 64, .imm 8],
    intel .mov [.r 2 64, stack (-128)]],
  [intel .mov [stack (-8), .imm 0], { mn := .v .ldmxcsr, ops := [.mem { base := some 4, disp := -8 }] }]]

theorem arm_faults : armFaults.all (fun l => upset true l && refused true l) = true := by decide +kernel
theorem intel_faults : intelFaults.all (fun l => upset false l && refused false l) = true := by decide +kernel

/-- A frame, and a value in the red zone, pass. -/
theorem sound : (upset true [lower 16, arm (.st 8 1 (.off 32 0)), arm (.ld 8 false true 2 (.off 32 0)), raise 16, arm .ret] ||
    refused true [lower 16, arm (.st 8 1 (.off 32 0)), arm (.ld 8 false true 2 (.off 32 0)), raise 16, arm .ret] ||
    upset false [intel .mov [stack (-128), .r 1 64], intel .mov [.r 2 64, stack (-128)], intel .ret []] ||
    refused false [intel .mov [stack (-128), .r 1 64], intel .mov [.r 2 64, stack (-128)], intel .ret []]) = false := by decide +kernel

/-- The premises of `Framed` can hold, with a return address outside the code. -/
theorem premises (l : List Instr) : let c := (sig true).contract 0 0
    ∃ β x, Layout (load l) ⟨l, [], []⟩ c β ∧ (∀ b, (β b).toNat < 2 ^ 64 - 2 ^ 32) ∧ Spare 1 ((c.all ⟨l, [], []⟩).map fun r => (β r.base, r.hi)) ∧
      c.Pre (load l) ⟨l, [], []⟩ β x (first true) := by
  have one : ((sig true).contract 0 0).all ⟨l, [], []⟩ = [⟨0, 0, 512, true⟩] := rfl
  refine ⟨fun _ => 3584, List.replicate 19 7 ++ [100], ⟨nofun, ?_, by decide +kernel, ?_⟩, fun _ => (by decide : (3584 : W).toNat < _),
    by rw [one]; decide, rfl, nofun, fun e m => ?_⟩
  iterate 2 simp [one]
  have : (((sig true).contract 0 0).pre.all fun
      | (.reg l, .inp i) => (first true).reg l == (List.replicate 19 (7 : W) ++ [100]).getD i 0
      | (.reg l, .ptr _ o) => (first true).reg l == 3584 + o
      | _ => false) = true := by decide +kernel
  have := List.all_eq_true.1 this e m
  split at this
  · exact eq_of_beq this
  · exact eq_of_beq this
  · cases this

theorem spare_among : ∀ (areas : List (W × Nat)) (S : Finset Nat), (areas.map (·.2 / 4096 + 2)).sum < S.card →
    ∃ k ∈ S, ∀ a ∈ areas, a.1.toNat + a.2 ≤ 4096 * k ∨ 4096 * k + 4096 ≤ a.1.toNat
  | [], S, h => let ⟨k, m⟩ := Finset.card_pos.1 h; ⟨k, m, nofun⟩
  | a :: areas, S, h => by
    have := Finset.le_card_sdiff (Finset.Ico (a.1.toNat / 4096) (a.1.toNat / 4096 + (a.2 / 4096 + 2))) S
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    rw [List.map_cons, List.sum_cons] at h
    obtain ⟨k, m, free⟩ := spare_among areas _ (Nat.lt_of_lt_of_le (by omega) this)
    rw [Finset.mem_sdiff, Finset.mem_Ico] at m
    exact ⟨k, m.1, List.forall_mem_cons.2 ⟨by omega, free⟩⟩

/-- Wherever they lie, up to 2³² areas of up to 2⁶³ bytes in all leave a page spare. -/
theorem spare (areas : List (W × Nat)) (few : areas.length ≤ 2 ^ 32) (small : (areas.map (·.2)).sum ≤ 2 ^ 63) : ∃ page, Spare page areas := by
  have sum : ∀ l : List (W × Nat), 4096 * (l.map (·.2 / 4096 + 2)).sum ≤ (l.map (·.2)).sum + 8192 * l.length := fun l => by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  generalize e : 2 ^ 52 - 2 ^ 20 = n
  obtain ⟨k, m, free⟩ := spare_among areas (.range n) (by have := sum areas; rw [Finset.card_range]; omega)
  exact ⟨k, by have := Finset.mem_range.1 m; omega, free⟩

/-- The page at 2⁶³ is spare if the areas lie below it. -/
theorem Spare.above {α} {l : List α} {f : α → W} {n : α → Nat} (h : ∀ r ∈ l, (f r).toNat + n r ≤ 2 ^ 63) :
    Spare (2 ^ 51) (l.map fun r => (f r, n r)) :=
  ⟨by decide, List.forall_mem_map.2 fun r m => .inl (h r m)⟩

end PQ.Stack
