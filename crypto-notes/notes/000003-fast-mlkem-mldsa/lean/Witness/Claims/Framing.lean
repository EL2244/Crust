import TCB.Observer
import Witness.Claims.X86
import Witness.Claims.Run
import Witness.Stack.Faults
import Witness.Top.Frames
import Proof.Stack.Command
import Proof.Edge.Steps
import Proof.Sample.Bytes
import TCB.Public
/-! # The claims on the stack: routines that satisfy their contract but are disturbed -/
namespace PQ.Claims
open Isa Isa.Core Isa.X86 Isa.Sym Real Stack
open Isa.Witness (wordOf_is residue_lt)

theorem upTo_steps {env} : ∀ {n s s' t}, upTo env n s = some (s', t) → Steps env (fun _ _ => 0) s s' t
  | n + 1, s, s', t, h => by
    rw [upTo] at h
    split at h
    · cases h; exact .done
    · split at h
      · cases h; exact .done
      · obtain ⟨r, k, e⟩ := Option.map_eq_some_iff.1 h
        cases e; exact .step ‹_› (upTo_steps k)

/-- The run of a valid call breaks a rule of `Interrupted`. -/
def broken (p : Program) (f : String) (g : Sig) (ins : List W) : Bool :=
  let s := start p f g (call g ins)
  (p.labels.lookup f).isSome && decide (∀ r ∈ (contract p f g).all p, (β p f g r.base).toNat + r.hi ≤ 2 ^ 63) &&
  finds p f g ins fun _ _ t => t.all (·.rip != if g.a64 then s.reg A64.link else s.mem.word (s.reg g.sp) 8 0) &&
    (trial (env p f g) g (modes g.a64) (s.reg g.sp) t.length (fun _ _ => 0) (fun _ _ => 1) s).isNone

theorem not_framed {p f} {μ : Meaning} (acts : Acts p f μ) (ins : List W) (h : (μ.sig.wordwise && broken p f μ.sig ins) = true)
    (pre : μ.pre (strings μ.sig ins) := by trivial) : ¬FramedRoutine p μ.sig.a64 f := fun k => by
  simp only [broken, finds, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, List.all_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at h
  obtain ⟨w, ⟨l, low⟩, r, e, away, no⟩ := h
  rw [ending] at e
  split at e <;> rename_i v
  · simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff] at v
    obtain ⟨⟨⟨⟨⟨⟨d, hc⟩, -⟩, a⟩, b⟩, c⟩, P⟩ := v
    obtain ⟨t, I, -⟩ := k μ ((p.labels.lookup f).getD 0) rfl w acts (by cases e : p.labels.lookup f <;> simp_all)
      (env p f μ.sig) (β p f μ.sig) (call μ.sig ins) (start p f μ.sig (call μ.sig ins)) (fun _ _ => 0) _
      (fun i ins hi => by
        have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
        simp [envOf, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add])
      ⟨by simp [d], a, b, c⟩
      (fun b => by have := residue_lt p.data.length (contract p f μ.sig).aligns b; rw [β, bases, BitVec.toNat_ofNat]; split <;> omega) (Spare.above low)
      ⟨rfl, fun j _ k => by simp [d] at k, fun q m => by
        have := P q m
        obtain ⟨_ | _, v⟩ := q
        · rw [Place.Is, eq_of_beq this]; exact wordOf_is ..
        · exact ⟨_, wordOf_is .., of_decide_eq_true this⟩⟩ pre r.1 r.2 (fun _ _ => 1) (upTo_steps e) away
    cases no.symm.trans (trial_of I)
  · cases e

x86_program intel "x86_64/frames.S" seen_by observer
a64_program arm "aarch64/frames.S" seen_by observer
ready intel
ready arm

routine near intel "pick_near" (pick false 128).sig
routine far intel "pick_far" (pick false).sig
routine above arm "pick_above" (pick true 16).sig
routine below arm "pick_below" (pick true 16).sig

theorem near.acts : Acts intel "pick_near" (pick false 128) := picks near by fun x => (picked_eq x).1
theorem far.acts : Acts intel "pick_far" (pick false) := picks far by fun x => (picked_eq x).1
theorem above.acts : Acts arm "pick_above" (pick true 16) := picks above by fun x => (picked_eq x).2
theorem below.acts : Acts arm "pick_below" (pick true 16) := picks below by fun x => (picked_eq x).2

/-- No arguments, no results, and 136 bytes of stack. -/
def roomy : Meaning := { sig := { a64 := false, params := [], stack := 136 }, pre := fun _ => True, post := fun _ _ => True }

steps deep intel "store_deep" 3

theorem deep.acts : Acts intel "store_deep" roomy := by
  refine ⟨17, by decide +kernel, fun env ld => ⟨fun β _ _ =>
    [⟨env.sym (.code 17), 0, 0, false, []⟩, ⟨env.sym (.code 18), β 0, 8, true, []⟩, ⟨env.sym (.code 19), β 0 + 136, 8, false, []⟩],
    fun β x s u _ low pre _ => ?_⟩⟩
  have sp : s.reg 4 = β 0 + 136 := Sig.pre_sp pre
  have back : s.mem.word (s.reg 4) 8 0 = x.getD 6 0 := Sig.pre_link pre rfl
  have low := low 0
  have kept (a : W) (h : 8 ≤ (a - β 0).toNat) (w) : s.mem.write (β 0) 8 w a = s.mem a := ite_eq_right (by omega)
  have same (w) : (s.mem.write (β 0) 8 w).word (β 0 + 136) 8 0 = s.mem.word (β 0 + 136) 8 0 := by
    simp only [Mem.word, Mem.readNat, Nat.mul_zero, Nat.sub_zero, Nat.min_self]
    simp (disch := bv_omega) only [kept]
  have at' : s.reg 4 + 18446744073709551480#64 = β 0 := by rw [sp]; bv_omega
  refine ⟨⟨fun l => if l = 4 then s.reg 4 + 8 else s.reg l, s.mem.write (β 0) 8 [s.reg 2], x.getD 6 0⟩, _, ?_,
    Sig.post_of pre rfl rfl rfl (fun l h => ite_eq_right ?_) fun a => ?_, trivial, ?_⟩
  · refine .step (s1 := ⟨s.reg, s.mem, env.sym (.code 18)⟩) ((deep.step0 ld pre.rip).trans ?_)
      (.step (s1 := ⟨s.reg, s.mem.write (β 0) 8 [s.reg 2], env.sym (.code 19)⟩) ((deep.step1 ld rfl).trans ?_) (.step ((deep.step2 ld rfl).trans ?_) .done))
    · rw [← show s.rip = env.sym (.code 17) from pre.rip]; rfl
    · rw [← at']; rfl
    · rw [← back, sp, ← same, ← sp]; rfl
  · rintro rfl; revert h; decide
  · by_cases h : 8 ≤ (a - β 0).toNat
    · exact .inl (kept a h _)
    · refine .inr ⟨⟨0, 0, 136, true⟩, .head _, rfl, (a - β 0).toNat, ⟨rfl, Nat.zero_le _, by dsimp only; omega⟩, show a = β 0 + BitVec.ofNat 64 (a - β 0).toNat by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega, ?_⟩
      rw [show (a - β 0).toNat / 8 = 0 by omega]; exact .head _
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨.inl rfl, .inr ⟨⟨0, 0, 136, true⟩, .head _, 0, by decide, show 0 + 8 ≤ 136 by decide, by simp [addr], fun _ => rfl⟩,
      .inr ⟨⟨0, 136, 144, false⟩, .tail _ (.head _), 136, by decide, show 136 + 8 ≤ 144 by decide, rfl, nofun⟩⟩

stack_check near.accepted intel false (modes false) (· == "pick_near")
stack_check above.accepted arm true (modes true) (· == "pick_above")

theorem near.framed : FramedRoutine intel false "pick_near" := routine_framed (near.accepted _ (by decide))
theorem above.framed : FramedRoutine arm true "pick_above" := routine_framed (above.accepted _ (by decide))
theorem far.unframed : ¬FramedRoutine intel false "pick_far" := not_framed far.acts [5, 7, 0] (by decide +kernel)
theorem deep.unframed : ¬FramedRoutine intel false "store_deep" := not_framed deep.acts [] (by decide +kernel)
theorem below.unframed : ¬FramedRoutine arm true "pick_below" := not_framed below.acts [5, 7, 0] (by decide +kernel)
/-- MXCSR has another value between the call and the return. -/
theorem restores.unframed : ¬FramedRoutine X86.code false "pick_restores" := not_framed X86.restores.acts [5, 7, 0] (by decide +kernel)

/-! ## A value that waits below the stack pointer, and is then stored or jumped to -/

theorem moved {a64 l} (h : (run (load l) l.length (fun _ _ => 0) (first a64)).any (fun x => x.2.all (·.rip != 100) &&
      (trial (load l) (sig a64) (modes a64) 4096 x.2.length (fun _ _ => 0) (fun _ _ => 1) (first a64)).any fun t =>
        (List.range Loc.count).all (fun r => t.reg r == x.1.reg r) && (t.rip != x.1.rip || t.mem 8 != x.1.mem 8)) = true) :
    ¬Undisturbed (load l) (sig a64) (modes a64) (fun _ _ => 0) (first a64) := fun c => by
  simp only [Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨x, e, away, t', k, -, h⟩ := h
  obtain ⟨t, I, -, rip, mem⟩ := c x.1 x.2 (fun _ _ => 1) (steps_iff.2 ⟨_, e⟩) fun e m => by
    have := away e m
    cases a64 <;> exact this
  rw [show (4096 : W) = (first a64).reg (sig a64).sp from (ite_eq_left rfl).symm, trial_of I] at k
  cases k
  exact h.elim (· rip) fun h => (mem 8).elim h (by cases a64 <;> decide)

theorem stored : ¬Undisturbed (load [lower 16, Stack.arm (.st 8 1 (.off 32 0)), raise 16, lower 16, Stack.arm (.ld 8 false true 2 (.off 32 0)),
    Stack.arm (.st 8 2 (.off 3 1)), Stack.arm (.movw .movz true 2 0 0)]) (sig true) (modes true) (fun _ _ => 0) (first true) := moved (by decide +kernel)

theorem jumped : ¬Undisturbed (load [Stack.intel .sub [.r 4 64, .imm 256], Stack.intel .mov [stack 0, .r 1 64], Stack.intel .add [.r 4 64, .imm 256],
    Stack.intel .sub [.r 4 64, .imm 256], Stack.intel .ret []]) (sig false) (modes false) (fun _ _ => 0) (first false) := moved (by decide +kernel)

/-! ## Names -/

theorem names {f} (h : f.toList.take 7 = "fastpq_".toList) : routineName f = false ↔ f = "fastpq_keccak_rounds_apple" ∨ f ∈ Api.enters ++ Api.leaves := by
  simp [routineName, h, Edge.x86Names, Edge.a64Names, Api.enters, Api.leaves, imp_iff_not_or, or_comm, or_left_comm]

theorem strangers : ∀ f ∈ ["memcpy", "fastpq_keccak_rounds_apple", "fastpq_edge_enter_x86", "fastpq_edge_leave_dit"],
    ¬CallsRoutines [⟨[], [], [(f, 0)]⟩] (Frames.one (.call (.fn f) .nil)) := fun f hf h => by
  have := h _ (.head _) f (by simp [Top.names])
  clear h; revert f; decide +kernel

end PQ.Claims
