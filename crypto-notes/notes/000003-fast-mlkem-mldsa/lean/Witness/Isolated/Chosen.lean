import Witness.Isolated.Routines
import Witness.Claims.X86
import Witness.Claims.Convention
/-! # The function that gives the trace of the machine is chosen before the call -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Chosen
open Isa Isa.Sym Real Edge Edge.Claims Executions Isolated.Routines
open Isa.Core
open Isa.X86 hiding rsp rax
open PQ.Claims (upTo upTo_eq pick call)

/-! ## Entry and copy code -/

instance {p name a64 ins post P f x w} [Denied (P (x ++ [back]))] : Shown (LeafAt p name a64 ins post P f x w) :=
  let c := terms p name a64 ins post
  have : Tries ((Nat → W) → List W → List Event) := ⟨[2, w].map fun v _ _ => trace (envOf p c) (start p c (x ++ [back]) v)⟩
  by delta LeafAt; infer_instance

instance {p name a64 d odd} : Shown (CopiesAt p name a64 d odd) :=
  have : Tries (W → W → Nat → W → List Event) := ⟨[0, 1].map fun v _ _ _ _ => trace (envOf p none') (copy p name a64 d v odd)⟩
  by delta CopiesAt; infer_instance

theorem tells : ¬LeafAt intel "enter_tells" false [] flags (fun _ => True) (fun _ => []) [] 3 := Routines.tells
theorem copy_branches : ¬CopiesAt intel "copy_branches" false 8232 := Routines.copy_branches

/-! ## Routines -/

open Claims.X86 (code)

abbrev terms (name : String) : Contract := Claims.contract code name (pick false).sig
/-- The secret words 5 and 7 and the secret index `k`. -/
abbrev words (k : W) : List W := call (pick false).sig [5, 7, k]

/-- `Acts` on two calls that differ in the index. -/
abbrev ActsAt (name : String) : Prop := Acts code name (pick false) on
  [[envOf code (terms name), bases code (terms name), words 0, start code (terms name) (words 0), fun _ _ => 0],
   [envOf code (terms name), bases code (terms name), words 1, start code (terms name) (words 1), fun _ _ => 0]]

instance {env u s T} {φ : State → List W → Prop} [∀ y (r : Later s), Shown (φ r.state y)] : Shown (∃ s' y, Steps env u s s' T ∧ φ s' y) :=
  (Shown.among (φ := fun y => ∃ s', Steps env u s s' T ∧ φ s' y) [[5], [7]]).of fun ⟨y, s', h⟩ => ⟨s', y, h⟩

instance {i o} : Decidable ((pick false).post i o) := inferInstanceAs (Decidable (_ = _))

instance {name} : Shown (ActsAt name) :=
  have : Tries ((Nat → W) → List W → List Bytes → List Event) :=
    ⟨[0, 1].map fun k _ _ _ => trace (envOf code (terms name)) (start code (terms name) (words k))⟩
  by delta ActsAt; infer_instance

theorem branches : ¬ActsAt "pick_branches" := fun ⟨entry, he, k⟩ => by
  cases (show _ = some ((code.labels.lookup "pick_branches").getD 0) by decide +kernel).symm.trans he
  let c := terms "pick_branches"
  have h : (valid code c (words 0) && valid code c (words 1) && ((envOf code c).code back).isNone &&
      (upTo (envOf code c) 32 (start code c (words 0))).any fun r => (upTo (envOf code c) 32 (start code c (words 1))).any (·.2 != r.2)) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none, bne_iff_ne] at h
  obtain ⟨⟨⟨v, v'⟩, out⟩, r, e, r', e', ne⟩ := h
  obtain ⟨a, b, -, d⟩ := valid_ok v
  have low (b) : (bases code c b).toNat < 2 ^ 64 - 2 ^ 32 := by
    have := Isa.Witness.residue_lt code.data.length c.aligns b; rw [bases, BitVec.toNat_ofNat]; split <;> omega
  obtain ⟨T, k, k'⟩ := k a
  obtain ⟨s, _, run, post, -⟩ := k b low d trivial
  obtain ⟨s', _, run', post', -⟩ := k' b low (valid_ok v').2.2.2 trivial
  exact ne ((upTo_eq ((show s'.rip = back from post'.rip) ▸ out) run' e').2.trans (upTo_eq ((show s.rip = back from post.rip) ▸ out) run e).2.symm)

theorem twins : ActsAt "pick_good" ∧ At (EntersX86 Code.edge_x86 "fastpq_edge_enter_x86") rfl [0x1f80] ∧
    CopiesAt Code.edge_x86 "fastpq_edge_copy_avx2" false 8232 := by shown

end PQ.Isolated.Chosen

/-! ## Calls from C

Each call alone satisfies the statement, and the two together do not. -/
namespace PQ.Isolated.Chosen.Calls
open Isa Isa.Core Isa.X86 Join.Controls

def returns : Results := fun _ a m r => ∃ n, a = [.int n] ∧ r = (.int n, m)

abbrev RunsAt (n : Nat) : Prop :=
  (build branching).Runs returns (fun _ _ _ => 0) on [["routine", [.int n], held n, place branching, start n, fun _ _ => 0]]

theorem runs_once {n k} (h : let r := after branching k n
      r.1.rip = 100 ∧ r.1.reg 4 = 528 ∧ (∀ l ∈ (Frame.abi false).saved ++ (Frame.abi false).fixed, r.1.reg l = (start n).reg l) ∧ n = (r.1.reg 0).toNat ∧
      r.2.flatMap Executions.stored = [] ∧ ∀ e ∈ r.2, e.size = 0 ∨ e.addr = 520 ∧ e.size = 8 ∧ e.isStore = false) : RunsAt n := by
  obtain ⟨rip, sp, kept, v, mem, seen⟩ := h
  refine ⟨fun _ _ _ => (after branching k n).2, fun _ _ => ⟨show 1 ≤ 6 by decide, _, .head _, 0, rfl, fun _ h _ => List.mem_singleton.1 h, fun c =>
    ⟨_, ⟨n, rfl, rfl⟩, _, steps_iff.2 ⟨_, ends rip⟩, rip, sp, kept, .inr (congrArg _ v), ?_, fun _ => rfl, fun e he => (seen e he).imp_right ?_⟩⟩⟩
  · rw [funext fun a => (Executions.run_other (ends rip)).2 a (mem ▸ nofun)]; exact c.holds
  · rintro ⟨a, n, s⟩; exact ⟨.link, _, rfl, by rw [a]; exact Nat.le_refl _, by rw [a, n]; exact Nat.le_refl _, by simp [s]⟩

theorem runs_each : RunsAt 0 ∧ RunsAt 1 := ⟨runs_once (k := 4) (by decide +kernel), runs_once (k := 5) (by decide +kernel)⟩

abbrev ComparesAt (x : UInt8) : Prop := Compares (fun _ _ _ _ => True) (fun _ _ _ => 0) on [[both, pair (.byte x) (.byte 0)]]

theorem compares_once (x) : ComparesAt x :=
  ⟨fun _ => (_, [x.toBitVec], [0]), fun _ => ⟨_, _, [x.toBitVec], [0], rfl, rfl, rfl, rfl, fun _ _ _ => trivial⟩⟩

macro_rules | `(tactic| deny) => `(tactic| first | exact fun k => k runs_each | exact fun k => k ⟨compares_once 0, compares_once 1⟩ | fail)

theorem branches : ¬((build branching).Runs returns (fun _ _ _ => 0) on [["routine", [.int 0], held 0, place branching, start 0, fun _ _ => 0],
    ["routine", [.int 1], held 1, place branching, start 1, fun _ _ => 0]]) := fun ⟨T, k⟩ => by
  have one {n j} (rip : (after branching j n).1.rip = 100) {r} (h : (place branching).Returns false ⟨branching, [], [("routine", 0)]⟩ (held n) (fun _ _ => 0)
      (start n) (T "routine" 0 (place branching)) r) : (after branching j n).2 = T "routine" 0 (place branching) :=
    let ⟨_, st, e, _⟩ := h
    (steps_end (steps_iff.2 ⟨_, ends rip⟩) st (congrArg (place branching).env.code rip) (by rw [e]; rfl)).2
  obtain ⟨k, k'⟩ := k
  obtain ⟨-, _, hp, _, he, -, h⟩ := k (by decide) ⟨_, 0, rfl, rfl⟩
  obtain ⟨-, _, hp', _, he', -, h'⟩ := k' (by decide) ⟨_, 1, rfl, rfl⟩
  cases List.mem_singleton.1 hp; cases he; cases List.mem_singleton.1 hp'; cases he'
  obtain ⟨_, -, h⟩ := h (calls (by decide) 0)
  obtain ⟨_, -, h'⟩ := h' (calls (by decide) 1)
  exact absurd ((one (j := 4) (by decide +kernel) h).trans (one (j := 5) (by decide +kernel) h').symm) (by decide +kernel)

theorem hides : ¬(Compares (fun _ _ _ _ => True) (fun _ _ _ => 0) on [[both, pair (.byte 0) (.byte 0)], [both, pair (.byte 1) (.byte 0)]]) :=
  fun ⟨_, k, k'⟩ => by
  obtain ⟨p, _, a, _, e, c, -, t, -⟩ := k ⟨(.unset, #[]), trivial⟩
  obtain ⟨p', _, a', _, e', c', -, t', -⟩ := k' ⟨(.unset, #[]), trivial⟩
  cases (show a = a' from congrArg (·.2.1) (t.symm.trans t'))
  simp only [both, List.cons.injEq, NistP.Edge.Val.ptr.injEq, NistP.Edge.Val.int.injEq, and_true] at e e'
  obtain ⟨rfl, -, l⟩ := e
  obtain ⟨rfl, -⟩ := e'
  rw [← l] at c c'
  exact absurd (c.trans c'.symm) (by decide)

end PQ.Isolated.Chosen.Calls
