import MoulinBinary.ControlKit
import Processor.Image
/-! A small program, and two calls that test its binaries, also with some bytes changed. No theorem on security uses them. -/
namespace Threshold.Processor.Control.Twin
open Lang Isa.Core
deriving instance DecidableEq for Ev

/-- The entry copies its secret byte to a local array, writes 1 over the secret if it is 0, and commits. -/
def prog (_ : Unit) : Proc := ⟨⟨"small", 0, [⟨"x", .u8, .sec⟩],
    [("pub", Lab.pub, true), ("sec", .sec, true), ("inp", .pub, false), ("msg", .pub, false), ("priv", .sec, false), ("coins", .sec, false)].map
      fun x => ⟨x.1, .u8, x.2.1, none, x.2.2⟩, [⟨"tmp", .u8, .sec, some 1, false⟩]⟩,
  .seq (.put 6 (.lit 0) (.get 1 (.lit 0))) (.seq (.set 0 (.get 6 (.lit 0)))
    (.seq (.put 1 (.lit 0) (.sel (.bin .eq .u8 (.var 0) (.lit 0)) (.lit 1) (.var 0))) (.commit ⟨0, .lit 0, .lit 0⟩ ⟨0, .lit 0, .lit 0⟩ 1))), .lit 0⟩

/-- B with the bytes x.2 written over its bytes from place x.1 on, for each x in l. -/
def patch (B : Binary Unit) (l : List (Nat × Bytes)) : Binary Unit :=
  { B with I := { B.I with bytes := l.foldl (fun b x => b.take x.1 ++ x.2 ++ b.drop (x.1 + x.2.length)) B.I.bytes } }

/-! Two calls, on the secrets 0 and 1. Code from 0, callbacks at 2048, workspace at 2080, the store at 2464, the stack below 3008 and arguments above.
The workspace is zero. The stack below 3000, the flags and the free registers without an argument hold the secret, and the commit leaves it in flags and free registers. -/
def args : List Nat := [2048, 2080, 2464, 0, 2464, 1, 2464, 0, 2464, 0, 2464, 0, 2464, 0]
def place (T : Target) : Place := ⟨0, 2048, 2080, .replicate 6 2464, [7, 5000, 5001, 5002], 5003, regs T 3008 5003 args 0⟩
variable (B : Binary Unit) (x : Nat)
def memory : Nat := number (B.I.bytes ++ .replicate (2048 - B.I.bytes.length) 0 ++ [7, 5000, 5001, 5002].flatMap word ++ .replicate 384 0 ++ .replicate 536 x ++
  word (if B.T.link = none then 5003 else 0) ++ (args.drop B.T.args.length).flatMap word)
def first : State := ⟨regs B.T 3008 5003 args x, fun a => cell 8 (memory B x) a.toNat, .ofNat 64 (B.entry ()).1⟩
def junk (s : State) : State := { s with reg := fun r => if r < Loc.count then .ofNat 64 x else s.reg r }
def call (ideal : Bool) : Call := B.call prog () (place B.T) (ins x) (junk x) ideal
/-- The events of the call. -/
noncomputable def run : Events := B.kept prog () (place B.T) (ins x) (junk x) false (fun _ _ => 0) (first B x)

/-- Both calls are ready, and give the marks of the program: one commit, with no fault. -/
def Works : Prop := ∀ x ∈ [0, 1], (∀ ideal, (call B x ideal).Ready (first B x) (ins x)) ∧ noLeak (run B x) = marks keccakOracle (prog ()) (ins x)
/-- Both calls end swept. -/
def Sweeps : Prop := ∀ x ∈ [0, 1], (run B x).getLast? = some (.leak (call B x true).swept)
/-- The two calls show the same; the same before the return. -/
def Equal : Prop := (run B 0).map open_ = (run B 1).map open_
def Alike : Prop := (run B 0).dropLast.map open_ = (run B 1).dropLast.map open_
def Passes : Prop := Works B ∧ Sweeps B ∧ Equal B
/-- The two calls show different events: before the return, or only in what the return leaves. -/
def Times : Prop := Works B ∧ Sweeps B ∧ ¬ Equal B
def Leaves : Prop := Works B ∧ Alike B ∧ ¬ Equal B

def seen : Events := [.leak [], .leak [0], .leak [0], .leak [0], .leak [], .leak [0], .leak [], .leak [], .leak [0], .leak [], .leak [0], .leak [], .leak [0],
  .leak [], .leak [0], .commit ([], [1])]
theorem trace_prog : ∀ x ∈ [0, 1], trace keccakOracle (prog ()) (ins x) = seen := by decide +kernel
theorem refused (w : Works B) (d : ¬ Equal B) : Fails B prog :=
  fails (fun x hx => (w x hx).1) (fun x hx => by rw [trace_prog x hx]; decide) ((trace_prog 0 (by simp)).trans (trace_prog 1 (by simp)).symm)
    (fun x hx f => by
      have : _ ∈ noLeak (run B x) := Free.fault_marks.2 f
      rw [(w x hx).2, marks, trace_prog x hx] at this
      revert this; decide) d

/-- The run by evaluation, if the call is ready. -/
def quick (f : Mem → Env) (x : Nat) : Option Events :=
  if (call B x true).Ready (first B x) (ins x) then (eval (call B x false) f (memory B x) (first B x)).map (settle ([], [x])) else none
/-- The tests on the two calls: the marks, and whether Sweeps, Alike and Equal hold. -/
def test (f : Mem → Env) : Option (Bool × Bool × Bool) :=
  match quick B f 0, quick B f 1 with
  | some u, some v => if noLeak u = noLeak seen ∧ noLeak v = noLeak seen then
      some (u.getLast? = some (.leak (call B 0 true).swept) ∧ v.getLast? = some (.leak (call B 1 true).swept),
        u.dropLast.map open_ = v.dropLast.map open_, u.map open_ = v.map open_) else none
  | _, _ => none
variable {B x} {f : Mem → Env} (hf : f = B.T.fetch)
include hf
theorem run_eq {u} (h : quick B f x = some u) : (∀ ideal, (call B x ideal).Ready (first B x) (ins x)) ∧ run B x = u := by
  unfold quick at h; split at h
  · next r =>
    obtain ⟨v, a, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨fun _ => { r with }, congrArg (settle ([], [x])) (eval_eq hf (fun s => ⟨rfl, fun l y => if_neg (Nat.not_lt.2 y)⟩) rfl regs_zero rfl a)⟩
  · cases h
theorem of_test {a b c} (h : test B f = some (a, b, c)) : Works B ∧ (a = true ↔ Sweeps B) ∧ (b = true ↔ Alike B) ∧ (c = true ↔ Equal B) := by
  unfold test at h; split at h
  · next u v hu hv =>
    obtain ⟨⟨m0, m1⟩, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    simp only [Works, Sweeps, Alike, Equal, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, (run_eq hf hu).2, (run_eq hf hv).2,
      decide_eq_true_eq, marks, trace_prog 0 (by simp), trace_prog 1 (by simp)]
    exact ⟨⟨(run_eq hf hu).1, m0⟩, (run_eq hf hv).1, m1⟩
  · cases h
theorem passes (h : test B f = some (true, true, true)) : Passes B := let k := of_test hf h; ⟨k.1, k.2.1.1 rfl, k.2.2.2.1 rfl⟩
theorem times (h : test B f = some (true, false, false)) : Times B ∧ Fails B prog :=
  let k := of_test hf h; have d := fun e => nomatch k.2.2.2.2 e; ⟨⟨k.1, k.2.1.1 rfl, d⟩, refused B k.1 d⟩
theorem leaves (h : test B f = some (false, true, false)) : Leaves B ∧ Fails B prog :=
  let k := of_test hf h; have d := fun e => nomatch k.2.2.2.2 e; ⟨⟨k.1, k.2.2.1.1 rfl, d⟩, refused B k.1 d⟩

end Threshold.Processor.Control.Twin
