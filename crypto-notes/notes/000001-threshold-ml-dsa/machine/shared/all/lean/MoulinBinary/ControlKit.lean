import Steps.KeptFacts
import MoulinBinary.ControlRun
import Lang.Types
/-! Controls: small binaries that branch on a secret, index by it, or leave it behind show different events on two calls, and so meet none of six
statements on single calls, for any transducer. No theorem on security uses them. -/
namespace Threshold.Processor.Control
open Lang Isa.Core

/-- Three checked entries: one does nothing (0), one sends an empty reply (1), one hashes its secret to no output (2). -/
def head : Head := ⟨"small", 0, [], [("pub", Lab.pub), ("sec", .sec), ("inp", .pub), ("msg", .pub), ("priv", .sec), ("coins", .sec)].map
  fun x => ⟨x.1, .u8, x.2, none, false⟩, []⟩
def small (k : Fin 3) (_ : Unit) : Proc := ⟨head, match k with
  | 0 => .skip | 1 => .reply ⟨0, .lit 0, .lit 0⟩ ⟨0, .lit 0, .lit 0⟩ | 2 => .xof .shake256 ⟨1, .lit 0, .lit 0⟩ [⟨1, .lit 0, .lit 1⟩], .lit 0⟩
theorem small_checked : ∀ k, (small k ()).entryChecked = true := by decide
/-- The secret part of the store is the one byte x. -/
def ins (x : Nat) : List Bytes := [[], [x], [], [], [], []]
/-- The hash function stands at 96. -/
def binary (T : Target) (b : Bytes) : Binary Unit := ⟨T, ⟨b, 16, [(96, .shake256, 1)]⟩, fun _ => (0, 48)⟩

/-- Code from 0, callbacks at 128, workspace at 160, the store at 208, the stack below 256 and arguments above. An earlier call has left the
secret on the stack. Flags and free registers without an argument are zero. -/
def word (v : Nat) : Bytes := (List.range 8).map fun k => v >>> (8 * k) % 256
def number (b : Bytes) : Nat := b.foldr (fun x a => x + 256 * a) 0
def args : List Nat := [128, 160, 208, 0, 208, 1, 208, 0, 208, 0, 208, 0, 208, 0]
/-- The stack ends at top, the return address is back; x in flags and free registers without an argument, 5 in the other registers. -/
def regs (T : Target) (top back : Nat) (args : List Nat) (x : Nat) (r : Loc) : Isa.W := .ofNat 64 <|
  if Loc.count ≤ r then 0 else if r = T.sp then (if T.link = none then top - 8 else top) else if T.link = some r then back else
    ((T.args.zip args).lookup r).getD (if r ∈ T.free then x else 5)
def place (T : Target) : Place := ⟨0, 128, 160, .replicate 6 208, [7, 1000, 1001, 1002], 1003, regs T 256 1003 args 0⟩
def memory (T : Target) (b : Bytes) (x : Nat) : Nat :=
  number (b ++ .replicate (128 - b.length) 0 ++ [7, 1000, 1001, 1002].flatMap word ++ .replicate 48 0 ++ x :: .replicate 31 0 ++ x :: .replicate 7 0 ++
    word (if T.link = none then 1003 else 0) ++ (args.drop T.args.length).flatMap word)
def first (T : Target) (b : Bytes) (x : Nat) : State := ⟨(place T).regs, fun a => cell 8 (memory T b x) a.toNat, 0⟩
/-- Calls out leave the secret in the flags, and so do instructions in the flags that the model leaves open. -/
def junk (x : Nat) (s : State) : State := { s with reg := fun r => if r ∈ Machine.parity :: Machine.flags then .ofNat 64 x else s.reg r }

variable (T : Target) (b : Bytes) (k : Fin 3)
def call (x : Nat) (ideal : Bool) : Call := (binary T b).call (small k) () (place T) (ins x) (junk x) ideal
/-- The events of the call, with real hashes. -/
noncomputable def run (x : Nat) : Events := (binary T b).kept (small k) () (place T) (ins x) (junk x) false (fun _ _ => 0) (first T b x)
/-- Events as numbers. -/
def flat {σ : Type} (l : List (Ev σ)) : List (Nat × List Nat) := l.map fun
  | .leak w => (0, w) | .hash .. => (1, []) | .reveal w => (2, w) | .commit _ => (3, []) | .reply a c => (4, a ++ c) | .fault => (5, [])
def Set (x : Nat) : Prop := ∀ ideal, (call T b k x ideal).Ready (first T b x) (ins x)

/-- On the secrets 0 and 1 the call is ready, and gives the marks of the program other than calls of hash functions, with no fault. -/
def Works : Prop := ∀ x ∈ [0, 1], Set T b k x ∧ flat (noLeak (run T b k x)) = if k = 1 then [(4, [])] else []
/-- Both calls end swept. -/
def Sweeps : Prop := ∀ x ∈ [0, 1], (flat (run T b k x)).getLast? = some (0, (call T b k x true).swept)
/-- The two calls show the same. -/
def Equal : Prop := flat ((run T b k 0).map open_) = flat ((run T b k 1).map open_)
/-- The three tests on the two calls. -/
def Passes : Prop := Works T b k ∧ Sweeps T b k ∧ Equal T b k
/-- The two calls show different events; with Sweeps, the difference is not in what the return leaves. -/
def Leaves : Prop := Works T b k ∧ ¬ Equal T b k
def Times : Prop := Leaves T b k ∧ Sweeps T b k
/-- The binary B of the program p meets none of six statements on all ready calls, for any transducer: three on the events, three on runs that end. -/
def Fails (B : Binary Unit) (p : Unit → Proc) : Prop := ∀ bare : Unit → Prop, ¬ bare () →
  (∀ F, ¬ InPlace B p bare F ∧ ¬ EndsInPlace B p bare F ∧ ¬ ShownIn B p bare F ∧ ¬ EndsShown B p bare F) ∧ ¬ Steady B p bare ∧ ¬ EndsSteady B p bare
def Refused : Prop := Fails (binary T b) (small k)

def seen : Fin 3 → Events
  | 0 => []
  | 1 => [.leak [], .leak [0], .leak [], .leak [0], .leak [], .leak [0], .leak [], .leak [0], .reply [] []]
  | 2 => [.leak [], .leak [0], .leak [], .leak [1], .leak [], .leak [0], .leak [], .leak [0], .hash .shake256 [1] 0]
theorem trace_small (O : Oracle) (x : Nat) : trace O (small k ()) (ins x) = seen k ∧ Ev.fault ∉ seen k :=
  match k with | 0 => ⟨rfl, by simp [seen]⟩ | 1 => ⟨rfl, by simp [seen]⟩ | 2 => ⟨rfl, by simp [seen]⟩
theorem fault_flat {l : Events} (h : Ev.fault ∈ l) : (5, []) ∈ flat (noLeak l) :=
  List.mem_map.2 ⟨.fault, Free.fault_marks.2 h, rfl⟩
/-- Two ready calls on which the program has the same trace, and the binary has no fault and shows different events. -/
theorem fails {B : Binary Unit} {p : Unit → Proc} {P : Place} {s : Nat → State} {j : Nat → State → State}
    (r : ∀ x ∈ [0, 1], ∀ ideal, (B.call p () P (ins x) (j x) ideal).Ready (s x) (ins x))
    (n : ∀ x ∈ [0, 1], Ev.fault ∉ trace keccakOracle (p ()) (ins x)) (t : trace keccakOracle (p ()) (ins 0) = trace keccakOracle (p ()) (ins 1))
    (f : ∀ x ∈ [0, 1], Ev.fault ∉ B.kept p () P (ins x) (j x) false (fun _ _ => 0) (s x))
    (same : (B.kept p () P (ins 0) (j 0) false (fun _ _ => 0) (s 0)).map open_ = (B.kept p () P (ins 1) (j 1) false (fun _ _ => 0) (s 1)).map open_ → False) :
    Fails B p := by
  have r0 := r 0 (by simp)
  have r1 := r 1 (by simp)
  have n0 := n 0 (by simp)
  have n1 := n 1 (by simp)
  have m : marks keccakOracle (p ()) (ins 0) = marks keccakOracle (p ()) (ins 1) := congrArg noLeak t
  have e : ∀ x ∈ [0, 1], ∀ u, B.Ends p () P (ins x) (j x) false (fun _ _ => 0) (s x) u → u = B.kept p () P (ins x) (j x) false (fun _ _ => 0) (s x) :=
    fun x hx u ⟨l, a, z⟩ => by
      obtain ⟨l', a', z'⟩ := Free.ends_kept (f x hx)
      rw [z, a.unique a']; exact z'.symm
  intro bare nb
  refine ⟨fun F => ⟨fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_⟩, fun h => ?_, fun h => ?_⟩
  · have a := ((h () _ _ _ _ keccakOracle (r0 true) (absurd · nb)).1 n0).2
    have c := ((h () _ _ _ _ keccakOracle (r1 true) (absurd · nb)).1 n1).2
    have a' := ((h () _ _ _ _ (fun _ _ => 0) (r0 true) (absurd · nb)).2 n0).1
    have c' := ((h () _ _ _ _ (fun _ _ => 0) (r1 true) (absurd · nb)).2 n1).1
    rw [t] at a
    exact same (congrArg _ (a'.trans ((congrArg _ (a.trans c.symm)).trans c'.symm)))
  · obtain ⟨u, ⟨l, a, a0⟩, -, a1⟩ := (h () _ _ _ _ keccakOracle (r0 true) (absurd · nb)).1 n0
    obtain ⟨v, ⟨l', c, c0⟩, -, c1⟩ := (h () _ _ _ _ keccakOracle (r1 true) (absurd · nb)).1 n1
    obtain ⟨u', u'', a2, ⟨_, a3, a4⟩, a5, -⟩ := (h () _ _ _ _ (fun _ _ => 0) (r0 true) (absurd · nb)).2 n0
    obtain ⟨v', v'', c2, ⟨_, c3, c4⟩, c5, -⟩ := (h () _ _ _ _ (fun _ _ => 0) (r1 true) (absurd · nb)).2 n1
    rw [t] at a1
    rw [a4, a3.unique a, ← a0, a1.trans c1.symm, e 0 (by simp) _ a2] at a5
    rw [c4, c3.unique c, ← c0, e 1 (by simp) _ c2] at c5
    exact same (congrArg _ (a5.trans c5.symm))
  · have a := h () _ [] [0] [] [] [] [] _ _ (fun _ _ => 0) (r0 false) (absurd · nb) n0
    have c := h () _ [] [1] [] [] [] [] _ _ (fun _ _ => 0) (r1 false) (absurd · nb) n1
    rw [show marks keccakOracle _ [[], [0], [], [], [], []] = _ from m] at a
    exact same (a.trans c.symm)
  · obtain ⟨u, a, a'⟩ := h () _ [] [0] [] [] [] [] _ _ (fun _ _ => 0) (r0 false) (absurd · nb) n0
    obtain ⟨v, c, c'⟩ := h () _ [] [1] [] [] [] [] _ _ (fun _ _ => 0) (r1 false) (absurd · nb) n1
    rw [show marks keccakOracle _ [[], [0], [], [], [], []] = _ from m] at a'
    rw [e 0 (by simp) _ a] at a'; rw [e 1 (by simp) _ c] at c'
    exact same (a'.trans c'.symm)
  · exact same (h () _ [] [] [] [0] [1] [] [] [] [] _ _ _ _ (fun _ _ => 0) (absurd · nb) ⟨rfl, rfl, rfl⟩ (r0 false) (r1 false)
      ⟨n0, n1⟩ (congrArg _ m))
  · obtain ⟨u, v, a, c, z⟩ := h () _ [] [] [] [0] [1] [] [] [] [] _ _ _ _ (fun _ _ => 0) (absurd · nb) ⟨rfl, rfl, rfl⟩ (r0 false) (r1 false)
      ⟨n0, n1⟩ (congrArg _ m)
    rw [e 0 (by simp) _ a, e 1 (by simp) _ c] at z
    exact same z
theorem refused (h : Leaves T b k) : Refused T b k := by
  obtain ⟨w, d⟩ := h
  refine fails (j := junk) (fun x hx => (w x hx).1) (fun x _ => (trace_small k _ x).1 ▸ (trace_small k keccakOracle x).2)
    ((trace_small k _ 0).1.trans (trace_small k _ 1).1.symm) (fun x hx f => ?_) fun h => d (congrArg flat h)
  have : _ ∈ flat (noLeak (run T b k x)) := fault_flat f
  rw [(w x hx).2] at this
  split at this <;> simp at this
/-- The call on the secret 0 is ready, and faults. -/
def Stuck : Prop := Set T b 0 0 ∧ (5, []) ∈ flat (run T b 0 0)

/-- The run by evaluation, if the call is ready. -/
def quick (f : Mem → Env) (x : Nat) : Option Events :=
  if (call T b k x true).Ready (first T b x) (ins x) then (eval (call T b k x false) f (memory T b x) (first T b x)).map (settle ([], [x])) else none
/-- The tests on the two calls: the marks, and whether Sweeps and Equal hold. -/
def trial (f : Mem → Env) : Option (Bool × Bool) :=
  match quick T b k f 0, quick T b k f 1 with
  | some u, some v => if ∀ w ∈ [u, v], flat (noLeak w) = if k = 1 then [(4, [])] else [] then
      some ((flat u).getLast? = some (0, (call T b k 0 true).swept) ∧ (flat v).getLast? = some (0, (call T b k 1 true).swept),
        flat (u.map open_) = flat (v.map open_)) else none
  | _, _ => none
theorem regs_zero {T top back args x} (r : Nat) (h : Loc.count ≤ r) : regs T top back args x r = 0 := by rw [regs, if_pos h]; rfl
variable {T b k} {f : Mem → Env} (hf : f = T.fetch)
include hf
theorem run_eq {x u} (h : quick T b k f x = some u) : Set T b k x ∧ run T b k x = u := by
  unfold quick at h; split at h
  · next r =>
    obtain ⟨v, a, rfl⟩ := Option.map_eq_some_iff.1 h
    have j : Plain (junk x) := fun s => ⟨rfl, fun l y => if_neg fun m => (by decide : ∀ l ∈ Machine.parity :: Machine.flags, ¬ Loc.count ≤ l) l m y⟩
    exact ⟨fun _ => { r with }, congrArg (settle ([], [x])) (eval_eq hf j rfl regs_zero rfl a)⟩
  · cases h
theorem of_test {a c} (h : trial T b k f = some (a, c)) : Works T b k ∧ (a = true ↔ Sweeps T b k) ∧ (c = true ↔ Equal T b k) := by
  unfold trial at h; split at h
  · next u v hu hv =>
    obtain ⟨z, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    simp only [Works, Sweeps, Equal, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, (run_eq hf hu).2, (run_eq hf hv).2,
      decide_eq_true_eq] at z ⊢
    exact ⟨⟨(run_eq hf hu).1, z.1⟩, (run_eq hf hv).1, z.2⟩
  · cases h
theorem passes (h : trial T b k f = some (true, true)) : Passes T b k := let z := of_test hf h; ⟨z.1, z.2.1.1 rfl, z.2.2.1 rfl⟩
theorem times (h : trial T b k f = some (true, false)) : Times T b k := let z := of_test hf h; ⟨⟨z.1, fun e => nomatch z.2.2.2 e⟩, z.2.1.1 rfl⟩
theorem leaves (h : trial T b k f = some (false, false)) : Leaves T b k := let z := of_test hf h; ⟨z.1, fun e => nomatch z.2.2.2 e⟩
theorem faults (h : (quick T b 0 f 0).any ((5, []) ∈ flat ·) = true) : Stuck T b := by
  obtain ⟨u, a, z⟩ := (Option.any_eq_true ..).1 h
  exact ⟨(run_eq hf a).1, (run_eq hf a).2 ▸ of_decide_eq_true z⟩

end Threshold.Processor.Control
