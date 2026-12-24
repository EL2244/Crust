import NistP.GoSmall.Asm.Units
import Isa.Include
/-!
# Faulty units do not meet `Performs`

The units of `refused.asm` add cells 1 and 2 of a space into cell 0.  Each but the first has one fault, and the statement itself, not only
the checker, is false of it: two calls, with 0 and with 1 in cell 1, break a clause.
-/
namespace NistP.GoSmall.Asm.Refused
open Isa Isa.Core Isa.X86 Trace
set_option maxRecDepth 100000
x86_program prog "refused.asm"

def task : Task := { lanes := [(⟨[0], 17⟩, .add ⟨[1], 16⟩ ⟨[2], 16⟩)] }
/-- Elements of one limb, at most 100 in sources and 200 in results. -/
def field : Vector := { planes := 1, bits := [0], size := 4, range c := [(0, if c = 17 then 200 else 100)], task _ _ a := if a = [] then some task else none }
def env : Env := ⟨fun a => (prog.code[a.toNat]?).map (·, a + 1), fun | .code i => .ofNat 64 i | .data _ => 0⟩
def sp : W := 0x10000000000
def w : W := 0x100000000000
def mem (x : W) : Mem := fun a =>
  if (a - sp).toNat < 16 then byteOf [0x4000000000000, w] (a - sp).toNat else if (a - w).toNat < 32 then byteOf [5, x, 3, 9] (a - w).toNat else 0x11
def st (e : ℕ) (x : W) : State := ⟨fun l => if l = 4 then sp else if l = Loc.mxcsr then 0x1f80 else 0x77, mem x, .ofNat 64 e⟩
def u0 : ℕ → Loc → W := fun _ _ => 0

/-- The run up to an address without code, or `some none` if it faults. -/
def ends (v : Env) : ℕ → State → Option (Option (State × List Event))
  | 0, _ => none
  | n + 1, s => if (v.code s.rip).isNone then some (some (s, [])) else match Isa.Core.step v (u0 0) s with
    | none => some none
    | some (s', e) => (ends v n s').map (·.map fun r => (r.1, e :: r.2))

theorem ends_eq {v : Env} : ∀ {n k s r x}, run v k u0 s = some r → v.code r.1.rip = none → ends v n s = some x → x = some r
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, 0, s, r, x, a, b, h => by cases a; simp only [ends, show v.code s.rip = none from b] at h; cases h; rfl
  | n + 1, k + 1, s, r, x, a, b, h => by
    rw [run] at a
    split at a; · cases a
    rename_i s1 e h1
    split at a; · cases a
    rename_i s2 es h2
    cases a
    have c : (v.code s.rip).isNone = false := by cases q : v.code s.rip; · simp [Isa.Core.step, q] at h1
                                                 rfl
    simp only [ends, c, h1, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    rw [ends_eq (r := (s2, es)) h2 b hy]; rfl

instance {V : Vector} {p c x v} : Decidable (V.Holds p c x v) := by unfold Vector.Holds; infer_instance
def kept : List W := (List.range 24).map (fun o => w + 8 + .ofNat 64 o) ++ (List.range 32).map fun o => sp - 16 + .ofNat 64 o
def inside (a : W) (n : ℕ) (e : Event) : Bool := a.toNat ≤ e.addr.toNat && e.addr.toNat + e.size ≤ a.toNat + n

/-- The clauses that a call keeps: return and saved registers, result, memory left as it was, memory touched. -/
def clauses (e : ℕ) (x : W) (r : State × List Event) : List Bool :=
  let s := st e x
  [r.1.rip == 0x4000000000000 && r.1.reg 4 == sp + 8 && r.1.reg 5 == 0x77 && r.1.reg Loc.mxcsr == 0x1f80 &&
     (List.range 16).all (fun i => (List.range' 2 6).all fun l => r.1.reg (Loc.v i l) == 0),
   decide (field.Holds 97 17 [word r.1.mem w 0] (x.toNat + 3)), kept.all (fun a => r.1.mem a == s.mem a),
   r.2.all fun e => e.size == 0 || !e.isStore && inside sp 16 e || inside w 24 e]

/-- The clauses that the two calls break; the last is that their traces are equal. -/
def broken (e : ℕ) : Option (List ℕ) :=
  match ends env 32 (st e 0), ends env 32 (st e 1) with
  | some (some a), some (some b) => some (((List.zipWith (· && ·) (clauses e 0 a) (clauses e 1 b) ++ [decide (a.2 = b.2)]).zipIdx.filter (!·.1)).map (·.2))
  | some none, _ => some [0]
  | _, _ => none

theorem entry (e) {x : W} (hx : x = 0 ∨ x = 1) : Abi.Entry { a64 := false } env prog e 4 w [] (st e x) := by
  have a : [word (mem 0) sp 1] = [w] ∧ [word (mem 1) sp 1] = [w] := by decide +kernel
  have s : (st e x).reg (Abi.sp { a64 := false }) = sp := rfl
  refine ⟨rfl, ?_, nofun, nofun, fun j d h => by simp [show prog.data = [] from rfl] at h, ?_, ?_, nofun, by decide +kernel⟩ <;> rw [s]
  · rcases hx with rfl | rfl; exacts [a.1, a.2]
  · decide +kernel
  · exact .inr (by decide +kernel)

theorem one {e} {x : W} (hx : x = 0 ∨ x = 1) {s' tr} (b : Abi.Back { a64 := false } (st e x) s') (d : field.Does 97 "" [] (word (mem x) w) (word s'.mem w))
    (m : ∀ a, s'.mem a = mem x a ∨ Among (sp - .ofNat 64 0) 0 a ∨ ∃ i ∈ task.written, Among (w + .ofNat 64 (8 * i)) 8 a)
    (t : ∀ e ∈ tr, Abi.Touches { a64 := false } env prog task w sp 0 e) : env.code s'.rip = none ∧ clauses e x (s', tr) = [true, true, true, true] := by
  obtain ⟨b1, b2, b3, b4, b5⟩ : Returned (st e x) s' false := b
  have r : s'.rip = 0x4000000000000 := b1.trans (show word (mem x) sp 0 = _ by rcases hx with rfl | rfl <;> decide +kernel)
  refine ⟨by rw [r]; decide +kernel, ?_⟩
  simp only [clauses, List.cons.injEq, and_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨r, b2⟩, b3⟩, b4⟩, fun i hi l hl => b5 i l (List.mem_range.1 hi) (by simp at hl; omega) (by simp at hl; omega)⟩, ?_, fun a ha => ?_, fun e he => ?_⟩
  · refine d (fun _ => 0) task rfl (fun s => if s.cells = [1] then x.toNat else 3) ?_ (by simp [task]) _ (.head _)
    rcases hx with rfl | rfl <;> decide +kernel
  · rcases m a with h | ⟨o, h, -⟩ | ⟨i, hi, o, ho, h⟩
    · exact h
    · omega
    · obtain rfl : i = 0 := by simpa [task, Task.written] using hi
      have k : kept.all (fun a => (List.range 8).all fun o => a != w + .ofNat 64 (8 * 0) + .ofNat 64 o) = true := by decide +kernel
      exact absurd h (bne_iff_ne.1 (List.all_eq_true.1 (List.all_eq_true.1 k a ha) o (List.mem_range.2 ho)))
  · by_cases z : e.size = 0
    · exact .inl (.inl z)
    rcases t e he with h | ⟨-, j, d, h, -⟩ | ⟨o, h, -⟩ | ⟨h, o, ho, k⟩ | ⟨i, k, ⟨o, ho, ha⟩, h⟩
    · exact absurd h z
    · simp [show prog.data = [] from rfl] at h
    · simp [Abi.own, Abi.saved] at h; omega
    · refine .inl (.inr ⟨h, ?_⟩)
      simp only [inside, k, sp, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      simp at ho ⊢; omega
    · have := h (k - 1) (by omega)
      simp [Task.Near, Task.written, Task.sources, task, Elem.srcs] at this
      refine .inr ?_
      simp only [inside, ha, w, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      simp; omega

theorem needs {name e l} (at' : prog.labels.lookup name = some e) (h : Performs env prog name { a64 := false } field 97 "") (b : broken e = some l) : l = [] := by
  obtain ⟨e', he, T, h⟩ := h
  obtain rfl : e' = e := Option.some.inj (he.symm.trans at')
  obtain ⟨_, s, r0, b0, d0, m0, t0⟩ := h [] task w _ u0 rfl (entry e' (.inl rfl))
  obtain ⟨_, t, r1, b1, d1, m1, t1⟩ := h [] task w _ u0 rfl (entry e' (.inr rfl))
  obtain ⟨c0, k0⟩ := one (.inl rfl) b0 d0 m0 t0
  obtain ⟨c1, k1⟩ := one (.inr rfl) b1 d1 m1 t1
  have f0 := fun x => ends_eq (n := 32) (x := x) r0 c0
  have f1 := fun x => ends_eq (n := 32) (x := x) r1 c1
  have q : Abi.shown { a64 := false } (st e' 1) = Abi.shown { a64 := false } (st e' 0) := by simp only [Abi.shown, st]
  rw [q] at f1 k1
  unfold broken at b
  generalize ends env 32 (st e' 0) = x at b f0
  generalize ends env 32 (st e' 1) = y at b f1
  match x, y, b with
  | some (some _), some (some _), b =>
    cases f0 _ rfl; cases f1 _ rfl
    simp only [k0, k1, decide_true] at b
    exact (Option.some.inj b).symm
  | some none, _, _ => cases f0 _ rfl
  | some (some _), some none, b | some (some _), none, b | none, _, b => cases b

/-- The faults, each with the clauses that it breaks. -/
def faults : List (String × List ℕ) := [("no_result", [1]), ("wrong_result", [1]), ("out_of_range", [1]), ("secret_branch", [4]), ("secret_index", [4]), ("plain_load", [4]),
  ("product_without_mxcsr", [4]), ("bp_changed", [0]), ("upper_half_left", [0]), ("source_changed", [2]), ("neighbour_changed", [2, 3]), ("read_past_task", [3]),
  ("store_below_stack", [2, 3]), ("argument_changed", [2, 3]), ("no_return", [0])]

theorem clauses_broken : (prog.labels.lookup "all_right").bind broken = some [] ∧ ∀ f ∈ faults, (prog.labels.lookup f.1).bind broken = some f.2 ∧ f.2 ≠ [] := by decide +kernel

/-- STATUS: none of 15 units with one fault (result, range, branch, address, plain load, product without MXCSR, saved registers, upper halves,
memory changed or touched, return) meets `Performs`, in an environment where they are loaded. -/
theorem refused_all : Loaded env prog ∧ ∀ f ∈ faults, ¬ Performs env prog f.1 { a64 := false } field 97 "" := by
  refine ⟨fun i x h => ?_, fun f hf h => ?_⟩
  · have : i < 200 := (List.getElem?_eq_some_iff.1 h).1.trans (by decide +kernel)
    simp only [env, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), BitVec.ofNat_add]
    exact congrArg (Option.map _) h
  · obtain ⟨a, b⟩ := clauses_broken.2 f hf
    obtain ⟨e, he, k⟩ := Option.bind_eq_some_iff.1 a
    exact b (needs he h k)

end NistP.GoSmall.Asm.Refused
