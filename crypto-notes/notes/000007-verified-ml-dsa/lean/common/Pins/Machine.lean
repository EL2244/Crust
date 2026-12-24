import Pins.Probes
import Runs.Run
/-! A way to run the small programs in the kernel. -/
namespace MlDsa.Pins
open Lang Processor Probe
def same : Ev → Ev → Bool
  | .leak a, .leak b | .reveal a, .reveal b => a == b
  | .hash d a n, .hash e b m => d == e && a == b && n == m
  | .reply a x, .reply b y => a == b && x == y
  | .fault, .fault => true
  | _, _ => false
instance : DecidableEq Ev := fun a b => decidable_of_iff (same a b = true) (by cases a <;> cases b <;> simp [same, and_assoc])

/-- k s, with the numbers in s evaluated first. -/
def now {β : Type} : Nat → (Nat → β) → β
  | 0, k => k 0
  | n + 1, k => k (n + 1)
def nowAll {β : Type} : List Nat → (List Nat → β) → β
  | [], k => k []
  | x :: l, k => now x fun x => nowAll l fun l => k (x :: l)
/-- The values of f below n as the digits of one number. -/
def digits {w : Nat} (f : Nat → BitVec w) : Nat → Nat
  | 0 => 0
  | n + 1 => (f n).toNat <<< (w * n) + digits f n
theorem digits_lt {w} (f : Nat → BitVec w) : ∀ n, digits f n < 2 ^ (w * n)
  | 0 => Nat.one_pos
  | n + 1 => by
    have := digits_lt f n
    have := Nat.mul_le_mul_right (2 ^ (w * n)) (Nat.succ_le_of_lt (f n).isLt)
    rw [digits, Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * n))]
    rw [Nat.succ_mul] at this; omega
theorem digits_at {w} (f : Nat → BitVec w) {k} : ∀ {n}, k < n → .ofNat w (digits f n >>> (w * k)) = f k
  | n + 1, h => by
    rw [digits, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    by_cases e : k = n
    · rw [e, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (digits_lt f n)]; simp
    · obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - k - 1, by omega⟩
      rw [← digits_at f (n := k + 1 + j) (k := k) (by omega), Nat.shiftRight_eq_div_pow, Nat.add_assoc, Nat.mul_add, Nat.pow_add,
        Nat.mul_left_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.mul_add, Nat.mul_one, Nat.pow_add]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mul_left_comm, Nat.mul_add_mod]
def nowMem {β : Type} (n : Nat) (f : Isa.Core.Mem) (k : Isa.Core.Mem → β) : β :=
  now (digits (fun a => f (.ofNat 64 a)) n) fun m => k fun a => if a.toNat < n then .ofNat 8 (m >>> (8 * a.toNat)) else f a
def nowState {β : Type} (n : Nat) (s : State) (k : State → β) : β :=
  nowMem n s.mem fun m => now s.rip.toNat fun ip => k ⟨s.reg, m, .ofNat 64 ip⟩
def nowCall {β : Type} : Call → (Call → β) → β
  | ⟨T, ⟨b, st, h⟩, ⟨x, y, z, a, sh, bk, r⟩, e, w, hd, l, j, id⟩, k => nowAll b fun b => nowAll l fun l =>
    k ⟨T, ⟨b, st, h⟩, ⟨x, y, z, a, sh, bk, r⟩, e, w, hd, l, j, id⟩
theorem now_eq {β : Type} (n) (k : Nat → β) : now n k = k n := by cases n <;> rfl
theorem nowAll_eq {β : Type} : ∀ l (k : List Nat → β), nowAll l k = k l
  | [], _ => rfl
  | x :: l, k => by rw [nowAll, now_eq, nowAll_eq l]
theorem nowMem_eq {β : Type} (n f) (k : Isa.Core.Mem → β) : nowMem n f k = k f := by
  rw [nowMem, now_eq]; congr; funext a; split
  · next h => rw [digits_at _ h]; simp
  · rfl
theorem nowState_eq {β : Type} (n s) (k : State → β) : nowState n s k = k s := by simp [nowState, nowMem_eq, now_eq]
theorem nowCall_eq {β : Type} (c) (k : Call → β) : nowCall c k = k c := by simp only [nowCall, nowAll_eq]
/-! An instruction, with the registers that it writes evaluated once. -/
section
open Isa (stepM)
open Isa.Core
/-- g with the values of f at the places ls. -/
def patch {β : Type} (f g : Nat → Isa.W) : List Nat → ((Nat → Isa.W) → β) → β
  | [], k => k g
  | l :: ls, k => now (f l).toNat fun v => patch f (fun x => if x = l then .ofNat 64 v else g x) ls k
theorem patch_eq {β : Type} {f} {k : (Nat → Isa.W) → β} : ∀ {ls g}, (∀ x, x ∉ ls → f x = g x) → patch f g ls k = k f
  | [], _, h => congrArg k (funext fun x => (h x nofun).symm)
  | l :: ls, g, h => by
    rw [patch, now_eq]
    refine patch_eq fun x m => ?_
    split
    · next e => simp [e]
    · next e => exact h x (by simp [e, m])
theorem setAll_other {x} : ∀ {l : List (Loc × Isa.W)} {g}, x ∉ l.map (·.1) → setAll g l x = g x
  | [], _, _ => rfl
  | (a, v) :: l, g, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [setAll, setAll_other h.2, if_neg h.1]
def writes (μ : Micro) : List Nat := μ.sets.map (·.1) ++ μ.undef
theorem step_frame {μ : Micro} {y nx u s t e} (h : μ.step y nx u s = some (t, e)) :
    (∀ x, x ∉ writes μ → t.reg x = s.reg x) ∧ (e.isStore = false → t.mem = s.mem) := by
  unfold Micro.step at h
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  refine ⟨fun x m => setAll_other (by simpa [writes, Function.comp_def] using m), ?_⟩
  cases μ.acc
  · exact fun _ => rfl
  · intro z; simp only [Bool.not_eq_false'] at z; simp only [z, if_true]
def instr (z : Nat) (T : Target) (R : Rights) (code : Nat × Nat) (u : Loc → Isa.W) (s : State) : Option (List Nat × State) :=
  ((T.fetch s.mem).code s.rip).bind fun (i, nx) => (sem (i.seenBy Machine.observer)).bind fun μ =>
  (μ.step (T.fetch s.mem).sym nx u s).bind fun (t, e) => nowAll (writes μ) fun ls => patch t.reg s.reg ls fun reg =>
  (if e.isStore then nowMem z t.mem else (· s.mem)) fun mem => now t.rip.toNat fun ip => nowAll (Machine.words e) fun w =>
  now (Machine.shadow i e u s).toNat fun pf =>
  if (Machine.listed i ∧ Machine.plain i (load s.mem s.rip.toNat 4)) ∧ inside [code] s.rip.toNat (nx - s.rip).toNat ∧ R.allow (val s T.sp) (reg T.sp).toNat e ∧
    ∀ l ∈ ls, l < Loc.count → l ∈ T.seen ∨ reg l = s.reg l ∨ l ∈ T.upper ∧ reg l = 0 then some (w, ⟨fun l => if l = Machine.parity then .ofNat 64 pf else reg l, mem, .ofNat 64 ip⟩) else none
theorem instr_eq (z) : Machine.Target.step = instr z := by
  funext T R code u s
  unfold Machine.Target.step instr stepM step Env.seenBy
  dsimp only
  cases (T.fetch s.mem).code s.rip with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    cases sem (x.1.seenBy Machine.observer) with
    | none => rfl
    | some μ =>
      simp only [Option.bind_some]
      cases h : μ.step (T.fetch s.mem).sym x.2 u s with
      | none => rfl
      | some y =>
        obtain ⟨a, b⟩ := step_frame (t := y.1) (e := y.2) h
        have k : T.keeps s y.1 = true ↔ ∀ l ∈ writes μ, l < Loc.count → l ∈ T.seen ∨ y.1.reg l = s.reg l ∨ l ∈ T.upper ∧ y.1.reg l = 0 := by
          rw [Machine.Target.keeps, decide_eq_true_iff]
          exact ⟨fun q l _ => q l, fun q l c => if m : l ∈ writes μ then q l m c else .inr (.inl (a l m))⟩
        have m : ∀ κ : Mem → Option (List Nat × State), (if y.2.isStore then nowMem z y.1.mem else (· s.mem)) κ = κ y.1.mem := fun κ => by
          split
          · exact nowMem_eq ..
          · next n => rw [b (by simpa using n)]
        simp only [Option.bind_some, nowAll_eq, patch_eq a, m, now_eq, k, guard, val, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        split <;> rfl
end
def move (z : Nat) : {x // Call.move = x} := ⟨_, by delta Call.move Call.step; rw [instr_eq z]⟩
def go (c : Call) (O : Oracle) (z : Nat) : Nat → State → Option Events
  | 0, _ => none
  | n + 1, s => if s.rip.toNat = c.P.back then some (c.last s) else match (move z).1 c O s with
    | some ([e], t) => (go c O z n t).map (e :: ·)
    | some (l, t) => nowState z t fun t => (go c O z n t).map (l ++ ·)
    | none => some [.fault]
attribute [local irreducible] nowState in
theorem go_runs {c O z} (n) : ∀ s l, go c O z n s = some l → c.Runs O s l := by
  induction n with
  | zero => nofun
  | succ n ih =>
    intro s l h
    rw [go, ← (move z).2] at h
    split at h
    · next a => cases h; exact .back a
    · next a =>
      split at h
      · next e => obtain ⟨r, x, rfl⟩ := Option.map_eq_some_iff.1 h; exact .step a e (ih _ r x)
      · next e => rw [nowState_eq] at h; obtain ⟨r, x, rfl⟩ := Option.map_eq_some_iff.1 h; exact .step a e (ih _ r x)
      · next e => cases h; exact .stuck a e
instance (r q) : Decidable (apart r q) := by unfold apart; infer_instance
instance (c : Call) (s ins) : Decidable (c.Ready s ins) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩
/-- The bytes y as a number. -/
def number : List Nat → Nat
  | [] => 0
  | x :: y => x % 256 + 256 * number y
theorem number_at : ∀ (y : List Nat) (k : Nat), BitVec.ofNat 8 (number y >>> (8 * k)) = .ofNat 8 (y.getD k 0)
  | [], _ => by simp [number]
  | x :: y, 0 => by apply BitVec.eq_of_toNat_eq; simp [number]
  | x :: y, k + 1 => by
    rw [List.getD_cons_succ, ← number_at y k, number, Nat.mul_succ, Nat.add_comm (8 * k), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 8]
    congr 2; omega
def start : {x // shell = x} := ⟨_, by
  delta shell Machine.splice
  conv => lhs; simp -zeta only [← number_at]⟩
def events (i : Bool) (p : Probe) (b : Bool) : Option Events :=
  nowCall ((p.shell i).call (p.binary i) proc () (ins b)) fun c => now (p.io + 144) fun z => nowState z ((start.1 i p).start () (ins b)) fun s =>
    if c.Ready s (ins b) then go c oracle z 60 s else none
def both (R : List Ev → List Ev → Prop) [DecidableRel R] : Option Events → Option Events → Bool
  | some u, some v => R (u.map outside) (v.map outside)
  | _, _ => false
theorem both_true {R} [DecidableRel R] : ∀ {x y}, both R x y = true → ∃ u v, x = some u ∧ y = some v ∧ R (u.map outside) (v.map outside)
  | some _, some _, h => ⟨_, _, rfl, rfl, of_decide_eq_true h⟩
def test (i : Bool) (R : List Ev → List Ev → Prop) [DecidableRel R] (p : Probe) : Bool := both R (events i p false) (events i p true)
theorem test_true {i R p} [DecidableRel R] (h : test i R p = true) :
    ∃ u v, events i p false = some u ∧ events i p true = some v ∧ R (u.map outside) (v.map outside) := both_true (by rwa [test] at h)
theorem events_run {i p b u} (h : events i p b = some u) : let c := (p.shell i).call (p.binary i) proc () (ins b)
    c.Ready ((p.shell i).start () (ins b)) (ins b) ∧ c.Runs oracle ((p.shell i).start () (ins b)) u := by
  rw [events, nowCall_eq, now_eq, nowState_eq, ← start.2] at h
  split at h
  · next r => exact ⟨r, go_runs _ _ _ h⟩
  · cases h
end MlDsa.Pins
