import Witness.Isolated.Routines
/-! # Programs that break one clause of the statements on the stack -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Handlers
open Isa Isa.Sym Real Edge Executions Isolated.Routines
open Isa.Core
open Isa.X86 hiding rsp rax
open Isa.Witness (wordOf_is residue_lt)
open PQ.Claims (upTo upTo_steps pick)
open Stack hiding arm intel ev

/-! ## Runs under handlers -/

section
variable {env : Env} {σ : (Nat → Mem) → State → Mem} {A B C : State → State → Event → Prop}
  {ν : (Nat → Loc → W) → Nat → Loc → W} {η : (Nat → Mem) → Nat → Mem}

/-- A run with the given trace, in which `σ` gives the memory before each step, `ok` holds of each step, and `ν` and `η` give the values for the next steps. -/
def walk (env : Env) (σ : (Nat → Mem) → State → Mem) (ok : State → State → Event → Bool)
    (ν : (Nat → Loc → W) → Nat → Loc → W) (η : (Nat → Mem) → Nat → Mem) :
    List Event → (Nat → Loc → W) → (Nat → Mem) → State → Option State
  | [], _, _, s => some s
  | e :: tr, u, h, s => (step env (u 0) { s with mem := σ h s }).bind fun x =>
    if same x.2 e ∧ ok s x.1 e then walk env σ ok ν η tr (ν u) (η h) x.1 else none

theorem walk_sound {ok} {I : (Nat → Loc → W) → (Nat → Mem) → State → State → List Event → Prop} {area : List W} (done : ∀ {u h s}, I u h s s [])
    (next : ∀ {u h s s1 e s' tr}, step env (u 0) { s with mem := σ h s } = some (s1, e) → ok s s1 e = true →
      I (ν u) (η h) s1 s' tr → I u h s s' (e :: tr)) (kept : ∀ h s a, a ∉ area → σ h s a = s.mem a) :
    ∀ {tr u h s t}, walk env σ ok ν η tr u h s = some t → I u h s t tr ∧ (∀ l, l ∉ tr.flatMap (written env) → t.reg l = s.reg l) ∧
      ∀ a, a ∉ area ++ tr.flatMap stored → t.mem a = s.mem a
  | [], _, _, _, _, k => by cases k; exact ⟨done, fun _ _ => rfl, fun _ _ => rfl⟩
  | e :: tr, _, _, _, _, k => by
    simp only [walk, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at k
    obtain ⟨⟨s1, _⟩, a, ⟨q, b⟩, c⟩ := k
    cases same_eq q
    obtain ⟨i, r, m⟩ := walk_sound (I := I) done next kept c
    simp only [List.flatMap_cons, List.mem_append, not_or] at m ⊢
    exact ⟨next a b i, fun l k => (r l k.2).trans ((step_other a).1 l k.1),
      fun x k => (m x ⟨k.1, k.2.2⟩).trans (((step_other a).2 x k.2.1).trans (kept _ _ x k.1))⟩

/-- The rules are read from the constructors of `I`. -/
@[reducible] def interrupted {I : (Nat → Loc → W) → (Nat → Mem) → State → State → List Event → Prop} (area : List W) (done : ∀ {u h s}, I u h s s [])
    (next : ∀ {u h s s1 e s' tr}, step env (u 0) { s with mem := σ h s } = some (s1, e) → A s s1 e → B s s1 e → C s s1 e →
      I (ν u) (η h) s1 s' tr → I u h s s' (e :: tr)) (kept : ∀ h s a, a ∉ area → σ h s a = s.mem a)
    [∀ s s1 e, Decidable (A s s1 e)] [∀ s s1 e, Decidable (B s s1 e)] [∀ s s1 e, Decidable (C s s1 e)]
    {u h s tr} {φ : State → Prop} [a : ∀ r : Later s, Shown (φ r.state)] : Shown (∃ t, I u h s t tr ∧ φ t) :=
  match k : walk env σ (fun s s1 e => A s s1 e ∧ B s s1 e ∧ C s s1 e) ν η tr u h s with
  | none => .never
  | some t =>
    have w := walk_sound (I := I) done (fun x y z => let ⟨a, b, c⟩ := of_decide_eq_true y; next x a b c z) kept k
    @Shown.of _ _ (a ⟨t, _, _, w.2.1, w.2.2⟩) fun z => ⟨t, w.1, z⟩
end

def area (g : Sig) (top : W) : List W := (List.range (g.stack + 1)).map (top - .ofNat 64 ·)

theorem not_exposed {g : Sig} {top s a} (h : a ∉ area g top) : ¬g.exposed top s a = true := fun k => h <| by
  simp only [Sig.exposed, Bool.and_eq_true, decide_eq_true_eq] at k
  exact List.mem_map.2 ⟨(top - a).toNat, List.mem_range.2 (by omega), by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩

instance {env g fixed top u h s tr} {φ : State → Prop} [∀ r : Later s, Shown (φ r.state)] : Shown (∃ t, Interrupted env g fixed top u h s t tr ∧ φ t) :=
  interrupted (area g top) .done (@Interrupted.step env g fixed top) fun _ _ _ m => ite_eq_right (not_exposed m)

/-- For all handlers: the test is evaluated on a handler for which the property fails, if there is one. The kernel cannot unfold it,
so the evaluation ends only if it does not look at what the handler writes. -/
noncomputable instance {φ : State → List Event → (Nat → Mem) → Prop} [a : ∀ h, Shown (∀ s t, φ s t h)] : Shown (∀ s t h, φ s t h) :=
  (a (Classical.epsilon fun h => ¬∀ s t, φ s t h)).of fun k s t h =>
    Classical.byContradiction fun n => Classical.epsilon_spec (p := fun h => ¬∀ s t, φ s t h) ⟨h, fun z => n (z s t)⟩ k

/-- If one handler suffices: it writes what the run leaves in memory. -/
noncomputable instance {env g fixed u s} : Shown (Undisturbed env g fixed u s) :=
  have : Tries (Nat → Mem) := ⟨((List.range 40).reverse.findSome? (run env · u s)).toList.map fun r _ => r.1.mem⟩
  by delta Undisturbed; dsimp only; infer_instance

instance {β : Nat → W} {n} : Denied (∀ b, (β b).toNat < n) := .among [0, 1]

abbrev Calm (a64 : Bool) (l : List Instr) : Prop := Undisturbed (load l) (sig a64) (modes a64) (fun _ _ => 0) (first a64)

/-! ## Restricted statements -/

open PQ.Claims in
/-- `FramedRoutine` on a call with the inputs 5, 7 and 0. -/
abbrev RoutineAt (p : Program) (f : String) (μ : Meaning) : Prop := FramedRoutine p μ.sig.a64 f on
  [[μ, (p.labels.lookup f).getD 0, env p f μ.sig, β p f μ.sig, call μ.sig [5, 7, 0], start p f μ.sig (call μ.sig [5, 7, 0]), fun _ _ => 0, 2 ^ 51]]

open Edge.Claims in
/-- `FramedEdge` on a call with the inputs `x`. -/
abbrev EdgeAt (p : Program) (a64 : Bool) (f : String) (ins : List Loc) (post : List (Loc × Val)) (P : List W → Prop) (F : List W → List W) (x : List W) : Prop := FramedEdge p a64 f on
  [[ins, post, P, F, (p.labels.lookup f).getD 0, envOf p (terms p f a64 ins post), bases p (terms p f a64 ins post), x, start p (terms p f a64 ins post) x,
    fun _ _ => 0, 2 ^ 51]]

open Edge.Claims in
/-- `FramedCopy` on a call that copies 40 bytes upwards. -/
abbrev CopyAt (p : Program) (a64 : Bool) (f : String) (s := copy p f a64 8232 0) : Prop :=
  FramedCopy p a64 f on [[envOf p none', s, fun _ _ => 0, 40, (p.labels.lookup f).getD 0, 2 ^ 51]]

open Edge.Claims in
theorem CopyAt.of {p a64 f} (h : FramedCopy p a64 f) : CopyAt p a64 f :=
  restrict h on [[envOf p none', copy p f a64 8232 0, fun _ _ => 0, 40, (p.labels.lookup f).getD 0, 2 ^ 51]]

def holder : Sig := { sig true with params := [.scratch 16] }
def storer : List Instr := [Stack.arm (.st 8 1 (.off 32 (-16)))]
def placed (β : Nat → W) : State :=
  { first true with reg r := if r = holder.sp then β 0 + 512 else if r = holder.arg 0 then β 1 else (first true).reg r }

/-- `Framed` on a call of a store below the stack pointer, with the stack area at `β 0` and a buffer of 16 bytes at `β 1`. -/
abbrev PlacedAt (β : Nat → W) (page : Nat) : Prop := Framed ⟨storer, [], []⟩ (holder.contract 0 0) (fun _ => True) holder (modes true) on
  [[load storer, β, List.replicate 19 7 ++ [100], placed β, fun _ _ => 0, page]]

macro_rules | `(tactic| deny) => `(tactic| (delta CopyAt; dsimp only; shown))

/-! ## Short programs -/

theorem waits : ¬Calm true [lower 16, Stack.arm (.st 8 1 (.off 32 0)), raise 16, lower 16, Stack.arm (.ld 8 false true 2 (.off 32 0))] :=
  disturbed (by decide +kernel)
theorem descends : ¬Calm true [lower 528, Stack.arm .nop] := disturbed (by decide +kernel)
theorem stores_below : ¬Calm true [Stack.arm (.st 8 1 (.off 32 (-16)))] := disturbed (by decide +kernel)
/-- The first byte lies below the stack area. -/
theorem straddles : ¬Calm true [Stack.arm (.st 8 1 (.off 32 (-516)))] := disturbed (by decide +kernel)
theorem toggles : ¬Calm true [Stack.arm (.msrImm .dit 0), Stack.arm (.msrImm .dit 1)] := disturbed (by decide +kernel)
theorem jumped : ¬Calm false [Stack.intel .sub [.r 4 64, .imm 256], Stack.intel .mov [stack 0, .r 1 64], Stack.intel .add [.r 4 64, .imm 256],
    Stack.intel .sub [.r 4 64, .imm 256], Stack.intel .ret []] := PQ.Claims.jumped

/-! ## Routines -/

open PQ.Claims in
theorem not_framed {p f} {μ : Meaning} (acts : Acts p f μ) (h : (μ.sig.wordwise && broken p f μ.sig [5, 7, 0]) = true)
    (pre : μ.pre (strings μ.sig [5, 7, 0]) := by trivial) : ¬RoutineAt p f μ := fun k => by
  simp only [broken, finds, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, List.all_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at h
  obtain ⟨w, ⟨l, low⟩, r, e, away, no⟩ := h
  rw [ending] at e
  split at e <;> rename_i v
  · simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff] at v
    obtain ⟨⟨⟨⟨⟨⟨d, hc⟩, -⟩, a⟩, b⟩, c⟩, P⟩ := v
    obtain ⟨t, I, -⟩ := k rfl w acts (by cases e : p.labels.lookup f <;> simp_all) (Edge.Claims.loaded hc) ⟨by simp [d], a, b, c⟩
      (fun b => by have := residue_lt p.data.length (Claims.contract p f μ.sig).aligns b; rw [β, bases, BitVec.toNat_ofNat]; split <;> omega) (Spare.above low)
      ⟨rfl, fun j _ k => by simp [d] at k, fun q m => by
        have := P q m
        obtain ⟨_ | _, v⟩ := q
        · rw [Place.Is, eq_of_beq this]; exact wordOf_is ..
        · exact ⟨_, wordOf_is .., of_decide_eq_true this⟩⟩ pre r.1 r.2 (fun _ _ => 1) (upTo_steps e) away
    cases no.symm.trans (trial_of I)
  · cases e

theorem below : ¬RoutineAt PQ.Claims.arm "pick_below" (pick true 16) := not_framed PQ.Claims.below.acts (by decide +kernel)
theorem restores : ¬RoutineAt PQ.Claims.X86.code "pick_restores" (pick false 8) := not_framed PQ.Claims.X86.restores.acts (by decide +kernel)

/-- The program with the label `new` in the place of `old`. -/
def named (p : Program) (old new : String) : Program := { p with labels := (p.labels.lookup old).toList.map (new, ·) }

theorem acts_named {p old new μ} (h : Acts p old μ) : Acts (named p old new) new μ :=
  let ⟨e, l, h⟩ := h
  ⟨e, by simp [named, l], fun env ld => let ⟨T, h⟩ := h env ld; ⟨T, fun β x s u L lo pre ok =>
    let ⟨s', y, run, post, k⟩ := h β x s u ⟨L.1, L.2, L.3, L.4⟩ lo ⟨pre.1, pre.2, pre.3⟩ ok
    ⟨s', y, run, ⟨post.1, post.2, post.3, post.4⟩, k⟩⟩⟩

theorem not_placed {β : Nat → W} {page} (low : ∀ b, (β b).toNat < 2 ^ 64 - 2 ^ 32)
    (h : let c := holder.contract 0 0
      let all := c.all ⟨storer, [], []⟩
      (∀ r ∈ all, (β r.base).toNat + r.hi ≤ 2 ^ 64) ∧ (∀ a ∈ c.aligns, (β a.1).toNat % a.2.1 = a.2.2) ∧
      (∀ r ∈ all, ∀ r' ∈ all, r.w = true → r.base ≠ r'.base →
        (β r.base).toNat + r.hi ≤ (β r'.base).toNat + r'.lo ∨ (β r'.base).toNat + r'.hi ≤ (β r.base).toNat + r.lo) ∧
      Spare page (all.map fun r => (β r.base, r.hi)) ∧ c.pre.all fun
        | (.reg l, v) => (placed β).reg l == Isa.Witness.wordOf (load storer) β (List.replicate 19 7 ++ [100]) v
        | _ => false)
    (no : ¬Undisturbed (load storer) holder (modes true) (fun _ _ => 0) (placed β)) : ¬PlacedAt β page := fun k => by
  obtain ⟨a, b, c, free, P⟩ := h
  have ld : Loaded (load storer) ⟨storer, [], []⟩ := fun i ins hi => by
    rcases i with _ | i <;> simp [storer] at hi
    subst hi; rfl
  have L : Layout (load storer) ⟨storer, [], []⟩ (holder.contract 0 0) β := ⟨fun _ _ k => by simp at k, a, b, c⟩
  have pre : (holder.contract 0 0).Pre (load storer) ⟨storer, [], []⟩ β (List.replicate 19 7 ++ [100]) (placed β) :=
    ⟨rfl, fun _ _ k => by simp at k, fun q m => by
      have := List.all_eq_true.1 P q m
      obtain ⟨_ | _, v⟩ := q
      · rw [Place.Is, eq_of_beq this]; exact wordOf_is ..
      · exact absurd this Bool.false_ne_true⟩
  exact no (k ld L low free pre trivial)

/-- The buffer has a tag in the top byte of its address, which AArch64 can ignore. -/
theorem tagged : ¬PlacedAt (fun b => if b = 1 then 0xb400007000001000 else 3584) 1 :=
  not_placed (fun _ => by split <;> decide) (by decide +kernel) (Edge.Claims.disturbed (by decide +kernel))
/-- No page above the stack is spare. -/
theorem highest : ¬PlacedAt (fun b => if b = 1 then 4096 else 0xfffffffefffffff0) 0 :=
  not_placed (fun _ => by split <;> decide) (by decide +kernel) (Edge.Claims.disturbed (by decide +kernel))
/-- No page below the buffer is spare. -/
theorem lowest : ¬PlacedAt (fun b => if b = 1 then 0 else 1024) (2 ^ 52 - 2 ^ 20 - 1) :=
  not_placed (fun _ => by split <;> decide) (by decide +kernel) (Edge.Claims.disturbed (by decide +kernel))

/-- The wipe and copy routines are among the routines. -/
theorem wipe : ¬(routineName "fastpq_edge_wipe_neon" →
    RoutineAt (named PQ.Claims.arm "pick_below" "fastpq_edge_wipe_neon") "fastpq_edge_wipe_neon" (pick true 16)) :=
  fun k => not_framed (acts_named PQ.Claims.below.acts) (by decide +kernel) trivial (k (by decide +kernel))
theorem copier : ¬(routineName "fastpq_edge_copy_avx2" →
    RoutineAt (named PQ.Claims.intel "pick_far" "fastpq_edge_copy_avx2") "fastpq_edge_copy_avx2" (pick false)) :=
  fun k => not_framed (acts_named PQ.Claims.far.acts) (by decide +kernel) trivial (k (by decide +kernel))

theorem strangers : ∀ f ∈ "memcpy" :: "fastpq_keccak_rounds_apple" :: Api.enters ++ Api.leaves,
    ¬(CallsRoutines [⟨[], [], [(f, 0)]⟩] (Frames.one (.call (.fn f) .nil)) on [[("fastpq_f_t", ⟨1, 2, .call (.fn f) .nil⟩), f]]) := by decide +kernel
theorem unlabelled : let f := "fastpq_mlkem768_keygen"
    ¬(CallsRoutines [⟨[], [], [("fastpq_edge_wipe_avx2", 0)]⟩] (Frames.one (.call (.fn f) .nil)) on [[("fastpq_f_t", ⟨1, 2, .call (.fn f) .nil⟩), f]]) := by
  decide +kernel

/-! ## Entry and copy code -/

open Edge.Claims

theorem not_edge {p a64 f ins post P F x} (leaf : Leaf p f a64 ins post P F) (pre : P x) (h : ((p.labels.lookup f).isSome &&
      valid p (terms p f a64 ins post) x && !ins.contains (Sig.sp { a64, params := [] })) = true)
    (no : ¬Undisturbed (envOf p (terms p f a64 ins post)) { a64, params := [], stack := if a64 then 0 else 8 } (if a64 then [A64.xLoc 18] else [])
      (fun _ _ => 0) (start p (terms p f a64 ins post) x)) : ¬EdgeAt p a64 f ins post P F x := fun k => by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨a, b, low, d⟩ := valid_ok h.1.2
  refine no (k h.2 leaf (by cases e : p.labels.lookup f <;> simp_all) a b (fun b => ?_) (Spare.above low) d pre)
  have := residue_lt p.data.length (terms p f a64 ins post).aligns b
  rw [bases, BitVec.toNat_ofNat]; split <;> omega

theorem enter_far : ¬EdgeAt intel false "enter_far" [Loc.mxcsr] ((rax, .out 0) :: (Loc.mxcsr, .c 0x1fbf) :: flags) (fun _ => True)
    (fun x => [(x.getD 0 0).ext 0 16]) [0x1f80, back] := not_edge far.leaf trivial (by decide +kernel) (Edge.Claims.disturbed (by decide +kernel))

theorem enter_lends : ¬EdgeAt arm true "enter_lends" [A64.xLoc 18] [(A64.ret, .any), (A64.xLoc 18, .out 0)] (fun _ => True) (fun x => [x.getD 0 0])
    [5, back] := not_edge lends.leaf trivial (by decide +kernel) (Edge.Claims.disturbed (by decide +kernel))

steps cl faulty64 "copy_lends" 14

theorem lends.parts {env} (hl : Loaded env faulty64) : Parts env true cl.at (cl.at + 7) (cl.at + 12)
    (fun t f n i V s => s.reg 39 = off t (32 * i) ∧ s.reg 47 = off f (32 * i) ∧ s.reg 55 = BitVec.ofNat 64 (n - 32 * i) ∧
      s.reg 63 = off t n ∧ [s.reg 32, s.reg 33, s.reg 40, s.reg 41] = V)
    (fun t n V s => s.reg 63 = off t n ∧ [s.reg 32, s.reg 33, s.reg 40, s.reg 41] = V)
    (fun f n => [ev env cl.at, ev env (cl.at + 1), ev env (cl.at + 2), ev env (cl.at + 3), ev env (cl.at + 4),
      ev env (cl.at + 5) (off f (n - 32)) 32, ev env (cl.at + 6)])
    (fun t f i => [ev env (cl.at + 7) (off f (32 * i)) 32, ev env (cl.at + 8), ev env (cl.at + 9) (off t (32 * i)) 32 true,
      ev env (cl.at + 10), ev env (cl.at + 11)])
    (fun t n _ => [ev env (cl.at + 12) (off t (n - 32)) 32 true, ev env (cl.at + 13)]) { a64 := true, params := [], mx := false } where
  head s u t f n r a0 a1 a2 h := by
    have a0 : s.reg 39 = t := a0
    have a1 : s.reg 47 = f := a1
    have a2 : s.reg 55 = _ := a2
    have e' : f + BitVec.ofNat 64 n + 18446744073709551584#64 = f + BitVec.ofNat 64 (n - 32) := by rw [← tail_at h]; bv_omega
    go cl hl r 0 1 2 3 4 5 6
  body s u t f n i V r a h lt := by
    obtain ⟨a0, a1, a2, a3, rfl⟩ := a
    have e : ∀ a : W, a + BitVec.ofNat 64 (32 * i) + 32#64 = a + BitVec.ofNat 64 (32 * (i + 1)) := fun a => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have e' : BitVec.ofNat 64 (n - 32 * i) - 32#64 = BitVec.ofNat 64 (n - 32 * (i + 1)) := tail_at (by omega)
    go cl hl r 7 8 9 10 11
    have z : BitVec.ofNat 64 (n - 32 * (i + 1)) - 32#64 = 0#64 ↔ n - 32 * (i + 1) = 32 := by bv_omega
    simp only [z]
    split
    · rw [decide_eq_false (p := _ < 32) (by omega), decide_eq_false (p := _ = 32) (by omega)]; exact fun c => absurd c (by decide)
    · by_cases c : n - 32 * (i + 1) = 32
      · rw [c]; exact fun c => absurd (by decide) c
      · rw [decide_eq_true (p := _ < 32) (by omega), decide_eq_false c]; exact fun c => absurd (by decide) c
  tail s u t n m a sp r e hs h := by
    obtain ⟨a0, a2⟩ := e
    have hs : s.reg 285 = sp := hs
    have e' : t + BitVec.ofNat 64 n + 18446744073709551584#64 = t + BitVec.ofNat 64 (n - 32) := by rw [← tail_at h]; bv_omega
    go cl hl r 12 13
  headSafe := by simp [ev]
  bodySafe := by simp [ev]
  tailSafe := by simp [ev]

macro "uncopied " parts:term : term => `(fun k => Edge.Claims.disturbed (by decide +kernel)
  (k (copies (by decide +kernel) fun _ hl => ⟨_, _, _, _, _, _, _, $parts hl⟩) (by decide +kernel) (loaded (by decide +kernel)) (by decide +kernel) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))

/-- Both routines satisfy `Copies`. -/
theorem copy_far : ¬CopyAt intel false "copy_far" := uncopied far.parts
theorem copy_lends : ¬CopyAt faulty64 true "copy_lends" := uncopied lends.parts
/-- Both buffers have tags, and the stack lies at the end of the address space. -/
theorem copy_tagged : let (s, g) := (copy faulty64 "copy_lends" true 0xb400007000001000 0, sig true)
    ¬CopyAt faulty64 true "copy_lends" { s with reg l := if l = g.arg 1 then 0xff00007000002000 else if l = g.sp then -16 else s.reg l } :=
  uncopied lends.parts
theorem lends.uncopied : ¬FramedCopy faulty64 true "copy_lends" := fun k => copy_lends (.of k)

/-- The search accepts a frame, and a value in the red zone. -/
theorem calm_twins : Calm true [lower 16, Stack.arm (.st 8 1 (.off 32 0)), Stack.arm (.ld 8 false true 2 (.off 32 0)), raise 16, Stack.arm .ret] ∧
    Calm false [Stack.intel .mov [stack (-128), .r 1 64], Stack.intel .mov [.r 2 64, stack (-128)], Stack.intel .ret []] := by shown

end PQ.Isolated.Handlers
