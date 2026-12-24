import TCB.Observer
import Witness.Isolated.Handlers
/-! # Further clauses on entry, exit and copy code, on calls at chosen addresses and with chosen unspecified values -/
set_option synthInstance.maxSize 100000
set_option maxRecDepth 100000
namespace PQ.Isolated.Leaves
open Isa Isa.Sym Real Code Edge Edge.Claims Executions Isolated.Routines Isolated.Handlers
open Isa.Core
open Isa.X86 hiding rsp rax
open Isa.Witness (wordOf wordOf_is)

x86_program more "x86_64/leaves.S" seen_by PQ.observer
a64_program more64 "aarch64/leaves.S" seen_by PQ.observer

/-! ## Registers, flags and values -/

/-- The instructions from the label to the return. -/
def body (p : Program) (name : String) : List Instr := (p.code.drop ((p.labels.lookup name).getD 0)).takeWhile fun i => i.mn != .s .ret && i.mn != .a .ret

/-- The pieces, one after the other, as the routine `f`. -/
def joining (a64 : Bool) (l : List (List Instr)) : Program := ⟨l.flatten ++ [{ mn := if a64 then .a .ret else .s .ret }], [], [("f", 0)]⟩

def sse2 := body edge_x86 "fastpq_edge_leave_sse2"
def avx512 := body edge_x86 "fastpq_edge_leave_avx512"
def neon := body edge_a64 "fastpq_edge_leave_neon"
def dit := body edge_a64 "fastpq_edge_leave_dit"

theorem reaches : ¬At (EntersX86 intel "enter_reaches") rfl [0x1f80] := not_at trivial (by decide +kernel)
theorem peeks : ¬At (EntersX86 more "enter_peeks") rfl [0x1f80] := not_at trivial (by decide +kernel)
theorem default : ¬At (EntersX86 more "enter_default") rfl [0x1fc0] := not_at trivial (by decide +kernel)
theorem mode_byte : ¬At (EntersX86 more "enter_byte") rfl [0x1f80] := not_at trivial (by decide +kernel)
theorem shifts : ¬At (EntersA64 more64 "enter_shifts") rfl [1] := not_at (by decide) (by decide +kernel)
theorem doubles : ¬At (LeavesDit (joining true [body more64 "piece_doubles", dit]) "f") rfl [2 ^ 24, 1] := not_at trivial (by decide +kernel)
theorem byte_x86 : ¬At (LeavesX86 (joining false [sse2, body more "piece_byte"]) "f" clearedSse2) rfl [0x1f80, 0x101] := not_at (by decide) (by decide +kernel)
theorem byte_dit : ¬At (LeavesDit (joining true [dit, body more64 "piece_byte"]) "f") rfl [0, 0x101] := not_at trivial (by decide +kernel)
theorem byte_neon : ¬At (LeavesNeon (joining true [neon, body more64 "piece_byte"]) "f") rfl [0x101] := not_at trivial (by decide +kernel)
theorem nonzero : ¬At (LeavesX86 (joining false [sse2, body more "piece_nonzero"]) "f" clearedSse2) rfl [0x1f80, 1] := not_at (by decide) (by decide +kernel)
theorem halves : ¬At (LeavesX86 (joining false [body more "piece_halves", avx512.take 22, avx512.drop 38]) "f" clearedAvx512) rfl [0x1f80, 1] := not_at (by decide) (by decide +kernel)
theorem x1 : ¬At (LeavesNeon (joining true [neon.take 27, (neon.drop 28).dropLast, body more64 "piece_compares"]) "f") rfl [1] := not_at trivial (by decide +kernel)
theorem upper : ¬At (LeavesNeon (joining true [body more64 "piece_moves", neon.eraseIdx 3]) "f") rfl [1] := not_at trivial (by decide +kernel)

/-- xmm0, rcx, rdx, rsi, rdi, r8, r9 and r10. -/
theorem general : ∀ k ∈ [6, 22, 23, 24, 25, 26, 27, 28], ¬At (LeavesX86 (joining false [sse2.eraseIdx k]) "f" clearedSse2) rfl [0x1fbf, 1] :=
  fun k _ => not_at (by decide) (by revert k; decide +kernel)
/-- zmm16, k0 and k7. -/
theorem wide : ∀ k ∈ [22, 38, 45], ¬At (LeavesX86 (joining false [avx512.eraseIdx k]) "f" clearedAvx512) rfl [0x1f80, 1] :=
  fun k _ => not_at (by decide) (by revert k; decide +kernel)
/-- v0, v16 and v31. -/
theorem vectors : ∀ k ∈ [3, 11, 26], ¬At (LeavesNeon (joining true [neon.eraseIdx k]) "f") rfl [1] :=
  fun k _ => not_at trivial (by revert k; decide +kernel)
theorem conditions : ∀ n ∈ ["piece_no_z", "piece_no_c", "piece_sets_n", "piece_sets_v"], ¬At (LeavesNeon (joining true [neon, body more64 n]) "f") rfl [1] :=
  fun n _ => not_at trivial (by revert n; decide +kernel)

/-- The clause of `fences` on the entry code for DIT. The label is moved past the landing pad, and the trap that the parser appends is removed. -/
theorem returns : ¬(text { more64 with code := more64.code.dropLast, labels := more64.labels.map fun e => (e.1, e.2 + 1) } "enter_returns").drop 2 =
    [.a (.msrImm .dit 1), .a (.barrier .dsb), .a (.barrier .isb)] := by decide +kernel

/-! ## Runs whose rules are read from the constructors of `Steps` -/

@[reducible] def stepped {env} {ν : (Nat → Loc → W) → Nat → Loc → W} {I : (Nat → Loc → W) → State → State → List Event → Prop} (done : ∀ {u s}, I u s s [])
    (next : ∀ {u s s1 e s' tr}, step env (u 0) s = some (s1, e) → I (ν u) s1 s' tr → I u s s' (e :: tr))
    {u s tr} {φ : State → Prop} [a : ∀ r : Later s, Shown (φ r.state)] : Shown (∃ t, I u s t tr ∧ φ t) :=
  match k : walk env (fun _ s => s.mem) (fun _ _ _ => true) ν id tr u (fun _ _ => 0) s with
  | none => .never
  | some t =>
    have w := walk_sound (I := fun u _ => I u) (area := []) done (fun x _ z => next x z) (fun _ _ _ _ => rfl) k
    @Shown.of _ _ (a ⟨t, _, _, w.2.1, w.2.2⟩) fun z => ⟨t, w.1, z⟩

instance {env u s tr} {φ : State → Prop} [∀ r : Later s, Shown (φ r.state)] : Shown (∃ t, Steps env u s t tr ∧ φ t) := stepped .done (@Steps.step env)

/-! ## Calls with a chosen stack pointer, return address and unspecified values -/

section
variable (p : Program) (name : String) (a64 : Bool) (ins : List Loc) (x : List W)

/-- The state at the call. The last input is the return address. -/
def calling (sp : W) : State :=
  ⟨fun l => if l = Sig.sp { a64, params := [] } then sp else ((ins ++ [A64.link].filter fun _ => a64).zip x |>.lookup l).getD 2,
   fun a => byteOf [x.getLast!] (a - sp).toNat, .ofNat 64 ((p.labels.lookup name).getD 0)⟩

variable (post : List (Loc × Val)) (P : List W → Prop) (f : List W → List W)

/-- `Leaf` on two calls, which return to 4096 and to `back`. -/
def LeafOn (sp back : W) (u : Nat → Loc → W) : Prop := Leaf p name a64 ins post P f on
  [[envOf p none', (fun _ => sp - 8 : Nat → W), x ++ [4096], calling p name a64 ins (x ++ [4096]) sp, u],
   [envOf p none', (fun _ => sp - 8 : Nat → W), x ++ [back], calling p name a64 ins (x ++ [back]) sp, u]]

variable {p name a64 ins x post P f} {sp back : W} {u : Nat → Loc → W}

instance {env c β} : Denied (Layout env p c β) := Denied.of (q := ∀ a ∈ c.aligns, (β a.1).toNat % a.2.1 = a.2.2) (·.align)
instance : Denied (u = fun _ _ => 0) := Denied.of (q := ∀ l ∈ [Loc.sf, Loc.of], u 0 l = 0) fun e _ _ => e ▸ rfl

instance [Denied (P (x ++ [4096]))] [Denied (P (x ++ [back]))] : Shown (LeafOn p name a64 ins x post P f sp back u) :=
  have : Tries ((Nat → W) → List W → List Event) :=
    ⟨[fun _ y => trace (envOf p none') (calling p name a64 ins (x ++ [if y.length ≤ x.length then 4096 else y.getLast!]) sp)]⟩
  by delta LeafOn; infer_instance

def fits (p : Program) (c : Contract) (β : Nat → W) (x : List W) (s : State) : Bool :=
  p.data.isEmpty && p.code.length < 4096 && s.rip = .ofNat 64 c.entry &&
  decide (∀ r ∈ c.all p, (β r.base).toNat + r.hi ≤ 2 ^ 64) && decide (∀ a ∈ c.aligns, (β a.1).toNat % a.2.1 = a.2.2) &&
  decide (∀ r ∈ c.all p, ∀ r' ∈ c.all p, r.base = r'.base) && c.pre.all fun
    | (.reg l, v) => s.reg l == wordOf (envOf p none') β x v
    | (.cell b k, v) => decide (CellIs β (c.all p) s.mem b k (wordOf (envOf p none') β x v))

theorem fits_ok {c β s} (v : fits p c β x s = true) : Loaded (envOf p none') p ∧ Layout (envOf p none') p c β ∧ c.Pre (envOf p none') p β x s := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff] at v
  obtain ⟨⟨⟨⟨⟨⟨d, hc⟩, r⟩, a⟩, b⟩, e⟩, P⟩ := v
  refine ⟨loaded (by omega), ⟨by simp [d], a, b, fun r h r' h' _ n => absurd (e r h r' h') n⟩, r, fun j _ k => by simp [d] at k, fun q m => ?_⟩
  have := P q m
  obtain ⟨_ | _, v⟩ := q
  · rw [Place.Is, eq_of_beq this]; exact wordOf_is ..
  · exact ⟨_, wordOf_is .., of_decide_eq_true this⟩

/-- No run of the first call returns with the registers of `post`, or the two calls return with different traces. -/
theorem not_on {T T'} (pre : P (x ++ [4096]) ∧ P (x ++ [back])) (len : x.length = ins.length)
    (v : (fits p (terms p name a64 ins post) (fun _ => sp - 8) (x ++ [4096]) (calling p name a64 ins (x ++ [4096]) sp) &&
      fits p (terms p name a64 ins post) (fun _ => sp - 8) (x ++ [back]) (calling p name a64 ins (x ++ [back]) sp)) = true)
    (h : ∀ s t, Steps (envOf p none') u (calling p name a64 ins (x ++ [4096]) sp) s t → s.rip = 4096 →
      (∀ e ∈ post, e.2.Is (envOf p none') (fun _ => sp - 8) (x ++ [4096]) (f (x ++ [4096])) (s.reg e.1)) → t = T)
    (h' : ∀ s t, Steps (envOf p none') u (calling p name a64 ins (x ++ [back]) sp) s t → s.rip = back → t = T') (ne : T ≠ T') :
    ¬LeafOn p name a64 ins x post P f sp back u := fun ⟨entry, he, k⟩ => by
  obtain rfl : entry = (p.labels.lookup name).getD 0 := by rw [he]; rfl
  rw [Bool.and_eq_true] at v
  obtain ⟨a, b, c⟩ := fits_ok v.1
  obtain ⟨_, k, k'⟩ := k a
  obtain ⟨s, run, q, -⟩ := k b c pre.1
  obtain ⟨s', run', q', -⟩ := k' b (fits_ok v.2).2.2 pre.2
  have e := h _ _ run (by have := q.rip; cases a64 <;> simpa [contract, Val.Is, ← len] using this) fun e m =>
    q.places (.reg e.1, e.2) (by cases a64 <;> exact List.mem_append_left _ (List.mem_map_of_mem m))
  have e' := h' _ _ run' (by have := q'.rip; cases a64 <;> simpa [contract, Val.Is, ← len] using this)
  refine ne (e.symm.trans (.trans (congrArg _ ?_) e'))
  cases a64 <;> exact List.map_congr_left fun i m => by simp [List.getD, List.getElem?_append_left (len ▸ List.mem_range.1 m)]
end

/-- The trace of the call without unspecified values. -/
abbrev traced (p : Program) (name : String) (a64 : Bool) (ins : List Loc) (x : List W) (sp : W) := trace (envOf p none') (calling p name a64 ins x sp)

/-- The value 1 at `l`. -/
def setting (l : Loc) : Nat → Loc → W := fun _ k => if k = l then 1 else 0

abbrev LeavesOn (Q : Prop) {p name a64 ins post P f} (_ : Q = Leaf p name a64 ins post P f) (x : List W) (sp : W) (u : Nat → Loc → W) : Prop :=
  LeafOn p name a64 ins x post P f sp 4096 u

def counting := [sse2, body more "piece_counts"]

theorem sign : ¬LeavesOn (LeavesX86 (joining false counting) "f" clearedSse2) rfl [0x1f80, 1] 8200 (setting Loc.sf) :=
  not_on (T := []) (T' := traced (joining false counting) "f" false [argReg 0, argReg 1] [0x1f80, 1, 4096] 8200) (by decide) rfl (by decide +kernel) (by shown) (by shown) (by decide +kernel)
theorem overflow : ¬LeavesOn (LeavesX86 (joining false counting) "f" clearedSse2) rfl [0x1f80, 1] 8200 (setting Loc.of) :=
  not_on (T := []) (T' := traced (joining false counting) "f" false [argReg 0, argReg 1] [0x1f80, 1, 4096] 8200) (by decide) rfl (by decide +kernel) (by shown) (by shown) (by decide +kernel)

/-- The return address lies at 24 modulo 32. -/
theorem aligned : ¬LeavesOn (EntersX86 (joining false []) "f") rfl [0x1f80] 8216 fun _ _ => 0 :=
  not_on (T := []) (T' := traced (joining false []) "f" false [Loc.mxcsr] [0x1f80, 4096] 8216) (by decide) rfl (by decide +kernel) (by shown) (by shown) (by decide +kernel)

theorem looks : ¬LeafOn more "enter_looks" false [] [] flags (fun _ => True) (fun _ => []) 8200 4100 fun _ _ => 0 :=
  not_on (T := traced more "enter_looks" false [] [4096] 8200) (T' := traced more "enter_looks" false [] [4100] 8200) (by decide) rfl (by decide +kernel)
    (by shown) (by shown) (by decide +kernel)
theorem looks64 : ¬LeafOn more64 "enter_looks" true [] [] [] (fun _ => True) (fun _ => []) 8192 4100 fun _ _ => 0 :=
  not_on (T := traced more64 "enter_looks" true [] [4096] 8192) (T' := traced more64 "enter_looks" true [] [4100] 8192) (by decide) rfl (by decide +kernel)
    (by shown) (by shown) (by decide +kernel)

/-- SF is set from step 6 on. -/
theorem trusts : ¬LeafOn more "enter_trusts" false [] [] ((rax, .c 0) :: [1, 2, 6].map (·, .any) ++ flags) (fun _ => True) (fun _ => []) 8200 4096
    fun t _ => if t < 6 then 0 else 1 :=
  not_on (T := []) (T' := traced more "enter_trusts" false [] [4096] 8200) (by decide) rfl (by decide +kernel) (by shown) (by shown) (by decide +kernel)

/-! ## Handlers and unspecified values change from step to step -/

open Stack in
/-- Two steps leave the value of the second handler in an exposed byte, and SF as the second step leaves it. -/
theorem second : let l := List.replicate 2 (Stack.intel .lzcnt [.r 1 64, .r 2 64])
    ¬∃ t, Interrupted (load l) (sig false) [] 4096 (fun t _ => .ofNat 64 t) (fun t _ => .ofNat 8 t) (first false) t (trace (load l) (first false)) ∧
      (t.mem 3600 = 0 ∨ t.reg Loc.sf = 0) := fun ⟨t, I, h⟩ => by
  have k := trial_of I
  revert h
  suffices ∀ o : Option State, o = some t → o.all (fun t => t.mem 3600 != 0 && t.reg Loc.sf != 0) = true → _ from this _ k (by decide +kernel)
  rintro _ rfl; simp

/-- The second function of a file calls a library function. -/
theorem later : ¬(CallsRoutines [] ⟨[("f", ⟨0, 0, .unset⟩), ("g", ⟨0, 0, .call (.fn "memcpy") .nil⟩)], []⟩ on [[("g", ⟨0, 0, .call (.fn "memcpy") .nil⟩), "memcpy"]]) := by
  decide +kernel

/-! ## Other load addresses -/

/-- The program at the address 1. -/
def shifted (p : Program) : Env := ⟨fun a => p.code[(a - 1).toNat]?.map (·, a + 1), fun | .code i => .ofNat 64 i + 1 | .data _ => 0⟩

instance : Tries Env := ⟨[faulty, intel, PQ.Claims.arm].map shifted⟩
instance {env p} : Shown (Loaded env p) :=
  Shown.of (p := ∀ e ∈ p.code.zipIdx, env.code (env.sym (.code e.2)) = some (e.1, env.sym (.code (e.2 + 1)))) fun h i x e =>
    h (x, i) (List.mem_zipIdx_iff_getElem?.2 e)
instance {env p β x s} {c : Contract} : Denied (c.Pre env p β x s) := Denied.of (·.rip)

theorem placed : ¬RoutineAt PQ.Claims.arm "pick_below" (PQ.Claims.pick true 16) := below

/-! ## Copies -/

theorem copy_above : ¬CopiesAt more "copy_above" false 8232 := not_copied (by decide) (by decide +kernel)
theorem copy_past : ¬CopiesAt more "copy_past" false 8232 := not_copied (by decide) (by decide +kernel)
theorem copy_overreads : ¬CopiesAt intel "copy_overreads" false 8232 := not_copied (by decide) (by decide +kernel)
theorem copy_reads : ¬CopiesAt more64 "copy_reads" true 8232 := not_copied (by decide) (by decide +kernel)

/-- A call that copies 40 bytes and returns to 4096. The byte at address a is a. -/
def moving (p : Program) (name : String) (d f sp : W) : State :=
  ⟨fun l => if l = argReg 0 then d else if l = argReg 1 then f else if l = argReg 2 then 40 else if l = rsp then sp else 2,
   fun a => if (a - sp).toNat < 8 then byteOf [4096] (a - sp).toNat else a.setWidth 8, .ofNat 64 ((p.labels.lookup name).getD 0)⟩

/-- Destination, source and stack pointer: one of them at the highest address allowed, or two of them as close as allowed. -/
def placings (top sp : W) : List (W × W × W) :=
  [(top, 8192, 4096), (8200, top, 4096), (8232, 8192, sp), (8160, 8192, 4096), (8232, 8192, 4096), (4104, 8192, 4096), (8232, 8192, 8272)]

def IdleOn (a : W × W × W) (u : Nat → Loc → W) : Prop :=
  Copies faulty "copy_idles" false on [[envOf faulty none', moving faulty "copy_idles" a.1 a.2.1 a.2.2, u, a.1, a.2.1, a.2.2, 40]]

instance {a u} : Shown (IdleOn a u) :=
  have : Tries (W → W → Nat → W → List Event) := ⟨[fun _ _ _ _ => []]⟩
  by delta IdleOn; infer_instance

theorem not_idle {a : W × W × W} {u} (h : a.1.toNat + 40 < 2 ^ 64 ∧ a.2.1.toNat + 40 < 2 ^ 64 ∧ (a.1.toNat + 32 ≤ a.2.1.toNat ∨ a.2.1.toNat + 40 ≤ a.1.toNat) ∧
      a.2.2.toNat + 8 ≤ 2 ^ 64 ∧ (a.2.2.toNat + 8 ≤ a.1.toNat ∨ a.1.toNat + 40 ≤ a.2.2.toNat))
    (no : let s := moving faulty "copy_idles" a.1 a.2.1 a.2.2; ∀ s' t, Steps (envOf faulty none') u s s' t → s'.mem a.1 ≠ s.mem a.2.1) : ¬IdleOn a u :=
  fun ⟨entry, he, k⟩ => by
    obtain ⟨_, k⟩ := k (loaded (by decide +kernel))
    obtain ⟨_, run, -, -, -, mem, -⟩ := k (by simp [moving, he, envOf]) rfl rfl rfl rfl (by decide) h.1 h.2.1 h.2.2.1 fun _ => h.2.2.2
    exact no _ _ run (by simpa using mem a.1)

theorem idles : ∀ a ∈ placings (-41) (-8), ¬IdleOn a fun _ _ => 0 := by
  simp only [placings, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros <;> exact not_idle (by decide) (by shown)

abbrev FarOn (a : W × W × W) : Prop := FramedCopy intel false "copy_far" on
  [[envOf intel none', moving intel "copy_far" a.1 a.2.1 a.2.2, fun _ _ => 0, 40, (intel.labels.lookup "copy_far").getD 0, 2 ^ 51]]

macro_rules | `(tactic| deny) => `(tactic| (delta FarOn; dsimp only; shown))

theorem far : ∀ a ∈ placings (-41) (-8), ¬FarOn a := by
  simp only [placings, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros <;> exact uncopied far.parts

/-- The search accepts the library's routines, joined from one piece, on such calls. -/
theorem twins : LeavesOn (LeavesX86 (joining false [avx512]) "f" clearedAvx512) rfl [0x1f80, 0x101] 8216 (setting Loc.sf) ∧
    LeavesOn (LeavesDit (joining true [dit]) "f") rfl [2 ^ 24, 0x101] 8192 (setting Loc.sf) ∧
    LeafOn edge_x86 "fastpq_edge_enter_x86" false [Loc.mxcsr] [0x1f80] [(rax, .any), (Loc.mxcsr, .c 0x1fbf)] (fun _ => True) (fun _ => []) 8200 4100
      fun _ _ => 0 := by shown

end PQ.Isolated.Leaves
