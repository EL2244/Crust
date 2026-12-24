import Witness.Isolated.Programs
import Witness.Isolated.Executions
import Witness.Claims.Edges
/-! # Entry, exit and copy routines that break one clause of their statement -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Routines
open Isa Isa.Sym Real Code Edge Edge.Claims Executions
open Isa.Core
open Isa.X86 hiding rsp rax
open PQ.Claims (upTo upTo_eq)

/-! ## Entry and exit code -/

section
variable (p : Program) (name : String) (a64 : Bool) (ins : List Loc) (post : List (Loc × Val))

def terms : Contract := contract a64 ins post p.data.length ((p.labels.lookup name).getD 0)

/-- `Leaf` on two calls with the inputs `x`, in which the other registers hold 2 and `w`. -/
def LeafAt (P : List W → Prop) (f : List W → List W) (x : List W) (w : W) : Prop := Leaf p name a64 ins post P f on
  [[envOf p (terms p name a64 ins post), bases p (terms p name a64 ins post), x ++ [back], start p (terms p name a64 ins post) (x ++ [back]) 2, fun _ _ => 0],
   [envOf p (terms p name a64 ins post), bases p (terms p name a64 ins post), x ++ [back], start p (terms p name a64 ins post) (x ++ [back]) w, fun _ _ => 0]]

variable {p name a64 ins post} {P : List W → Prop} {f : List W → List W}

theorem LeafAt.of {x w} (h : Leaf p name a64 ins post P f) : LeafAt p name a64 ins post P f x w := restrict h on
  [[envOf p (terms p name a64 ins post), bases p (terms p name a64 ins post), x ++ [back], start p (terms p name a64 ins post) (x ++ [back]) 2, fun _ _ => 0],
   [envOf p (terms p name a64 ins post), bases p (terms p name a64 ins post), x ++ [back], start p (terms p name a64 ins post) (x ++ [back]) w, fun _ _ => 0]]

instance {x w} [Denied (P (x ++ [back]))] : Shown (LeafAt p name a64 ins post P f x w) :=
  let c := terms p name a64 ins post
  have : Tries ((Nat → W) → List W → List Event) := ⟨[fun _ _ => trace (envOf p c) (start p c (x ++ [back]))]⟩
  by delta LeafAt; infer_instance

theorem not_at {x w} (pre : P (x ++ [back])) (h : misses p name a64 ins post x (f (x ++ [back])) = true) :
    ¬LeafAt p name a64 ins post P f x w := fun ⟨entry, he, k⟩ => by
  obtain ⟨v, no⟩ := missed he h
  obtain ⟨a, b, -, d⟩ := valid_ok v
  obtain rfl : entry = (p.labels.lookup name).getD 0 := by rw [he]; rfl
  obtain ⟨_, k, -⟩ := k a
  obtain ⟨_, run, k, safe⟩ := k b d pre
  exact no _ _ run k safe

/-- The same for a statement that unfolds to `Leaf`, with one call. -/
abbrev At (Q : Prop) (_ : Q = Leaf p name a64 ins post P f) (x : List W) : Prop := LeafAt p name a64 ins post P f x 2
end

/-- As `EntersX86`, where the flags may change. -/
abbrev Enters (name : String) : Prop :=
  LeafAt faulty name false [Loc.mxcsr] ((rax, .out 0) :: (Loc.mxcsr, .c 0x1fbf) :: flags) (fun _ => True) (fun x => [(x.getD 0 0).ext 0 16]) [0x1f80] 2

theorem touches : ¬Enters "enter_touches" := not_at trivial (by decide +kernel)
theorem stays : ¬At (EntersX86 faulty "enter_stays") rfl [0x1f80] := not_at trivial (by decide +kernel)
theorem clobbers : ¬At (EntersX86 intel "enter_clobbers") rfl [0x1f80] := not_at trivial (by decide +kernel)
theorem wanders : ¬At (EntersA64 arm "enter_wanders") rfl [0] := not_at (by decide) (by decide +kernel)
theorem forgets : ¬At (EntersA64 arm "enter_forgets") rfl [1] := not_at (by decide) (by decide +kernel)
theorem masks : ¬At (LeavesX86 faulty "leave_masks" flags) rfl [0x9f80, 1] := not_at (by decide) (by decide +kernel)
theorem carries : ¬At (LeavesX86 faulty "leave_carries" clearedAvx2) rfl [0x1f80, 1] := not_at (by decide) (by decide +kernel)
theorem one_lane : ¬At (LeavesX86 faulty "leave_one" clearedSse2) rfl [0x1f80, 1] := not_at (by decide) (by decide +kernel)
theorem four_lanes : ¬At (LeavesX86 faulty "leave_four" clearedAvx2) rfl [0x1f80, 1] := not_at (by decide) (by decide +kernel)

/-- The program without the instructions that the test selects. -/
def lacking (p : Program) (a64 : Bool) (no : Instr → Bool) : Program := { p with code := p.code.map fun i => if no i then nop a64 else i }

theorem mask_registers : ¬At (LeavesX86 (lacking edge_x86 false (·.mn == .v .kxorq)) "fastpq_edge_leave_avx512" clearedAvx512) rfl [0x1f80, 1] :=
  not_at (by decide) (by decide +kernel)

/-- The program without instruction `k` after the label. -/
def dropping (p : Program) (a64 : Bool) (name : String) (k : Nat) : Program := without p a64 ((p.labels.lookup name).getD 0 + k)

theorem xmm15 : ¬At (LeavesX86 (dropping edge_x86 false "fastpq_edge_leave_sse2" 21) "fastpq_edge_leave_sse2" clearedSse2) rfl [0x1f80, 1] :=
  not_at (by decide) (by decide +kernel)
theorem zmm31 : ¬At (LeavesX86 (dropping edge_x86 false "fastpq_edge_leave_avx512" 37) "fastpq_edge_leave_avx512" clearedAvx512) rfl [0x1f80, 1] :=
  not_at (by decide) (by decide +kernel)
/-- FPSR, v7 and x17. -/
theorem neon : ∀ k ∈ [1, 10, 43], ¬At (LeavesNeon (dropping edge_a64 true "fastpq_edge_leave_neon" k) "fastpq_edge_leave_neon") rfl [1] :=
  fun k _ => not_at trivial (by revert k; decide +kernel)

theorem idles : ¬At (LeavesNeon (lacking edge_a64 true (·.mn != .a .ret)) "fastpq_edge_leave_neon") rfl [1] := not_at trivial (by decide +kernel)

theorem idles_dit : ¬At (LeavesDit (lacking edge_a64 true (·.mn != .a .ret)) "fastpq_edge_leave_dit") rfl [0, 1] := not_at trivial (by decide +kernel)

/-- The exception flags of MXCSR are not set. -/
theorem no_flags : ¬At (LeavesX86 (dropping edge_x86 false "fastpq_edge_leave_sse2" 1) "fastpq_edge_leave_sse2" clearedSse2) rfl [0x1f80, 1] :=
  not_at (by decide) (by decide +kernel)

theorem tells : ¬LeafAt intel "enter_tells" false [] flags (fun _ => True) (fun _ => []) [] 3 := fun ⟨entry, he, k⟩ => by
  cases (show _ = some ((intel.labels.lookup "enter_tells").getD 0) by decide +kernel).symm.trans he
  let c := terms intel "enter_tells" false [] flags
  have h : (valid intel c [back] 2 && valid intel c [back] 3 && ((envOf intel c).code back).isNone &&
      (upTo (envOf intel c) 9 (start intel c [back] 2)).any fun r => (upTo (envOf intel c) 9 (start intel c [back] 3)).any (·.2 != r.2)) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none, bne_iff_ne] at h
  obtain ⟨⟨⟨v, v'⟩, out⟩, r, e, r', e', ne⟩ := h
  obtain ⟨a, b, -, d⟩ := valid_ok v
  obtain ⟨T, k, k'⟩ := k a
  obtain ⟨s, run, post, -⟩ := k b d trivial
  obtain ⟨s', run', post', -⟩ := k' b (valid_ok v').2.2.2 trivial
  exact ne ((upTo_eq ((show s'.rip = back from post'.rip) ▸ out) run' e').2.trans (upTo_eq ((show s.rip = back from post.rip) ▸ out) run e).2.symm)

/-! ## A routine that returns 0 only if it is loaded at the address 0 -/

def placed : Program := ⟨[{ mn := .a (.adr 0), ops := [.mem { sym := some (.code 0) }] }, { mn := .a .ret }], [], [("here", 0)]⟩

steps pl placed "here" 2

theorem meets {env} (hl : Loaded env placed) (z : env.sym (.code 0) = 0) :
    Meets env placed (contract true [] [(A64.ret, .c 0)] 0 0) (fun _ => []) fun _ => True := by
  refine ⟨fun _ _ => [ev env 0, ev env 1], fun β x s u _ pre _ => ?_⟩
  have link : s.reg A64.link = x.getD 0 0 := pre.places _ (.head _)
  have r : s.rip = env.sym (.code 0) := pre.rip
  obtain ⟨k, s', run, h⟩ : ∃ k s', run env k u s = some (s', [ev env 0, ev env 1]) ∧ s'.rip = s.reg A64.link ∧ s'.reg A64.ret = 0 ∧
      s'.mem = s.mem ∧ ∀ l, l ≠ A64.ret → s'.reg l = s.reg l := by
    have q : A64.ret = 39 := rfl
    go pl hl r 0 1
    exact fun l h k => absurd k h
  refine ⟨s', steps_iff.2 ⟨k, run⟩, ⟨h.1.trans link, ?_, fun l no => h.2.2.2 l ?_, fun a => .inl (by rw [h.2.2.1])⟩, by simp [ev, Event.Safe]⟩
  · simp only [contract, ite_true, List.map, List.cons_append, List.nil_append, List.forall_mem_cons]
    exact ⟨h.2.1, (h.2.2.2 _ (by decide)).trans link, nofun⟩
  · rintro rfl; exact no _ (.head _)

def moved : Env := ⟨fun a => placed.code[(a - 1).toNat]?.map (·, a + 1), fun | .code i => .ofNat 64 i + 1 | .data _ => 0⟩

theorem placed_at_zero : ∃ env, Loaded env placed ∧ Meets env placed (contract true [] [(A64.ret, .c 0)] 0 0) (fun _ => []) fun _ => True :=
  have l := loaded (c := none') (p := placed) (by decide)
  ⟨_, l, meets l rfl⟩

macro_rules | `(tactic| deny) => `(tactic| first | exact fun k => k ⟨0, rfl, placed_at_zero⟩ | fail)

theorem elsewhere : ¬Leaf placed "here" true [] [(A64.ret, .c 0)] (fun _ => True) fun _ => [] := fun ⟨_, he, k⟩ => by
  cases (show placed.labels.lookup "here" = some 0 from rfl).symm.trans he
  obtain ⟨_, k⟩ := k moved fun | 0, _, h | 1, _, h => by cases h; rfl | _ + 2, _, h => by cases h
  obtain ⟨s', run, post, -⟩ := k (fun _ => 0) [9] ⟨fun _ => 9, fun _ => 0, 1⟩ (fun _ _ => 0) ⟨nofun, nofun, nofun, nofun⟩
    ⟨rfl, nofun, fun _ m => by cases List.mem_singleton.1 m; rfl⟩ trivial
  have h : (upTo moved 3 ⟨fun _ => 9, fun _ => 0, 1⟩).any (·.1.reg A64.ret != 0) = true := by decide +kernel
  obtain ⟨r, e, h⟩ := (Option.any_eq_true ..).1 h
  cases (upTo_eq (by rw [show s'.rip = 9 from post.rip]; rfl) run e).1
  exact bne_iff_ne.1 h (post.places _ (.head _))

/-! ## Fences that can be skipped -/

/-- The clause of `fences` on the entry code of x86-64. -/
theorem skips : ∀ n ∈ ["enter_calls", "enter_jne"], ¬(text faulty n).dropWhile (· != .v .ldmxcsr) = [.v .ldmxcsr, .s .mov, .s .lfence] := by
  decide +kernel

/-- The clause of `fences` on the entry code for DIT. The labels are moved past the landing pads. -/
theorem skips64 : ∀ n ∈ ["enter_tbz", "enter_cbz", "enter_bne", "enter_bl"],
    ¬(text { faulty64 with labels := faulty64.labels.map fun e => (e.1, e.2 + 1) } n).drop 2 =
      [.a (.msrImm .dit 1), .a (.barrier .dsb), .a (.barrier .isb)] := by decide +kernel

/-! ## Copies -/

/-- As `copying`, with the modes that the entry code leaves or, with `odd`, with bits in MXCSR, FPCR and DIT that no instruction writes. -/
def copy (p : Program) (name : String) (a64 : Bool) (d : W) (v : BitVec 8) (odd := false) : State :=
  let s := copying p name a64 d v
  { s with reg l := if l = Loc.mxcsr then (if odd then 2 ^ 40 else if a64 then 0 else 0x1fbf)
    else if a64 && l == A64.ditLoc then (if odd then 2 else 1) else s.reg l }

section
variable (p : Program) (name : String) (a64 : Bool) (d : W)

/-- `Copies` on two calls that copy 40 bytes from 8192 to `d`, with different contents of memory. -/
def CopiesAt (odd := false) : Prop := Copies p name a64 on
  [[envOf p none', copy p name a64 d 0 odd, fun _ _ => 0, d, 8192, 4096, 40], [envOf p none', copy p name a64 d 1 odd, fun _ _ => 0, d, 8192, 4096, 40]]

variable {p name a64 d} {odd : Bool}

theorem CopiesAt.of (h : Copies p name a64) : CopiesAt p name a64 d odd := restrict h on
  [[envOf p none', copy p name a64 d 0 odd, fun _ _ => 0, d, 8192, 4096, 40], [envOf p none', copy p name a64 d 1 odd, fun _ _ => 0, d, 8192, 4096, 40]]

instance : Shown (CopiesAt p name a64 d odd) :=
  have : Tries (W → W → Nat → W → List Event) := ⟨[fun _ _ _ _ => trace (envOf p none') (copy p name a64 d 0 odd)]⟩
  by delta CopiesAt; infer_instance

def miscopied (p : Program) (name : String) (a64 : Bool) (d : W) (odd : Bool) : Bool :=
  let g : Sig := { a64, params := [], mx := false }
  let s := copy p name a64 d 0 odd
  p.code.length < 4096 && (upTo (envOf p none') 40 s).any fun r =>
    !(r.1.rip = 4096 ∧ r.1.reg g.sp = (if a64 then 4096 else 4104) ∧ (∀ l ∈ g.saved ++ g.fixed, r.1.reg l = s.reg l) ∧
      (∀ i < 56, let a := d + .ofNat 64 i - 8; r.1.mem a = if (a - d).toNat < 40 then s.mem (8192 + (a - d)) else s.mem a) ∧
      ∀ e ∈ r.2, e.size = 0 ∨ Edge.Within e d 40 ∨ e.isStore = false ∧ (Edge.Within e 8192 40 ∨ a64 = false ∧ Edge.Within e 4096 8)) ||
    (upTo (envOf p none') 40 (copy p name a64 d 1 odd)).any (·.2 != r.2)

theorem not_copied (ht : d ∈ [8160, 8232]) (h : miscopied p name a64 d odd = true) : ¬CopiesAt p name a64 d odd := fun ⟨entry, he, k⟩ => by
  simp only [miscopied, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    bne_iff_ne] at h
  obtain ⟨hc, r, e, h⟩ := h
  obtain ⟨T, k, k'⟩ := k (loaded (by omega))
  have d' : d = 8160 ∨ d = 8232 := by simpa using ht
  have out {a : W} (h : a = 4096) : (envOf p none').code a = none := by rw [h]; simp [envOf]; omega
  obtain ⟨s, run, rip, sp, kept, mem, safe⟩ := k (by simp [copy, copying, he, envOf])
    (by cases a64 <;> cases odd <;> rfl) (by cases a64 <;> cases odd <;> rfl) (by cases a64 <;> cases odd <;> rfl) (by cases a64 <;> cases odd <;> rfl) (by decide)
    (by rcases d' with rfl | rfl <;> decide) (by decide) (by rcases d' with rfl | rfl <;> decide) fun _ => by rcases d' with rfl | rfl <;> decide
  obtain ⟨s', run', rip', -⟩ := k' (by simp [copy, copying, he, envOf])
    (by cases a64 <;> cases odd <;> rfl) (by cases a64 <;> cases odd <;> rfl) (by cases a64 <;> cases odd <;> rfl) (by cases a64 <;> cases odd <;> rfl) (by decide)
    (by rcases d' with rfl | rfl <;> decide) (by decide) (by rcases d' with rfl | rfl <;> decide) fun _ => by rcases d' with rfl | rfl <;> decide
  have rip : s.rip = 4096 := rip.trans (by cases a64 <;> cases odd <;> rfl)
  obtain ⟨rfl, t⟩ := upTo_eq (out rip) run e
  rcases h with h | ⟨r', e', h⟩
  · exact h ⟨rip, sp.trans (by cases a64 <;> cases odd <;> rfl), kept, fun _ _ => mem _, t ▸ safe⟩
  · exact h ((upTo_eq (out (rip'.trans (by cases a64 <;> cases odd <;> rfl))) run' e').2.trans t.symm)
end

theorem copy_branches : ¬CopiesAt intel "copy_branches" false 8232 := not_copied (by decide) (by decide +kernel)
theorem copy_wide : ¬CopiesAt faulty "copy_wide" false 8232 := not_copied (by decide) (by decide +kernel)
theorem copy_early : ¬CopiesAt intel "copy_early" false 8160 := not_copied (by decide) (by decide +kernel)
theorem copy_stays : ¬CopiesAt faulty64 "copy_stays" true 8232 := not_copied (by decide) (by decide +kernel)
theorem copy_slips : ¬CopiesAt arm "copy_slips" true 8232 := not_copied (by decide) (by decide +kernel)
/-- The return address 4096, which it loads, is a valid value of MXCSR. -/
theorem copy_rounds : ¬CopiesAt intel "copy_rounds" false 8232 := not_copied (by decide) (by decide +kernel)
theorem copy_clobbers : ¬CopiesAt intel "copy_clobbers" false 8232 := not_copied (by decide) (by decide +kernel)
theorem copy_peeks : ¬CopiesAt faulty "copy_peeks" false 8232 := not_copied (by decide) (by decide +kernel)
theorem copy_idles : ¬CopiesAt faulty "copy_idles" false 8232 := not_copied (by decide) (by decide +kernel)
theorem copy_touches : ¬CopiesAt faulty "copy_touches" false 8232 := not_copied (by decide) (by decide +kernel)

/-- Routines that change MXCSR, FPCR or DIT and write the saved value back. They copy correctly under the modes of the library, but `Copies`
covers all contents of these locations, which a write cannot restore. -/
theorem switches : (CopiesAt faulty "copy_switches" false 8232 ∧ ¬Copies faulty "copy_switches" false) ∧
    ∀ f ∈ ["copy_rounds", "copy_clears"], CopiesAt faulty64 f true 8232 ∧ ¬Copies faulty64 f true :=
  have a : CopiesAt faulty "copy_switches" false 8232 ∧ ∀ f ∈ ["copy_rounds", "copy_clears"], CopiesAt faulty64 f true 8232 := by shown
  ⟨⟨a.1, fun k => not_copied (d := 8232) (odd := true) (by decide) (by decide +kernel) (.of k)⟩,
   fun f m => ⟨a.2 f m, fun k => not_copied (d := 8232) (odd := true) (by decide) (by clear k; revert f; decide +kernel) (.of k)⟩⟩

/-- That memory outside the destination is kept follows from the clause on accesses, if the stores are those to the destination. -/
theorem kept_outside {env u s s' t} {d : W} {n} (run : Steps env u s s' t) (safe : ∀ e ∈ t, e.size = 0 ∨ Edge.Within e d n ∨ e.isStore = false)
    (a : W) (h : ¬(a - d).toNat < n) : s'.mem a = s.mem a := by
  obtain ⟨_, run⟩ := steps_iff.1 run
  refine (run_other run).2 a fun m => h ?_
  obtain ⟨e, he, m⟩ := List.mem_flatMap.1 m
  unfold stored at m
  split at m
  · obtain ⟨i, lt, rfl⟩ := List.mem_map.1 m
    rw [List.mem_range] at lt
    rcases safe e he with z | w | st
    · omega
    · unfold Edge.Within at w; bv_omega
    · simp_all
  · cases m

/-- The search accepts the library's routines on these calls. -/
theorem twins : At (EntersX86 edge_x86 "fastpq_edge_enter_x86") rfl [0x1f80] ∧ At (LeavesDit edge_a64 "fastpq_edge_leave_dit") rfl [0, 1] ∧
    CopiesAt edge_x86 "fastpq_edge_copy_avx2" false 8160 ∧ CopiesAt edge_a64 "fastpq_edge_copy_neon" true 8232 := by shown

end PQ.Isolated.Routines
