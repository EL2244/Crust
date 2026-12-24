import Proof.Common.MemFrame
import Spec.Call

/-!
# What a caller knows of a call

A call and its return, written out with the numbers of the locations for both processors, and
tactics for the files that derive them from the claims.
-/

namespace FrodoAsm.Witness.Caller

open Isa Isa.Core

abbrev Region := BitVec 64 × Nat

/-- The `k` bytes at `a`. -/
abbrev B (m : Memory) (a : BitVec 64) (k : Nat) : List (BitVec 8) := m.bytes a k

abbrev N (k : Nat) : BitVec 64 := BitVec.ofNat 64 k

/-- A processor as its callers use it. The return address is in `link`, or else at the stack
pointer. -/
structure Cpu where
  fetch : Mem → Env
  align : Nat
  stack : Nat
  sp : Loc
  args : List Loc
  link : Option Loc
  pop : BitVec 64
  kept : List Loc

/-- `rbx`, `rbp`, `r12` to `r15`, MXCSR and the masks are kept. -/
def x86 : Cpu where
  fetch := Isa.X86.fetch
  align := 1
  stack := 1
  sp := 4
  args := [7, 6, 2, 1, 8, 9]
  link := none
  pop := 8
  kept := [3, 5, 12, 13, 14, 15, 20] ++ List.range' 24 8

/-- `x18` to `x30`, `d8` to `d15`, the predicates, FPCR, DIT and FPSR are kept. -/
def arm : Cpu where
  fetch := Isa.A64.fetch
  align := 4
  stack := 16
  sp := 285
  args := List.range' 39 8 8
  link := some 279
  pop := 0
  kept := List.range' 183 13 8 ++ List.range' 96 8 8 ++ List.range' 36 16 8 ++ [20, 286, 287]

theorem watched_covers_trap_kinds :
    [.prefetch, .bitMask, .accessMask, .predicate, .stringStore, .division, .urshr, .fmov,
    .shiftCount, .pushed, .branch] ⊆ watched := by decide

/-- A call of `mc`. -/
structure Call (p : Cpu) (mc : List (BitVec 8)) (args : List (BitVec 64)) (pc sp ra : BitVec 64)
    (s : State) : Prop where
  code : B s.mem pc mc.length = mc
  place : pc.toNat % p.align = 0 ∧ sp.toNat % p.stack = 0
  entry : s.rip = pc
  stack : s.reg p.sp = sp
  link : p.link.elim (load64 sp s.mem) s.reg = ra
  arguments : (p.args.take args.length).map s.reg = args

/-- The call returns with `Q`, and keeps the caller's registers and memory but for `ws`. -/
def Returns (p : Cpu) (ws : List Region) (sp ra : BitVec 64) (Q : State → List Event → Prop)
    (s : State) : Prop :=
  ∀ u, ∃ n t es, runM p.fetch watched n u s = some (t, es) ∧ t.rip = ra ∧ t.reg p.sp = sp + p.pop ∧
    (∀ l ∈ p.kept, t.reg l = s.reg l) ∧ agrees_outside ws s.mem t.mem ∧ Q t es

/-- `r` is the start of a region of `rs`. -/
def Within (rs : List Region) (r : Region) : Prop := ∃ k, (r.1, k) ∈ rs ∧ r.2 ≤ k

theorem within_self {rs : List Region} : ∀ r ∈ rs, Within rs r := fun r h => ⟨r.2, h, Nat.le_refl _⟩

theorem shorter {a b : BitVec 64} {k l k' l' : Nat} (h : no_overlap (a, k) (b, l))
    (hk : k' ≤ k) (hl : l' ≤ l) : no_overlap (a, k') (b, l') :=
  fun i hi j hj => h i (Nat.lt_of_lt_of_le hi hk) j (Nat.lt_of_lt_of_le hj hl)

theorem inbounds_within {E : List Event} {rr ws rr' ws' : List Region}
    (h : inbounds E rr ws) (hr : ∀ r ∈ rr, r.2 = 0 ∨ Within rr' r) (hw : ∀ r ∈ ws, Within ws' r) :
    inbounds E rr' ws' := by
  intro e he hz
  obtain ⟨r, hm, hc⟩ := h e he hz
  have : Within (if e.isStore then ws' else rr') r := by
    revert hm
    cases e.isStore
    · refine fun hm => (hr r hm).resolve_left fun h0 => ?_
      obtain ⟨j, hj, -⟩ := hc 0 (Nat.pos_of_ne_zero hz)
      omega
    · exact hw r
  obtain ⟨k, hk, hle⟩ := this
  exact ⟨_, hk, fun i hi => (hc i hi).imp fun _ h => ⟨Nat.lt_of_lt_of_le h.1 hle, h.2⟩⟩

theorem Returns.imp {p ws ws' sp ra s} {Q Q' : State → List Event → Prop}
    (h : Returns p ws sp ra Q s) (hw : ∀ r ∈ ws, Within ws' r) (hq : ∀ t es, Q t es → Q' t es) :
    Returns p ws' sp ra Q' s := fun u =>
  let ⟨n, t, es, a, b, c, d, e, f⟩ := h u
  ⟨n, t, es, a, b, c, d, fun x hx => e x fun r hr ⟨i, hi, hb⟩ =>
    let ⟨_, hk, hle⟩ := hw r hr
    hx _ hk ⟨i, Nat.lt_of_lt_of_le hi hle, hb⟩, hq t es f⟩

theorem bytes_eq (m : Memory) (a : BitVec 64) (k : Nat) : Mem.bytes m a k = B m a k := rfl

theorem word_eq (m : Memory) (a : BitVec 64) : Mem.word m a 8 0 = load64 a m := by
  show BitVec.ofNat 64 (Mem.readNat m (a + 0#64) 8) = BitVec.ofNat 64 (Mem.readNat m a 8)
  rw [BitVec.add_zero]

/-! The tactics use a claim only through what follows from it, so a stronger claim passes too. -/

scoped macro "parts " h:ident : tactic =>
  `(tactic| repeat (with_reducible refine And.elim (fun _ $h => ?_) $h))

scoped macro "within" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    List.cons_append, List.nil_append]
  repeat' with_reducible apply And.intro
  all_goals
    try refine ⟨_, _, rfl, ?_⟩
    apply Exists.intro
    apply And.intro
    · repeat with_reducible first | exact List.mem_cons_self | apply List.mem_cons_of_mem
    · first | exact Nat.le_refl _ | (dsimp only; omega)))

scoped macro "known" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible rfl
  | exact True.intro
  | exact length_load_list ..
  | (apply shorter; with_reducible assumption; omega; omega)
  | (apply no_overlap_symm; apply shorter; with_reducible assumption; omega; omega)
  | omega
  | (intro _ _; with_reducible apply_assumption; omega))

/-- A hypothesis of a claim, from the fields of a call. -/
scoped macro "hypothesis" : tactic => `(tactic| first
  | known
  | ((try dsimp only); (repeat' with_reducible apply And.intro) <;> known)
  | (constructor <;> first | known | (constructor <;> known)))

/-! ## From the statements of a call -/

/-- The convention `c` asks no more of a caller and allows no more to a callee than `p`. -/
structure Serves (c : Convention) (p : Cpu) : Prop where
  fetch : c.fetch = p.fetch
  align : c.align = p.align
  stack : c.stack = p.stack
  sp : c.sp = p.sp
  args : (List.range p.args.length).map c.arg = p.args
  link : ∀ s, c.link s = p.link.elim (load64 (s.reg p.sp) s.mem) s.reg
  pop : N c.pop = p.pop
  kept : ∀ l ∈ p.kept, l ≠ c.sp ∧ c.scratch l = false

theorem x86_served : Serves X86.convention x86 :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => word_eq _ _, rfl, by decide⟩

theorem arm_served : Serves Arm.convention arm :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, by decide +kernel⟩

variable {c : Convention} {p : Cpu} {mc : List (BitVec 8)} {args : List (BitVec 64)}
  {pc sp ra : BitVec 64} {s : State} {rr ws : List Region}

/-- The call returns, and none of its steps is outside the code. -/
theorem returns_inside {pre post} (hc : Serves c p) (h : call c mc pc sp ra args ws pre post)
    (k : Call p mc args pc sp ra s) (hp : pre s.mem) :
    Returns p ws sp ra (fun t es => (∀ e ∈ es, in_region e.rip (pc, mc.length)) ∧ post t es) s := by
  intro u
  have hl : args.length ≤ p.args.length := by
    have := congrArg List.length k.arguments
    simp only [List.length_map, List.length_take] at this
    omega
  have _ := (bytes_eq ..).trans k.code
  have _ : pc.toNat % c.align = 0 := hc.align ▸ k.place.1
  have _ : sp.toNat % c.stack = 0 := hc.stack ▸ k.place.2
  have _ := k.entry
  have _ : s.reg c.sp = sp := hc.sp ▸ k.stack
  have _ : c.link s = ra := by rw [hc.link, k.stack, k.link]
  have _ : (List.range args.length).map (fun i => s.reg (c.arg i)) = args := by
    rw [← k.arguments, ← hc.args, ← List.map_take, List.take_range, List.map_map, List.length_map,
      List.length_range, Nat.min_eq_left hl]
    rfl
  have h := h s u
  repeat specialize h (by assumption)
  obtain ⟨n, t, es, run, inside, rip, stack, regs, mem, q⟩ := h
  refine ⟨n, t, es, hc.fetch ▸ run, rip, hc.sp ▸ hc.pop ▸ stack,
    fun l hl => regs l (hc.kept l hl).1 (hc.kept l hl).2, fun a ha => mem a fun r hr => ?_,
    fun e he => ⟨_, inside e he, by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩, q⟩
  intro i hi j hj e
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  exact ha r hr ⟨j, hj, (BitVec.add_zero a).symm.trans e⟩

theorem returns_of_call {pre post} (hc : Serves c p) (h : call c mc pc sp ra args ws pre post)
    (k : Call p mc args pc sp ra s) (hp : pre s.mem) : Returns p ws sp ra post s :=
  (returns_inside hc h k hp).imp within_self fun _ _ h => h.2

theorem returns_of_correct {pre post} (hc : Serves c p)
    (h : call_correct c mc pc sp ra args ws pre post) (k : Call p mc args pc sp ra s)
    (hp : pre s.mem) : Returns p ws sp ra (fun t _ => post t.reg t.mem) s :=
  returns_of_call hc h k hp

theorem returns_of_safe {E} (hc : Serves c p) (h : call_safe c mc pc sp ra args rr ws E)
    (k : Call p mc args pc sp ra s) :
    Returns p ws sp ra (fun _ es => es = E ∧ inbounds es ((sp, c.pop) :: rr) ws) s :=
  (returns_of_call hc h k trivial).imp within_self fun _ _ ⟨e, hb⟩ =>
    ⟨e, inbounds_within hb (fun r hr => by
      first
        | exact .inr ⟨r.2, List.mem_cons_of_mem _ hr, Nat.le_refl _⟩
        | rcases List.mem_cons.1 hr with rfl | hr
          · exact .inr ⟨c.pop, List.mem_cons_self, by dsimp only; omega⟩
          · exact .inr ⟨r.2, List.mem_cons_of_mem _ hr, Nat.le_refl _⟩) within_self⟩

/-- What `separate` asks. -/
theorem separate_of {ro : List Region} (h : ws.Pairwise no_overlap)
    (code : ∀ w ∈ ws, no_overlap (pc, mc.length) w) (slot : ∀ w ∈ ws, no_overlap (sp, c.pop) w)
    (read : ∀ w ∈ ws, ∀ r ∈ ro, no_overlap r w) : separate c mc pc sp ro ws := by
  refine ⟨h, fun w hw => ?_⟩
  have := code w hw
  have := slot w hw
  have := read w hw
  simp only [List.forall_mem_cons]
  hypothesis

end FrodoAsm.Witness.Caller
