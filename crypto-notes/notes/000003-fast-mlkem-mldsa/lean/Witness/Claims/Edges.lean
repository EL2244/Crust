import TCB.Observer
import Witness.Claims.Framing
import Proof.Edge.Modes
import Proof.Edge.Copy
/-! # The entry, exit and copy code: faulty routines are refused, and routines that satisfy the contracts can still be disturbed -/
namespace PQ.Edge.Claims
open Isa Isa.Sym Real Code Stack
open Isa.Core
open Isa.X86
open Isa.Witness (wordOf wordOf_is)
open PQ.Claims (upTo upTo_eq upTo_steps)

instance (r : Region) (b o) : Decidable (r.Has b o) := by unfold Region.Has; infer_instance
instance (β rs m b k w) : Decidable (CellIs β rs m b k w) := by unfold CellIs; infer_instance

theorem loaded {p c} (h : p.code.length < 2 ^ 32) : Loaded (envOf p c) p := fun i ins hi => by
  have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
  simp [envOf, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add]

section
variable (p : Program) (c : Contract) (x : List W)

/-- The state at the call. Registers that the contract does not name hold `w`. -/
def start (w : W := 2) : State := { stateOf p c x with reg l := if (c.pre.lookup (.reg l)).isSome then at' p c x (.reg l) else w }

def valid (w : W := 2) : Bool :=
  let (env, β, s) := (envOf p c, bases p c, start p c x w)
  p.data.isEmpty && p.code.length < 2 ^ 32 &&
  decide (∀ r ∈ c.all p, (β r.base).toNat + r.hi ≤ 2 ^ 63) && decide (∀ a ∈ c.aligns, (β a.1).toNat % a.2.1 = a.2.2) &&
  decide (∀ r ∈ c.all p, ∀ r' ∈ c.all p, r.w = true → r.base ≠ r'.base →
    (β r.base).toNat + r.hi ≤ (β r'.base).toNat + r'.lo ∨ (β r'.base).toNat + r'.hi ≤ (β r.base).toNat + r.lo) &&
  c.pre.all fun
    | (.reg l, v) => s.reg l == wordOf env β x v
    | (.cell b k, v) => decide (CellIs β (c.all p) s.mem b k (wordOf env β x v))

variable {p c x}

theorem valid_ok {w} (v : valid p c x w = true) : Loaded (envOf p c) p ∧ Layout (envOf p c) p c (bases p c) ∧
    (∀ r ∈ c.all p, (bases p c r.base).toNat + r.hi ≤ 2 ^ 63) ∧ c.Pre (envOf p c) p (bases p c) x (start p c x w) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff] at v
  obtain ⟨⟨⟨⟨⟨d, hc⟩, a⟩, b⟩, e⟩, P⟩ := v
  refine ⟨loaded hc, ⟨by simp [d], fun r h => Nat.le_trans (a r h) (by decide), b, e⟩, a, rfl, fun j _ k => by simp [d] at k, fun q m => ?_⟩
  have := P q m
  obtain ⟨_ | _, v⟩ := q
  · rw [Place.Is, eq_of_beq this]; exact wordOf_is ..
  · exact ⟨_, wordOf_is .., of_decide_eq_true this⟩
end

/-! ## Entry and exit code -/

variable {p : Program} {name : String} {a64 : Bool} {ins : List Loc} {post : List (Loc × Val)} {P : List W → Prop} {f : List W → List W}

/-- The return address follows the inputs. -/
def back : W := 4096

/-- The run on the inputs `x` does not return, leaves a register with another value than `post` and the results `y` give it, or accesses memory
other than the two words at the stack pointer. -/
def misses (p : Program) (name : String) (a64 : Bool) (ins : List Loc) (post : List (Loc × Val)) (x y : List W) : Bool :=
  let c := contract a64 ins post p.data.length ((p.labels.lookup name).getD 0)
  let s := start p c (x ++ [back])
  valid p c (x ++ [back]) && x.length = ins.length && ((envOf p c).code back).isNone && (upTo (envOf p c) 80 s).any fun r =>
    r.1.rip != back || c.post.any (fun
      | (.reg l, .c v) => r.1.reg l != v
      | (.reg l, .out j) => r.1.reg l != y.getD j 0
      | (.reg l, .ptr b o) => r.1.reg l != bases p c b + o
      | _ => false) || (List.range Loc.count).any (fun l => r.1.reg l != s.reg l && c.post.all (·.1 != .reg l)) ||
    r.2.any fun e => e.size != 0 && (a64 || 16 < (e.addr - bases p c p.data.length).toNat + e.size ||
      e.isStore && 8 < (e.addr - bases p c p.data.length).toNat + e.size)

theorem missed {x y entry} (he : p.labels.lookup name = some entry) (h : misses p name a64 ins post x y = true) :
    let c := contract a64 ins post p.data.length entry
    valid p c (x ++ [back]) ∧ ∀ s' t, Steps (envOf p c) (fun _ _ => 0) (start p c (x ++ [back])) s' t →
      c.Post (envOf p c) p (bases p c) (x ++ [back]) y (start p c (x ++ [back])) s' → ¬∀ e ∈ t, Event.Safe (bases p c) (c.all p) e := by
  simp only [misses, he, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨v, len⟩, out⟩, r, e, h⟩ := h
  refine ⟨v, fun s' _ run k safe => ?_⟩
  have rip : s'.rip = back := by have := k.rip; cases a64 <;> simpa [contract, Val.Is, ← len] using this
  obtain ⟨rfl, t⟩ := upTo_eq (rip ▸ out) run e
  rw [← t] at safe
  simp only [Bool.or_eq_true, List.any_eq_true, bne_iff_ne] at h
  rcases h with ((h | ⟨q, mq, h⟩) | ⟨l, -, h⟩) | ⟨e, he, h⟩
  · exact h rip
  · have := k.places q mq
    split at h
    · exact bne_iff_ne.1 h this
    · exact bne_iff_ne.1 h this
    · exact bne_iff_ne.1 h this
    · cases h
  · simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact h.1 (k.regs l fun v m => h.2 _ m rfl)
  · have nil : p.data = [] := by simp only [valid, Bool.and_eq_true, List.isEmpty_iff] at v; exact v.1.1.1.1.1
    rcases safe e he with z | ⟨q, mq, o, lo, hi, at', w⟩
    · simp [z] at h
    · have small : o ≤ 16 → (e.addr - bases p (contract a64 ins post p.data.length entry) q.base).toNat = o := fun _ => by
        rw [at', addr]; bv_omega
      cases a64 <;> simp only [Contract.all, contract, nil, dataRegions, List.nil_append, Bool.false_eq_true, ite_false, ite_true,
        List.mem_cons, List.not_mem_nil, or_false] at mq
      rcases mq with rfl | rfl <;> simp only [nil, List.length_nil] at small hi w h <;> simp [small (by omega)] at h <;> first | omega | (simp_all; omega)

theorem not_leaf (x : List W) (pre : P (x ++ [back])) (h : misses p name a64 ins post x (f (x ++ [back])) = true) :
    ¬Leaf p name a64 ins post P f := fun ⟨_, he, k⟩ =>
  let ⟨v, no⟩ := missed he h
  let ⟨a, b, _, d⟩ := valid_ok v
  let ⟨_, k⟩ := k _ a
  let ⟨_, run, k, safe⟩ := k _ _ _ (fun _ _ => 0) b d pre
  no _ _ run k safe

def nop (a64 : Bool) : Instr := { mn := if a64 then .a .nop else .s .nop }
def without (p : Program) (a64 : Bool) (i : Nat) : Program := { p with code := p.code.set i (nop a64) }

x86_program intel "x86_64/edges.S" seen_by observer
a64_program arm "aarch64/edges.S" seen_by observer
ready intel
ready arm

def flags : List (Loc × Val) := [Loc.zf, Loc.cf, Loc.sf, Loc.of].map (·, .any)

theorem enter_faults : ∀ n ∈ ["enter_clobbers", "enter_reaches", "enter_defaces", "enter_wanders"], ¬EntersX86 intel n :=
  fun n h => not_leaf [0x1f80] trivial (by revert n; decide +kernel)

theorem dit_faults : ∀ n ∈ ["enter_clobbers", "enter_stores", "enter_wanders"], ¬EntersA64 arm n :=
  fun n h => not_leaf [0] (by decide) (by revert n; decide +kernel)

theorem slips : ¬Leaf intel "enter_slips" false [] [(rax, .any)] (fun _ => True) fun _ => [] := not_leaf [] trivial (by decide +kernel)

/-- The saved value is returned for both modes. -/
theorem forgets : ¬EntersA64 arm "enter_forgets" := not_leaf [1] (by decide) (by decide +kernel)

/-- All 16 bits of the mode are restored. -/
theorem narrows : ¬LeavesX86 intel "leave_narrows" [] := not_leaf [0x9f80, 1] (by decide) (by decide +kernel)

/-- A branch on a register that is not an input. -/
theorem tells : ¬Leaf intel "enter_tells" false [] flags (fun _ => True) fun _ => [] := fun ⟨entry, he, k⟩ => by
  cases (show _ = some ((intel.labels.lookup "enter_tells").getD 0) by decide +kernel).symm.trans he
  generalize hc : contract false [] flags _ _ = c at k
  have h : (valid intel c [back] 2 && valid intel c [back] 3 && ((envOf intel c).code back).isNone && c.exit == .inp 0 &&
      (upTo (envOf intel c) 9 (start intel c [back] 2)).any fun r => (upTo (envOf intel c) 9 (start intel c [back] 3)).any (·.2 != r.2)) = true := by
    subst hc; decide +kernel
  simp only [Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨v, v'⟩, out⟩, exit⟩, r, e, r', e', ne⟩ := h
  obtain ⟨a, b, -, d⟩ := valid_ok v
  obtain ⟨T, k⟩ := k _ a
  obtain ⟨s, run, post, -⟩ := k _ _ _ (fun _ _ => 0) b d trivial
  obtain ⟨s', run', post', -⟩ := k _ _ _ (fun _ _ => 0) b (valid_ok v').2.2.2 trivial
  exact ne ((upTo_eq ((show s'.rip = back by simpa [exit, Val.Is] using post'.rip) ▸ out) run' e').2.trans (upTo_eq ((show s.rip = back by simpa [exit, Val.Is] using post.rip) ▸ out) run e).2.symm)

/-- The number of distinct locations in each list of cleared locations. -/
theorem cleared : [clearedSse2, clearedAvx2, clearedAvx512, clearedA64].map (·.map (·.1) |>.eraseDups.length) = [44, 140, 276, 118] := by decide +kernel

theorem branching (c d a b n k) : [Mn.s .jmp, .s (.jcc c), .s .call, .a .b, .a .bl, .a (.bcond d), .a (.cbz a b n), .a (.tbz a n k)].all branches := rfl

/-- A routine with a branch has no text, so that `fences` fails for it, and the text ends at the return. -/
theorem texts : text intel "enter_skips" = [] ∧ text intel "absent" = [] ∧ text arm "enter_skips" = [] ∧
    .s .lfence ∉ text intel "enter_returns" ∧ text intel "enter_returns" ≠ [] := by decide +kernel

/-! ## Copies -/

/-- 40 bytes are copied from 8192 to `d`; the byte at address a is a + `v`. -/
def copying (p : Program) (name : String) (a64 : Bool) (d : W) (v : BitVec 8) : State :=
  let g : Sig := { a64, params := [] }
  ⟨fun l => if l = g.arg 0 then d else if l = g.arg 1 then 8192 else if l = g.arg 2 then 40 else if l = g.sp then 4096
    else if a64 && l == A64.link then 4096 else 2,
    fun a => if 4096 ≤ a.toNat ∧ a.toNat < 4104 then (if a = 4097 then 16 else 0) else a.setWidth 8 + v, .ofNat 64 ((p.labels.lookup name).getD 0)⟩

def none' : Contract := default
def ran (p : Program) (name : String) (a64 : Bool) (d : W) (v : BitVec 8) := upTo (envOf p none') 40 (copying p name a64 d v)

theorem copied (h : Copies p name a64) (hc : p.code.length < 4096) : ∃ T : W → List Event, ∀ d ∈ [8160, 8232], ∀ v r,
    let g : Sig := { a64, params := [], mx := false }
    let s := copying p name a64 d v
    ran p name a64 d v = some r → r.2 = T d ∧ r.1.rip = 4096 ∧ r.1.reg g.sp = (if a64 then 4096 else 4104) ∧
      (∀ l ∈ g.saved ++ g.fixed, r.1.reg l = s.reg l) ∧ (∀ a, r.1.mem a = if (a - d).toNat < 40 then s.mem (8192 + (a - d)) else s.mem a) ∧
      ∀ e ∈ r.2, e.size = 0 ∨ Within e d 40 ∨ e.isStore = false ∧ (Within e 8192 40 ∨ a64 = false ∧ Within e 4096 8) := by
  obtain ⟨entry, he, k⟩ := h
  obtain ⟨T, k⟩ := k _ (loaded (c := none') (by omega))
  refine ⟨fun d => T d 8192 40 4096, fun d ht v r e => ?_⟩
  have d' : d = 8160 ∨ d = 8232 := by simpa using ht
  obtain ⟨s', run, rip, sp, kept, mem, safe⟩ := k (copying p name a64 d v) (fun _ _ => 0) d 8192 4096 40 (by simp [copying, he, envOf])
    (by cases a64 <;> rfl) (by cases a64 <;> rfl) (by cases a64 <;> rfl) (by cases a64 <;> rfl) (by decide)
    (by rcases d' with rfl | rfl <;> decide) (by decide) (by rcases d' with rfl | rfl <;> decide) fun _ => by rcases d' with rfl | rfl <;> decide
  have rip : s'.rip = 4096 := rip.trans (by cases a64 <;> rfl)
  obtain ⟨rfl, t⟩ := upTo_eq (by rw [rip]; simp [envOf]; omega) run e
  exact ⟨t, rip, sp.trans (by cases a64 <;> rfl), kept, mem, t ▸ safe⟩

instance (e a n) : Decidable (Within e a n) := by unfold Within; infer_instance

def miscopies (p : Program) (name : String) (a64 : Bool) (d : W) : Bool :=
  let g : Sig := { a64, params := [], mx := false }
  let s := copying p name a64 d 0
  p.code.length < 4096 && (ran p name a64 d 0).any fun r =>
    !(r.1.rip = 4096 ∧ r.1.reg g.sp = (if a64 then 4096 else 4104) ∧ (∀ l ∈ g.saved ++ g.fixed, r.1.reg l = s.reg l) ∧
      (∀ i < 56, let a := d + .ofNat 64 i - 8; r.1.mem a = if (a - d).toNat < 40 then s.mem (8192 + (a - d)) else s.mem a) ∧
      ∀ e ∈ r.2, e.size = 0 ∨ Within e d 40 ∨ e.isStore = false ∧ (Within e 8192 40 ∨ a64 = false ∧ Within e 4096 8)) ||
    (ran p name a64 d 1).any (·.2 != r.2)

theorem not_copies {d} (ht : d ∈ [8160, 8232]) (h : miscopies p name a64 d = true) : ¬Copies p name a64 := fun k => by
  simp only [miscopies, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    bne_iff_ne] at h
  obtain ⟨hc, r, e, h⟩ := h
  obtain ⟨T, k⟩ := copied k hc
  obtain ⟨t, a, b, c, m, f⟩ := k d ht 0 r e
  rcases h with h | ⟨r', e', h⟩
  · exact h ⟨a, b, c, fun _ _ => m _, f⟩
  · exact h ((k d ht 1 r' e').1.trans t.symm)

theorem copy_x86 : ∀ i ∈ [1, 2, 3, 4, 5, 9], ¬Copies (without edge_x86 false (cx.at + i)) "fastpq_edge_copy_avx2" false :=
  fun i h => not_copies (.tail _ (.head _)) (by revert i; decide +kernel)

theorem copy_faults : ∀ n ∈ ["copy_branches", "copy_reads", "copy_overreads", "copy_writes", "copy_clobbers", "copy_rounds", "copy_spills", "copy_wanders"],
    ¬Copies intel n false :=
  fun n h => not_copies (.tail _ (.head _)) (by revert n; decide +kernel)

theorem copy_slips : ¬Copies arm "copy_slips" true := not_copies (.tail _ (.head _)) (by decide +kernel)

/-- The end of the destination is written first, which fails only if it overlaps the source. -/
theorem copy_early : miscopies intel "copy_early" false 8232 = false ∧ ¬Copies intel "copy_early" false :=
  ⟨by decide +kernel, not_copies (.head _) (by decide +kernel)⟩

theorem copy_twins : ([8160, 8232].all fun d => (ran edge_x86 "fastpq_edge_copy_avx2" false d 0).isSome &&
    !miscopies edge_x86 "fastpq_edge_copy_avx2" false d && !miscopies edge_a64 "fastpq_edge_copy_neon" true d) = true := by decide +kernel

/-! ## The stack pointer leaves the stack and returns -/

segment far intel (job intel "enter_far" false [Loc.mxcsr] [rax]) until ret

theorem far.leaf : Leaf intel "enter_far" false [Loc.mxcsr] ((rax, .out 0) :: (Loc.mxcsr, .c 0x1fbf) :: flags) (fun _ => True)
    fun x => [(x.getD 0 0).ext 0 16] := by
  leaf far; rw [show far.fn = ⟨1, [.cat [⟨.n 0, 0, 16⟩]], [.n 1]⟩ by kernel_rfl]; words

theorem disturbed {env g fixed s} (h : (upTo env 40 s).any (fun r =>
      r.2.all (·.rip != if g.a64 then s.reg A64.link else s.mem.word (s.reg g.sp) 8 0) &&
      (trial env g fixed (s.reg g.sp) r.2.length (fun _ _ => 0) (fun _ _ => 1) s).isNone) = true) : ¬Undisturbed env g fixed (fun _ _ => 0) s := fun k => by
  simp only [Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at h
  obtain ⟨r, e, h⟩ := h
  obtain ⟨t, I, -⟩ := k r.1 r.2 (fun _ _ => 1) (upTo_steps e) h.1
  cases h.2.symm.trans (trial_of I)

theorem far.unframed : ¬FramedEdge intel false "enter_far" := fun k => by
  let c := contract false [Loc.mxcsr] ((rax, .out 0) :: (Loc.mxcsr, .c 0x1fbf) :: flags) 0 ((intel.labels.lookup "enter_far").getD 0)
  obtain ⟨a, b, low, pre⟩ := valid_ok (p := intel) (c := c) (x := [0x1f80, back]) (w := 2) (by decide +kernel)
  refine disturbed (by decide +kernel)
    (k _ _ _ _ _ (by decide) far.leaf (by decide +kernel) _ _ _ _ _ _ a b (fun b => ?_) (Spare.above low) pre trivial)
  have := Isa.Witness.residue_lt intel.data.length c.aligns b
  rw [bases, BitVec.toNat_ofNat]; split <;> omega

segment lends arm (job arm "enter_lends" true [A64.xLoc 18] [A64.xLoc 18]) until ret

theorem lends.leaf : Leaf arm "enter_lends" true [A64.xLoc 18] [(A64.ret, .any), (A64.xLoc 18, .out 0)] (fun _ => True) fun x => [x.getD 0 0] := by
  leaf lends; rw [show lends.fn = ⟨1, [], [.n 0]⟩ by kernel_rfl]; words

/-- x18 has another value between the call and the return. -/
theorem lends.unframed : ¬FramedEdge arm true "enter_lends" := fun k => by
  let c := contract true [A64.xLoc 18] [(A64.ret, .any), (A64.xLoc 18, .out 0)] 0 ((arm.labels.lookup "enter_lends").getD 0)
  obtain ⟨a, b, low, pre⟩ := valid_ok (p := arm) (c := c) (x := [5, back]) (w := 2) (by decide +kernel)
  refine disturbed (by decide +kernel) (k _ _ _ _ _ (by decide) lends.leaf (by decide +kernel) _ _ _ _ _ _ a b (fun b => ?_) (Spare.above low) pre trivial)
  have := Isa.Witness.residue_lt arm.data.length c.aligns b
  rw [bases, BitVec.toNat_ofNat]; split <;> omega

steps cf intel "copy_far" 13

theorem far.parts {env} (hl : Loaded env intel) : Parts env false cf.at (cf.at + 4) (cf.at + 9)
    (fun t f n i V s => s.reg 7 = t ∧ s.reg 6 = f ∧ s.reg 2 = BitVec.ofNat 64 (n - 32) ∧ s.reg 0 = BitVec.ofNat 64 (32 * i) ∧
      [s.reg 40, s.reg 41, s.reg 42, s.reg 43] = V)
    (fun t n V s => s.reg 7 = t ∧ s.reg 2 = BitVec.ofNat 64 (n - 32) ∧ [s.reg 40, s.reg 41, s.reg 42, s.reg 43] = V)
    (fun f n => [ev env cf.at, ev env (cf.at + 1) (off f (n - 32)) 32, ev env (cf.at + 2), ev env (cf.at + 3)])
    (fun t f i => [ev env (cf.at + 4) (off f (32 * i)) 32, ev env (cf.at + 5) (off t (32 * i)) 32 true, ev env (cf.at + 6),
      ev env (cf.at + 7), ev env (cf.at + 8)])
    (fun t n sp => [ev env (cf.at + 9) (off t (n - 32)) 32 true, ev env (cf.at + 10), ev env (cf.at + 11), ev env (cf.at + 12) sp 8])
    { a64 := false, params := [], mx := false } where
  head s u t f n r a0 a1 a2 h := by
    simp only [Sig.arg, argReg, Bool.false_eq_true, ite_false, List.getD_cons_zero, List.getD_cons_succ] at a0 a1 a2
    have e := tail_at h
    have e' : BitVec.ofNat 64 n + (f + 18446744073709551584#64) = f + BitVec.ofNat 64 (n - 32) := by rw [← e]; bv_omega
    go cf hl r 0 1 2 3
  body s u t f n i V r a h lt := by
    obtain ⟨a0, a1, a2, a3, rfl⟩ := a
    have c := BitVec.add_comm (BitVec.ofNat 64 (32 * i))
    have e : 32#64 + BitVec.ofNat 64 (32 * i) = BitVec.ofNat 64 (32 * (i + 1)) := (c _).symm.trans (BitVec.ofNat_add ..).symm
    go cf hl r 4 5 6 7 8
    split
    · rw [decide_eq_true (by omega)]; exact fun c => absurd c (by decide)
    · rw [decide_eq_false (by omega)]; exact fun c => absurd rfl c
  tail s u t n m a sp r e hs h := by
    obtain ⟨a0, a1, a2⟩ := e
    have c := BitVec.add_comm (BitVec.ofNat 64 (n - 32)) t
    have hs : s.reg 4 = sp := hs
    have z : sp - 1024#64 + 1024#64 = sp := by bv_omega
    go cf hl r 9 10 11 12
  headSafe := by simp [ev]
  bodySafe := by simp [ev]
  tailSafe := by simp [ev]

theorem far.uncopied : ¬FramedCopy intel false "copy_far" := fun k =>
  disturbed (by decide +kernel)
    (k _ (copying intel "copy_far" false 8232 0) _ 40 cf.at (2 ^ 51) (copies (by decide +kernel) fun _ hl => ⟨_, _, _, _, _, _, _, far.parts hl⟩)
      (by decide +kernel) (loaded (c := none') (by decide +kernel)) (by decide +kernel) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))

end PQ.Edge.Claims
