import Small.A64
import Small.Bridge.KitMem
/-! AArch64: registers of the small machine in the model, and instructions that write one register. -/
namespace Small.A64
open Bridge
open Isa Isa.Core
open Isa.A64 (Ins xLoc spLoc)

/-- A general register, a vector register that the code uses. -/
def X (r : Nat) : Prop := r < 31 ∧ r ≠ 18
def Q (r : Nat) : Prop := r < 32 ∧ r / 8 ≠ 1
theorem x_some {r r'} : x r = some r' ↔ X r ∧ r' = r := by
  unfold x X; split <;> simp_all [eq_comm]
theorem q_some {r r'} : q r = some r' ↔ Q r ∧ r' = 32 + r := by
  unfold q Q; split <;> simp_all [eq_comm]
theorem xz_some {r b} : xz r = some b ↔ r = 31 ∧ b = .imm 0 ∨ X r ∧ b = .reg r := by
  unfold xz x X; split <;> (try split) <;> simp_all [eq_comm]
theorem xs_some {r r'} : xs r = some r' ↔ r = 32 ∧ r' = 31 ∨ X r ∧ r' = r := by
  unfold xs x X; split <;> (try split) <;> simp_all [eq_comm]

/-- The instruction j with the operands ops. -/
abbrev ins (j : Ins) (ops : List Operand := []) : Instr := { mn := .a j, ops := ops }
theorem does_ins {i : Instr} {j m} (h : i.mn = .a j) (k : i.mask = 0) (d : Does view (ins j i.ops) m) : Does view i m := by
  obtain ⟨mn, ops, mask, z, p, e, v, s⟩ := i
  cases h; cases k; exact d

/-- The effect μ is that of m. -/
def Acts (μ : Micro) (m : Mop) : Prop :=
  ∀ R s σ (nx : W) t l u, Rel view s σ → Within R s.mem.size → s.ip = nx.toNat → m.run R s s.flag = some (t, l) →
    Moves R m (s.reg 31) (t.reg 31) →
    ∃ τ e, μ.step (fun _ => 0) nx u σ = some (τ, e) ∧ Rel view t τ ∧ t.ip = τ.rip.toNat ∧
      Machine.words e = m.shows σ.rip.toNat l ∧ R.allow (s.reg 31) (t.reg 31) e = true ∧ Machine.a64.keeps σ τ = true
theorem Acts.does {μ i m} (a : Acts μ m) (h : sem (i.seenBy Machine.observer) = some μ) : Does view i m :=
  fun R s σ nx t l u r w p e g => let ⟨τ, v, k⟩ := a R s σ nx t l u r w p e g; ⟨μ, τ, v, h, k⟩
/-- What the observer is shown of j besides addresses. -/
def extra (j : Ins) (ops : List Operand) (μ : Micro) : List E :=
  let i := ins j ops
  Shows.prefetch i ++ (Shows.predicate i ++ (Shows.division i ++ (Shows.urshr i ++ (Shows.dot i ++ (Shows.fmov i ++ (Shows.shiftCount i ++
    (Shows.highHalves i ++ (Shows.pushed μ ++ Shows.branch μ))))))))
theorem sem_ins (j : Ins) (ops) : sem ((ins j ops).seenBy Machine.observer) =
    (Isa.A64.sem j ops).map fun μ => { μ with leaks := μ.leaks ++ extra j ops μ } := by
  show (Isa.A64.sem j ops).map _ = _
  congr 1; funext μ; congr 2
  simp [Instr.shown, LeakRule.all, Instr.seenBy, Machine.observer, LeakRule.shows, extra, Shows.bitMask, Shows.accessMask, Shows.stringStore,
    Shows.prefetch, Shows.predicate, Shows.division, Shows.urshr, Shows.dot, Shows.fmov, Shows.shiftCount, Shows.highHalves]
  rfl

theorem Rel.x {s σ r} (h : Rel view s σ) (k : X r) : s.reg r = (σ.reg (xLoc r)).toNat := by
  rw [h.reg r (by have := k.1; omega)]; simp only [view, if_neg k.2, if_pos k.1]
theorem Rel.sp {s σ} (h : Rel view s σ) : s.reg 31 = (σ.reg spLoc).toNat := h.reg 31 (by decide)
theorem Rel.q {s σ r} (h : Rel view s σ) (k : Q r) : s.reg (32 + r) = wide σ.reg r := by
  have := k.1
  rw [h.reg _ (by omega)]
  simp only [view, Nat.add_sub_cancel_left, if_neg k.2]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The locations of register d. -/
def Mine (d l : Nat) : Prop := d < 31 ∧ l = 39 + 8 * d ∨ d = 31 ∧ l = 285 ∨ 32 ≤ d ∧ 8 * d ≤ l + 224 ∧ l + 220 < 8 * d
theorem view_congr {ρ ρ' : Loc → W} {r} (h : ∀ l, Mine r l → ρ' l = ρ l) : view.reg ρ' r = view.reg ρ r := by
  simp only [view, wide]
  split; · rfl
  split; · rw [h _ (.inl ⟨‹_›, by simp only [xLoc, Loc.v]; omega⟩)]
  split; · rw [h spLoc (.inr (.inl ⟨‹_›, rfl⟩))]
  have a := h (Loc.v (r - 32) 0) (.inr (.inr (by simp only [Loc.v]; omega)))
  have b := h (Loc.v (r - 32) 1) (.inr (.inr (by simp only [Loc.v]; omega)))
  rw [a, b]
theorem rd_wr (a : Array Nat) (d v r) (h : d < a.size) : rd (wr a d v) r = if r = d then v else rd a r := by
  simp only [Bridge.rd_wr, h, and_true]
theorem Rel.reg_set {s σ} (h : Rel view s σ) {d} (k : d < 64) (v r) : (s.set d v).reg r = if r = d then v else s.reg r :=
  rd_wr _ _ _ _ (h.size.1 ▸ k)
/-- Register d is written. -/
theorem Rel.set {s σ} (h : Rel view s σ) {t : State} {τ : Core.State} {d v} (k : d < 64) (r : t.r = wr s.r d v) (m : t.mem = s.mem)
    (f : t.flag = none ∨ t.flag = s.flag) (m' : τ.mem = σ.mem) (hv : v = view.reg τ.reg d) (o : ∀ l, ¬ Mine d l → τ.reg l = σ.reg l)
    (a : d = 31 → v % 16 = 0) : Rel view t τ := by
  have e (j) : t.reg j = if j = d then v else s.reg j := by unfold State.reg; rw [r]; exact rd_wr _ _ _ _ (h.size.1 ▸ k)
  refine ⟨⟨by rw [r, size_wr, h.size.1], m ▸ h.size.2⟩, fun j hj => ?_, by rw [m, m']; exact h.mem, fun x y g => ?_, ?_⟩
  · rw [e]; split
    · subst j; exact hv
    · rw [h.reg j hj, view_congr fun l b => o l fun c => by unfold Mine at b c; omega]
  · obtain ⟨p, q, z⟩ := h.flag x y (by rcases f with f | f <;> simp_all)
    refine ⟨p, q, fun l hl => ?_⟩
    rw [o l fun c => ?_, z l hl]
    simp only [view, Machine.flags, Loc.cf, Loc.zf, Loc.sf, Loc.of, List.mem_cons, List.not_mem_nil, or_false] at hl
    unfold Mine at c; rcases hl with rfl | rfl | rfl | rfl <;> omega
  · show t.reg 31 % 16 = 0
    rw [e]; split
    · exact a (by omega)
    · exact h.align
/-- The general register d gets the word y. -/
theorem Rel.setx {s σ d} (r : Rel view s σ) (k : X d) (y : W) (ip) :
    Rel view (s.set d y.toNat) ⟨setAll σ.reg [(xLoc d, y)], σ.mem, ip⟩ := by
  have := k.1
  refine Rel.set r (by omega) rfl rfl (.inr rfl) rfl ?_ (fun l n => ?_) (by omega)
  · simp only [view, if_neg k.2, if_pos k.1, setAll, if_true]
  · exact if_neg fun c => n (.inl ⟨k.1, by simp only [c, xLoc, Loc.v]; omega⟩)
theorem Rel.setsp {s σ} (r : Rel view s σ) (y : W) (ip) (a : y.toNat % 16 = 0) :
    Rel view (s.set 31 y.toNat) ⟨setAll σ.reg [(spLoc, y)], σ.mem, ip⟩ :=
  Rel.set r (by omega) rfl rfl (.inr rfl) rfl rfl (fun l n => if_neg fun c => n (.inr (.inl ⟨rfl, c⟩))) fun _ => a
theorem Rel.setq {s σ d} (r : Rel view s σ) (k : Q d) (y z : W) (ip) :
    Rel view (s.set (32 + d) (y.toNat + 2 ^ 64 * z.toNat)) ⟨setAll σ.reg [(.v d 0, y), (.v d 1, z), (.v d 2, 0), (.v d 3, 0)], σ.mem, ip⟩ := by
  have := k.1
  refine Rel.set r (d := 32 + d) (by omega) rfl rfl (.inr rfl) rfl ?_ (fun l n => ?_) (by omega)
  · simp only [view, Nat.add_sub_cancel_left, if_neg k.2, wide, setAll, Loc.v]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  · have z (j) (hj : j < 4) : l ≠ Loc.v d j := fun c => n (.inr (.inr (by simp only [c, Loc.v]; omega)))
    simp only [setAll, if_neg (z 0 (by omega)), if_neg (z 1 (by omega)), if_neg (z 2 (by omega)), if_neg (z 3 (by omega))]
/-- Nothing but ip changes. -/
theorem Rel.same {s σ} (h : Rel view s σ) {t : State} {τ : Core.State} (r : t.r = s.r) (m : t.mem = s.mem) (f : t.flag = s.flag)
    (r' : τ.reg = σ.reg) (m' : τ.mem = σ.mem) : Rel view t τ :=
  ⟨r ▸ m ▸ h.size, by unfold State.reg; rw [r, r']; exact h.reg, by rw [m, m']; exact h.mem, by rw [f, r']; exact h.flag,
    by unfold State.reg; rw [r]; exact h.align⟩

theorem setAll_cases (ρ : Loc → W) (l : Loc) : ∀ L : List (Loc × W), setAll ρ L l = ρ l ∨ (l, setAll ρ L l) ∈ L := by
  intro L
  induction L generalizing ρ with
  | nil => exact .inl rfl
  | cons p L ih =>
    rcases ih (fun x => if x = p.1 then p.2 else ρ x) with h | h
    · by_cases e : l = p.1
      · refine .inr (List.mem_cons.2 (.inl ?_)); unfold setAll; rw [h, if_pos e, e]
      · left; unfold setAll; rw [h, if_neg e]
    · exact .inr (List.mem_cons_of_mem _ h)
theorem keeps_of {σ τ : Core.State} {L} (e : τ.reg = setAll σ.reg L)
    (h : ∀ p ∈ L, p.1 ∈ Machine.a64.seen ∨ p.1 ∈ Machine.a64.upper ∧ p.2 = 0) : Machine.a64.keeps σ τ = true := by
  refine decide_eq_true fun l _ => ?_
  rcases setAll_cases σ.reg l L with k | k
  · exact .inr (.inl (e ▸ k))
  · rw [e]; exact (h _ k).imp_right .inr
theorem seen_x : ∀ r < 31, r ≠ 18 → xLoc r ∈ Machine.a64.seen := by decide +kernel
theorem seen_sp : spLoc ∈ Machine.a64.seen := by decide +kernel
theorem seen_flag : ∀ l ∈ Machine.flags, l ∈ Machine.a64.seen := by decide +kernel
theorem seen_v : ∀ r < 32, r / 8 ≠ 1 → Loc.v r 0 ∈ Machine.a64.seen ∧ Loc.v r 1 ∈ Machine.a64.seen ∧
    Loc.v r 2 ∈ Machine.a64.upper ∧ Loc.v r 3 ∈ Machine.a64.upper := by decide +kernel
/-- No access to memory, and sp stays. -/
theorem allow_none (R : Rights) (a : Nat) (ip : W) (l) : R.allow a a ⟨ip, 0, 0, false, l⟩ = true := by simp [Machine.Rights.allow]

/-- The value of an expression that reads no memory. -/
abbrev ev (nx : W) (σ : Core.State) : E → W := E.eval (fun _ => 0) nx σ.reg fun _ => 0
theorem X.ne {r} (h : X r) : (r == 31) = false ∧ (r == 32) = false ∧ (xLoc r == X86.rsp) = false ∧ (xLoc r == spLoc) = false := by
  have := h.1
  simp only [beq_eq_false_iff_ne]
  exact ⟨by omega, by omega, fun (c : 32 + 8 * r + 7 = 4) => by omega, fun (c : 32 + 8 * r + 7 = 285) => by omega⟩
theorem rd_x {r} (h : X r) (w) : Isa.A64.rd w r = some ((E.reg (xLoc r)).trunc w) := by
  simp [Isa.A64.rd, h.ne, h.1]
theorem wr_x {r} (h : X r) (w v) : Isa.A64.wr w r v = some [(xLoc r, v.trunc w)] := by
  simp [Isa.A64.wr, h.ne, h.1]
theorem toNat_ext (a : W) (lo len) (h : len ≤ 64) : (a.ext lo len).toNat = a.toNat >>> lo % 2 ^ len :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) h))
theorem eval_trunc (sym nx ρ ld) (e : E) (w) (h : w ≤ 64) :
    (E.eval sym nx ρ ld (e.trunc w)).toNat = (E.eval sym nx ρ ld e).toNat % 2 ^ w := by
  unfold E.trunc; split
  · exact toNat_ext _ 0 w h
  · cases Nat.le_antisymm h (by omega); exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
theorem width_le (sf) : Isa.A64.width sf ≤ 64 ∧ 8 * (Isa.A64.width sf / 8) = Isa.A64.width sf := by cases sf <;> decide
/-- A source that may be the zero register. -/
theorem rd_xz {m b} (h : xz m = some b) (w) (hw : w ≤ 64) : (m == 32) = false ∧ ∃ e, Isa.A64.rd w m = some e ∧ (∀ n l, b.shows n l = ([0, 0, 0], l)) ∧
    ∀ R s σ n, Rel view s σ → 8 * n = w → ∀ nx ld, b.val R s n = some ((E.eval (fun _ => 0) nx σ.reg ld e).toNat, []) := by
  rcases xz_some.1 h with ⟨rfl, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨rfl, _, rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => by simp only [Src.val, Nat.zero_mod]; rfl⟩
  · refine ⟨k.ne.2.1, _, rd_x k w, fun _ _ => rfl, fun _ _ _ _ r e _ _ => ?_⟩
    rw [eval_trunc _ _ _ _ _ _ hw, Src.val, e, Rel.x r k]; rfl
theorem val_lt {b : Src} {R s n y} (h : b.val R s n = some (y, [])) : y < 2 ^ (8 * n) := by
  cases b <;> simp only [Src.val, Option.some.injEq, Prod.mk.injEq, Option.ite_none_right_eq_some, reduceCtorEq, and_false, and_true] at h <;>
    exact h ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
/-- One general register is written, and memory is not touched. -/
theorem acts_x {d e ls m} (k : X d)
    (h : ∀ R s σ nx t l ip, Rel view s σ → s.ip = nx.toNat → Mop.run R s s.flag m = some (t, l) →
      t.r = wr s.r d (ev nx σ e).toNat ∧ t.mem = s.mem ∧ (t.flag = none ∨ t.flag = s.flag) ∧ t.ip = s.ip ∧
      m.shows ip l = ip :: 0 :: 0 :: 0 :: ls.map fun a => (ev nx σ a).toNat) :
    Acts { sets := [(xLoc d, e)], leaks := ls } m := by
  intro R s σ nx t l u r _ p g _
  obtain ⟨a, b, c, i, j⟩ := h R s σ nx t l σ.rip.toNat r p g
  have hd := k.1
  have z : t.reg 31 = s.reg 31 := by unfold State.reg; rw [a, rd_wr _ _ _ _ (by rw [r.size.1]; omega), if_neg (by omega)]
  refine ⟨⟨setAll σ.reg [(xLoc d, ev nx σ e)], σ.mem, nx⟩, ⟨σ.rip, 0, 0, false, ls.map (ev nx σ)⟩, rfl,
    Rel.set r (by omega) a b c rfl ?_ (fun l n => ?_) (by omega), i ▸ p, ?_, z ▸ allow_none .., keeps_of rfl fun p hp => ?_⟩
  · simp only [view, if_neg k.2, if_pos k.1, setAll, if_true]
  · exact if_neg fun c => n (.inl ⟨hd, by simp only [c, xLoc, Loc.v]; omega⟩)
  · rw [j]; simp only [Machine.words, List.map_map]; rfl
  · cases List.mem_singleton.1 hp; exact .inl (seen_x d k.1 k.2)
/-- Arithmetic with a second operand that is not in memory. -/
theorem acts_alu {op w d n b e ls} (k : X d)
    (h : ∀ R s σ nx, Rel view s σ → ∃ y, b.val R s (w / 8) = some (y, []) ∧ (¬ (op = .div ∧ y = 0) →
      (ev nx σ e).toNat = Alu.eval w (s.reg n % 2 ^ w) y op ∧ ls.map (fun a => (ev nx σ a).toNat) =
        if (op matches .shl | .shr | .rol) ∧ (b matches .imm _) then [] else op.leak w (s.reg n % 2 ^ w) y))
    (hb : ∀ n l, Src.shows n l b = ([0, 0, 0], l)) :
    Acts { sets := [(xLoc d, e)], leaks := ls } (.alu op w d n b) := acts_x k fun R s σ nx t l ip r _ g => by
  obtain ⟨y, hy, h⟩ := h R s σ nx r
  simp only [Mop.run, hy, Option.bind_eq_bind, Option.bind_some] at g
  split at g; · cases g
  obtain ⟨p, q⟩ := h ‹_›
  cases g
  exact ⟨p ▸ rfl, rfl, .inl rfl, rfl, by simp only [Mop.shows, hb, q]; rfl⟩
/-- Computes the effect of an instruction. -/
macro "sem_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [sem_ins, Isa.A64.sem, Isa.A64.src, Isa.A64.shifted, extra, Shows.prefetch, Shows.predicate, Shows.division, Shows.urshr,
    Shows.dot, Shows.fmov, Shows.shiftCount, Shows.highHalves, Shows.pushed, Shows.branch, Shows.x, $ts,*])
/-- One vector register is written, and memory is not touched. -/
theorem acts_q {d m} {f : Nat → E} (k : Q d)
    (h : ∀ R s σ nx t l ip, Rel view s σ → Mop.run R s s.flag m = some (t, l) →
      t = s.set (32 + d) ((ev nx σ (f 0)).toNat + 2 ^ 64 * (ev nx σ (f 1)).toNat) ∧ m.shows ip l = [ip, 0, 0, 0]) :
    Acts { sets := Isa.A64.vset d 128 f } m := by
  intro R s σ nx t l u r _ p g _
  obtain ⟨rfl, j⟩ := h R s σ nx t l σ.rip.toNat r g
  have hd := k.1
  obtain ⟨v0, v1, v2, v3⟩ := seen_v d k.1 k.2
  refine ⟨⟨setAll σ.reg [(.v d 0, ev nx σ (f 0)), (.v d 1, ev nx σ (f 1)), (.v d 2, 0), (.v d 3, 0)], σ.mem, nx⟩, ⟨σ.rip, 0, 0, false, []⟩, rfl,
    Rel.setq r k .., p, j.symm, ?_, keeps_of rfl fun p hp => ?_⟩
  · rw [Rel.reg_set r (by omega), if_neg (by omega)]; exact allow_none ..
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact .inl v0
    · exact .inl v1
    · exact .inr ⟨v2, rfl⟩
    · exact .inr ⟨v3, rfl⟩

end Small.A64
