import Small.Bridge.A64Base
/-! AArch64: jumps, calls, comparisons, selections. -/
namespace Small.A64
open Bridge
open Isa Isa.Core
open Isa.A64 (Ins xLoc spLoc width)

/-- Only ip changes. -/
theorem acts_jump {e m} (h : ∀ R s σ nx t l ip, Rel view s σ → s.ip = nx.toNat → Mop.run R s s.flag m = some (t, l) →
      t = { s with ip := (ev nx σ e).toNat } ∧ m.shows ip l = [ip, 0, 0, 0]) : Acts { next := .jump e } m := by
  intro R s σ nx t l u r _ p g _
  obtain ⟨rfl, j⟩ := h R s σ nx t l σ.rip.toNat r p g
  exact ⟨⟨σ.reg, σ.mem, ev nx σ e⟩, ⟨σ.rip, 0, 0, false, []⟩, rfl, Rel.same r rfl rfl rfl rfl rfl, rfl, j.symm, allow_none ..,
    keeps_of (L := []) rfl nofun⟩
theorem nop : Does view (ins .nop) (.jump none 0) := by
  refine Acts.does (μ := {}) (fun R s σ nx t l u r _ p g _ => ?_) rfl
  cases g
  exact ⟨⟨σ.reg, σ.mem, nx⟩, ⟨σ.rip, 0, 0, false, []⟩, rfl, Rel.same r rfl rfl rfl rfl rfl, p ▸ Nat.mod_eq_of_lt (p ▸ nx.isLt), rfl, allow_none ..,
    keeps_of (L := []) rfl nofun⟩
theorem ret : Does view (ins .ret) (.ret none) :=
  (acts_jump (e := .reg (xLoc 30)) fun R s σ nx t l ip r _ g => by cases g; exact ⟨by rw [Rel.x r ⟨by decide, by decide⟩]; rfl, rfl⟩).does rfl
theorem jump {o : W} : Does view (ins .b [.rel o]) (.jump none o.toNat) :=
  (acts_jump (e := .add .next (.c o)) fun R s σ nx t l ip r p g => by cases g; exact ⟨by rw [p]; rfl, rfl⟩).does rfl
/-- The address of the next instruction goes to x30. -/
theorem acts_call {e b} (h : ∀ R s σ nx t l, Rel view s σ → s.ip = nx.toNat → Mop.run R s s.flag (.call none b) = some (t, l) →
      t = { s.set 30 s.ip with ip := (ev nx σ e).toNat }) : Acts { sets := [(xLoc 30, .next)], next := .jump e } (.call none b) := by
  intro R s σ nx t l u r _ p g _
  cases h R s σ nx t l r p g
  refine ⟨⟨setAll σ.reg [(xLoc 30, nx)], σ.mem, ev nx σ e⟩, ⟨σ.rip, 0, 0, false, []⟩, rfl,
    Rel.set r (d := 30) (by decide) rfl rfl (.inr rfl) rfl p (fun l n => if_neg fun c => n (.inl ⟨by decide, c⟩)) nofun, rfl, rfl, ?_,
    keeps_of rfl fun p hp => ?_⟩
  · exact (show (s.set 30 s.ip).reg 31 = s.reg 31 from Rel.reg_set r (by decide) ..) ▸ allow_none ..
  · cases List.mem_singleton.1 hp; exact .inl (seen_x 30 (by decide) (by decide))
theorem bl {o : W} : Does view (ins .bl [.rel o]) (.call none (.imm o.toNat)) :=
  (acts_call (e := .add .next (.c o)) fun R s σ nx t l r p g => by
    cases g; simp only [Nat.mod_eq_of_lt o.isLt, p]; rfl).does rfl
theorem blr {n} (hn : X n) : Does view (ins (.br true n)) (.call none (.reg n)) := by
  refine (acts_call (e := .reg (xLoc n)) fun R s σ nx t l r p g => ?_).does ?_
  · cases g; simp only [Rel.x r hn, Nat.mod_eq_of_lt (BitVec.isLt _)]; rfl
  · sem_simp [Nat.not_le.2 hn.1, X.ne (r := 30) ⟨by decide, by decide⟩]

/-- The flags after a comparison decide the condition. -/
theorem eval_cond {c c' s σ a b} (hc : cond c = some c') (r : Rel view s σ) (f : s.flag = some (a, b)) (nx ld) :
    E.eval (fun _ => 0) nx σ.reg ld c.holds = .ofBool (c'.holds a b) := by
  obtain ⟨_, _, k⟩ := r.flag a b f
  have z : σ.reg Loc.zf = .ofBool (a = b) := k _ (by decide)
  have y : σ.reg Loc.cf = .ofBool ((a < b) == false) := k _ (by decide)
  cases c <;> cases hc <;>
    simp only [Isa.A64.Cond.holds, Isa.A64.flagNot, Isa.A64.zLoc, Isa.A64.cLoc, E.op2, E.and, E.reg, E.c, E.eval, Src.eval, z, y, Cond.holds] <;>
    rcases Nat.lt_trichotomy a b with h | rfl | h <;>
    simp [W.ofBool, Op.eval, Nat.ne_of_lt, Nat.ne_of_gt, Nat.le_of_lt, Nat.not_le.2, Nat.lt_asymm, *]
theorem bcond {c c'} {o : W} (hc : cond c = some c') : Does view (ins (.bcond c) [.rel o]) (.jump (some c') o.toNat) := by
  refine Acts.does (μ := { leaks := [.op1 .eqz c.holds], next := .branch c.holds (.add .next (.c o)) }) (fun R s σ nx t l u r _ p g _ => ?_) rfl
  cases f : s.flag with
  | none => rw [f] at g; cases g
  | some v =>
    have k := eval_cond hc r f nx fun _ => 0
    rw [f] at g; cases g
    refine ⟨⟨σ.reg, σ.mem, if ev nx σ c.holds = 0 then nx else nx + o⟩, ⟨σ.rip, 0, 0, false, [.ofBool (ev nx σ c.holds = 0)]⟩, rfl, ?_⟩
    simp only [ev, k]
    cases c'.holds v.1 v.2
    · exact ⟨Rel.same r rfl rfl rfl rfl rfl, p, rfl, allow_none .., keeps_of (L := []) rfl nofun⟩
    · exact ⟨Rel.same r rfl rfl rfl rfl rfl, by rw [p]; rfl, rfl, allow_none .., keeps_of (L := []) rfl nofun⟩
theorem csel {c c' d n m a b} (hc : cond c = some c') (hd : X d) (hn : xz n = some a) (hm : xz m = some b) :
    Does view (ins (.csel .csel true d n m c)) (.pick c' d a b) := by
  obtain ⟨n32, x, hx, _, vx⟩ := rd_xz hn 64 (by decide)
  obtain ⟨m32, y, hy, _, vy⟩ := rd_xz hm 64 (by decide)
  refine (acts_x (e := .mux c.holds x y) (ls := []) hd fun R s σ nx t l ip r _ g => ?_).does ?_
  · cases f : s.flag with
    | none => simp [Mop.run, f] at g
    | some v =>
      simp only [Mop.run, f, vx R s σ 8 r rfl nx fun _ => 0, vy R s σ 8 r rfl nx fun _ => 0] at g
      cases g
      refine ⟨?_, rfl, .inr f, rfl, rfl⟩
      simp only [ev, E.mux, E.eval, eval_cond hc r f]
      cases c'.holds v.1 v.2 <;> rfl
  · sem_simp [hd.ne, n32, m32, hx, hy, wr_x hd, width, E.trunc]
theorem cset {c : Isa.A64.Cond} {c' sf d} (hc : cond c.invert = some c') (hd : X d) :
    Does view (ins (.csel .csinc sf d 31 31 c)) (.pick c' d (.imm 1) (.imm 0)) := by
  refine (acts_x (e := (Isa.A64.flagNot c.holds).trunc (width sf)) (ls := []) hd fun R s σ nx t l ip r _ g => ?_).does ?_
  · cases f : s.flag with
    | none => simp [Mop.run, f] at g
    | some v =>
      rw [f] at g; cases g
      refine ⟨?_, rfl, .inr f, rfl, rfl⟩
      obtain ⟨c₀, h₀, e⟩ : ∃ c₀, cond c = some c₀ ∧ c'.holds v.1 v.2 = !c₀.holds v.1 v.2 := by
        cases c <;> cases hc <;> refine ⟨_, rfl, ?_⟩ <;> simp [Cond.holds, ← Nat.not_lt]
      rw [eval_trunc _ _ _ _ _ _ (width_le sf).1, e]
      simp only [Isa.A64.flagNot, E.op2, E.eval, eval_cond h₀ r f]
      cases c₀.holds v.1 v.2 <;> cases sf <;> rfl
  · sem_simp [hd.ne, wr_x hd]

theorem acts_cmp {n b e} (hn : X n) (hs : ∀ n l, Src.shows n l b = ([0, 0, 0], l))
    (hv : ∀ R s σ nx, Rel view s σ → b.val R s 8 = some ((ev nx σ e).toNat, [])) :
    Acts { sets := Isa.A64.subFlags 64 (.reg (xLoc n)) e (.c 0) (.sub (.reg (xLoc n)) e) } (.cmp n b) := by
  intro R s σ nx t l u r _ p g _
  simp only [Mop.run, hv R s σ nx r] at g
  cases g
  let L := (Isa.A64.subFlags 64 (.reg (xLoc n)) e (.c 0) (.sub (.reg (xLoc n)) e)).map fun p => (p.1, ev nx σ p.2)
  refine ⟨⟨setAll σ.reg L, σ.mem, nx⟩, ⟨σ.rip, 0, 0, false, []⟩, rfl, ⟨r.size, fun j hj => ?_, r.mem, fun x y h => ?_, r.align⟩, p,
    by simp only [Mop.shows, hs]; rfl, allow_none .., keeps_of rfl fun q hq => .inl (seen_flag _ ?_)⟩
  · refine (r.reg j hj).trans (view_congr fun l h => ?_).symm
    have z (k : Nat) (hk : k < 20) : l ≠ k := by unfold Mine at h; omega
    show (if l = 19 then _ else if l = 16 then _ else if l = 17 then _ else if l = 18 then _ else σ.reg l) = _
    rw [if_neg (z _ (by decide)), if_neg (z _ (by decide)), if_neg (z _ (by decide)), if_neg (z _ (by decide))]
  · cases h
    rw [Rel.x r hn]
    refine ⟨BitVec.isLt _, BitVec.isLt _, ?_⟩
    have k : ∀ l ∈ Machine.flags, setAll σ.reg L l =
        if l = .cf then .ofBool ((W.ofBool ((σ.reg (xLoc n)).toNat % 2 ^ 64 < (ev nx σ e).toNat % 2 ^ 64 + 0)).toNat < 1)
        else if l = .zf then .ofBool (σ.reg (xLoc n) - ev nx σ e = 0) else if l = .sf then W.ext (σ.reg (xLoc n) - ev nx σ e) 63 1
        else Op.eval (.ovfSub 64) (σ.reg (xLoc n)) (ev nx σ e) 0 := by
      simp only [Machine.flags, List.forall_mem_cons]
      exact ⟨rfl, rfl, rfl, rfl, nofun⟩
    intro l hl
    refine (k l hl).trans ?_
    generalize σ.reg (xLoc n) = x, ev nx σ e = y
    simp only [compared, if_neg (show l ≠ Machine.parity from fun c => absurd (c ▸ hl) (by decide)), view, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.mod_eq_of_lt (BitVec.isLt _), Nat.add_zero, BitVec.toNat_inj]
    congr 1
    · cases decide (x.toNat < y.toNat) <;> rfl
    · simp [BitVec.sub_eq_iff_eq_add]
  · obtain ⟨q, h, rfl⟩ := List.mem_map.1 hq
    simp only [Isa.A64.subFlags, Isa.A64.nz, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> dsimp only <;> decide
theorem cmp_imm {n} {k : W} (hn : X n) : Does view (ins (.addsub true true true 31 n (.imm k))) (.cmp n (.imm k.toNat)) := by
  refine (acts_cmp (b := .imm k.toNat) (e := .c k) hn (fun _ _ => rfl) fun R s σ nx r => congrArg (fun v => some (v, [])) (Nat.mod_eq_of_lt k.isLt)).does ?_
  have := k.isLt
  sem_simp [hn.ne, rd_x hn, Isa.A64.wr, width, E.trunc, this]
theorem cmp_reg {n m b} (hn : X n) (hm : xz m = some b) : Does view (ins (.addsub true true true 31 n (.reg m .lsl 0))) (.cmp n b) := by
  obtain ⟨m32, e, he, hs, hv⟩ := rd_xz hm 64 (by decide)
  refine (acts_cmp (e := e) hn hs fun R s σ nx r => hv R s σ 8 r rfl ..).does ?_
  sem_simp [hn.ne, m32, he, rd_x hn, Isa.A64.wr, width, E.trunc]

theorem add_sp {k : W} (hk : k.toNat % 16 = 0) : Does view (ins (.addsub false false true 32 32 (.imm k))) (.lea 31 ⟨31, none, 0, k.toNat⟩) := by
  refine Acts.does (μ := { sets := [(spLoc, .add (.reg spLoc) (.c k))] }) (fun R s σ nx t l u r _ p g v => ?_) ?_
  · cases g
    have a : s.reg 31 % 16 = 0 := r.align
    refine ⟨⟨setAll σ.reg [(spLoc, σ.reg spLoc + k)], σ.mem, nx⟩, ⟨σ.rip, 0, 0, false, []⟩, rfl,
      Rel.set r (d := 31) (by decide) rfl rfl (.inr rfl) rfl ?_ (fun l n => if_neg fun c => n (.inr (.inl ⟨rfl, c⟩))) fun _ => ?_, p, rfl, ?_,
      keeps_of rfl fun p hp => ?_⟩
    · simp only [Adr.at, Rel.sp r]; rfl
    · simp only [Adr.at, Option.elim, Nat.zero_shiftLeft]; omega
    · rcases v with v | v | v
      · exact v ▸ allow_none ..
      · cases v
      · simp [Machine.Rights.allow, Nat.lt_asymm v.1, v.2]
    · cases List.mem_singleton.1 hp; exact .inl seen_sp
  · have := k.isLt
    sem_simp [Isa.A64.rd, Isa.A64.wr, width, E.trunc, this]

end Small.A64
