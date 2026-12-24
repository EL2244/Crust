import Small.Bridge.X64Alu
/-! Moves, comparisons and what reads the flags. -/
namespace Small.X64
open Bridge
open Isa Isa.Core Isa.X86

theorem run_get {R s f n d b t l} (e : (Mop.get n d b).run R s f = some (t, l)) : ∃ y, b.val R s n = some (y, l) ∧ t = s.set d y := by
  simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨y, l'⟩, e1, e⟩ := e
  cases e
  exact ⟨y, e1, rfl⟩
/-- mov and movzx to a register: the source has k bits. -/
theorem get_does {m d w k b c sx} (hd : d < 16) (hw : w = 32 ∨ w = 64) (hk : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64) (le : k ≤ w) (hc : src k sx b = some c)
    (hm : ∀ x, b.read k = some x → semS m [.r d w, b] = assign (.r d w) false [b] x)
    (hx : ∀ μ, extra m [.r d w, b] μ = Shows.pushed μ ++ Shows.branch μ) : DoesS m [.r d w, b] (.get (k / 8) d c) := by
  intro R s σ nx t l u r wi ip e mv
  obtain ⟨y, v, rfl⟩ := run_get e
  obtain ⟨x, rx, rd, ex, lt⟩ := reads (nx := nx) r wi hk hc v
  refine ⟨_, by rw [hm x rx]; simp only [assign, one_mem, set_reg hd hw]; rfl, ?_⟩
  simp only [hx, pushed_load, Shows.branch, Mop.shows, List.append_nil, rd.shows']
  refine goal_move r rd hd ip ?_ mv.up rfl
  rw [ev_trunc _ _ _ hw, ex, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) le))]
theorem put_does {m : MemOp} {a r w} (hr : r < 16) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (hs : 8 * m.size = w) (ha : adr m = some a) :
    DoesS .mov [.mem m, .r r w] (.put m.size a r) := by
  intro R s σ nx t l u h wi ip e mv
  simp only [Mop.run] at e
  split at e <;> cases e
  next i =>
  have p := adr_at (nx := nx) h ha (fun _ => 0) fun _ => 0
  have wd : (Operand.mem m).width = some w := by rcases hw with rfl | rfl | rfl | rfl <;> simp [Operand.width, hs, okWidth]
  refine ⟨⟨some ⟨m.addr, m.size, 1, false, [(E.reg r).trunc w]⟩, [], [], [], [], .fall⟩, by
    open_sem; simp only [wd, read_r hr, Option.bind_eq_bind, Option.bind_some]; rfl, _, _, if_pos (by simp [Nat.mod_one]), ?_, ip, ?_, ?_, ?_⟩
  · refine ⟨⟨h.size.1, by rw [size_store]; exact h.size.2⟩, h.reg, ?_, h.flag, h.align⟩
    rw [← p] at i ⊢
    refine h.holds.store8 h.size.2 (by omega) (wi.write i) ?_
    rw [eval_trunc, lo_toNat (by omega), hs, h.low hr]; exact mod_twice ..
  · rw [← p]; rfl
  · exact allow_store mv.up (p ▸ i)
  · exact keeps_of (S := []) (fun _ _ => rfl) nofun
theorem lea_does {m : MemOp} {d a} (hd : d < 16) (ha : adr m = some a) : DoesS .lea [.r d 64, .mem m] (.lea d a) := by
  intro R s σ nx t l u h wi ip e mv
  cases e
  refine ⟨⟨none, [(d, m.addr)], [], [], [], .fall⟩, by open_sem; simp only [assign, set_reg hd (.inr rfl)]; rfl, ?_⟩
  rw [show ∀ μ, extra .lea [.r d 64, .mem m] μ = Shows.pushed μ ++ Shows.branch μ from fun _ => rfl, show (none : Option Access) = loadOf [] from rfl, pushed_load]
  exact goal_move h (reads_none (n := 0) (b := .imm 0) nofun) hd ip (adr_at h ha _ _) mv.up rfl
theorem near_does {m : MemOp} {d} (hd : d < 16) (ha : m.rel = true ∧ m.base = none ∧ m.index = none ∧ m.sym = none) :
    DoesS .lea [.r d 64, .mem m] (.near d m.disp.toNat) := by
  intro R s σ nx t l u h wi ip e mv
  cases e
  refine ⟨⟨none, [(d, m.addr)], [], [], [], .fall⟩, by open_sem; simp only [assign, set_reg hd (.inr rfl)]; rfl, ?_⟩
  rw [show ∀ μ, extra .lea [.r d 64, .mem m] μ = Shows.pushed μ ++ Shows.branch μ from fun _ => rfl, show (none : Option Access) = loadOf [] from rfl, pushed_load]
  refine goal_move h (reads_none (n := 0) (b := .imm 0) nofun) hd ip ?_ mv.up rfl
  simp only [MemOp.addr, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, ip]
  exact BitVec.toNat_add ..

theorem cmp_does {a b c} (ha : a < 16) (hc : src 64 true b = some c) : DoesS .cmp [.r a 64, b] (.cmp a c) := by
  intro R s σ nx t l u r wi ip e mv
  simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨y, l'⟩, v, e⟩ := e
  cases e
  obtain ⟨x, rx, rd, ex, lt⟩ := reads (nx := nx) (k := 64) r wi (by omega) hc v
  refine ⟨⟨loadOf [b], subFlags 64 (.reg a) x (.c 0) (.sub (.reg a) x), [], [], [], .fall⟩, by
    open_sem; simp only [binary, width_r ha (.inr rfl), read_r ha, rx, Option.bind_eq_bind, Option.bind_some, flagsOnly, one_mem]; rfl, ?_⟩
  rw [show ∀ μ, extra .cmp [.r a 64, b] μ = Shows.pushed μ ++ Shows.branch μ from fun _ => by cases b <;> rfl, pushed_load]
  simp only [Mop.shows, show c.shows 8 l' = _ from rd.shows']
  refine goal r rd [] nofun (by simp [subFlags, zs, Machine.flags]) nofun r.size.1 rfl ip mv.up rfl fun ρ e => ⟨fun _ _ => rfl, fun p q z => ?_⟩
  cases z
  rw [r.low ha, ← ex]
  refine ⟨BitVec.isLt _, BitVec.isLt _, ?_⟩
  simp only [Machine.flags, List.forall_mem_cons, compared_cf, compared_zf, compared_sf, compared_of, e]
  exact ⟨rfl, rfl, rfl, rfl, nofun⟩

/-- The condition on the flags of a comparison. -/
theorem holds {s σ} (r : Rel view s σ) {c k a b} (hc : cond c = some k) (f : s.flag = some (a, b)) (acc nx) :
    ev acc nx σ c.holds = W.ofBool (k.holds a b) := by
  obtain ⟨-, -, z⟩ := r.flag a b f
  have cf : σ.reg .cf = W.ofBool (a < b) := (z _ (by decide)).trans (by simp [compared, view])
  have zf : σ.reg .zf = W.ofBool (a = b) := (z _ (by decide)).trans (by simp [compared, Loc.zf, Loc.cf])
  cases c <;> cases hc <;> simp only [ev, CC.holds, flagNot, E.or, E.op1, E.op2, E.reg, E.eval, Core.Src.eval, Op.eval, cf, zf, Cond.holds] <;>
    rcases Nat.lt_trichotomy a b with h | h | h <;> simp [h, Nat.ne_of_lt, Nat.ne_of_gt, Nat.not_lt_of_lt, Nat.le_of_lt, Nat.not_le_of_lt, W.ofBool]
theorem pick_does {c k d r} (hd : d < 16) (hr : r < 16) (hc : cond c = some k) : DoesS (.cmov c) [.r d 64, .r r 64] (.pick k d (.reg r) (.reg d)) := by
  intro R s σ nx t l u h wi ip e mv
  simp only [Mop.run, Src.val, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at e
  obtain ⟨⟨a, b⟩, f, e⟩ := e
  cases e
  refine ⟨⟨none, [(d, .mux c.holds (.reg r) (.reg d))], [], [], [], .fall⟩, by
    open_sem; simp only [binary, width_r hd (.inr rfl), width_r hr (.inr rfl), read_r hd, read_r hr, Option.bind_eq_bind, Option.bind_some, assign,
      set_reg hd (.inr rfl)]; rfl, ?_⟩
  rw [show ∀ μ, extra (.cmov c) [.r d 64, .r r 64] μ = Shows.pushed μ ++ Shows.branch μ from fun _ => rfl, show (none : Option Access) = loadOf [] from rfl, pushed_load]
  refine goal_move h (reads_none (n := 0) (b := .imm 0) nofun) hd ip ?_ mv.up rfl
  show (if ev _ nx σ c.holds = 0 then σ.reg d else σ.reg r).toNat = _
  rw [holds h hc f, h.low hd, h.low hr]
  dsimp only
  cases k.holds a b <;> simp [W.ofBool, Nat.mod_eq_of_lt (BitVec.isLt _)]
theorem set_does {c k d} (hd : d < 16) (hc : cond c = some k) : DoesS (.set c) [.r d 8] (.setb k d) := by
  intro R s σ nx t l u h wi ip e mv
  simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨a, b⟩, f, e⟩ := e
  cases e
  refine ⟨⟨none, [(d, .or (((E.reg d).shr 8).shl 8) (c.holds.trunc 8))], [], [], [], .fall⟩, by
    open_sem; simp [Operand.width, hd, okWidth, assign, setReg, Nat.not_le.2 hd, oneMem, Operand.mem?, loadOf], ?_⟩
  rw [show ∀ μ, extra (.set c) [.r d 8] μ = Shows.pushed μ ++ Shows.branch μ from fun _ => rfl, show (none : Option Access) = loadOf [] from rfl, pushed_load]
  refine goal_move h (reads_none (n := 0) (b := .imm 0) nofun) hd ip ?_ mv.up rfl
  rw [E.or, ev_op2, Op.eval, BitVec.toNat_or, E.shl, ev_shl _ _ _ _ _ (by rw [ev_nat]; decide), E.shr, ev_shr _ _ _ _ _ (by rw [ev_nat]; decide),
    ev_nat, show ev _ nx σ (c.holds.trunc 8) = (ev _ nx σ c.holds).ext 0 8 from rfl, holds h hc f, h.low hd, show ev _ nx σ (.reg d) = σ.reg d from rfl]
  have := (σ.reg d).isLt
  generalize (σ.reg d).toNat = x at this
  have e : x >>> (BitVec.ofNat 64 8).toNat <<< (BitVec.ofNat 64 8).toNat % 2 ^ 64 = (x / 256) <<< 8 := by
    show x >>> 8 <<< 8 % 2 ^ 64 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]; rw [Nat.shiftLeft_eq]; omega
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt (by rw [ext_toNat]; exact Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
  dsimp only
  cases k.holds a b <;> rfl

end Small.X64
