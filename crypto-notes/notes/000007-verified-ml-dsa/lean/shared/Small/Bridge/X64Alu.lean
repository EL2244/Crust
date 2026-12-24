import Small.Bridge.X64Base
/-! Arithmetic, logic and shifts on general registers. -/
namespace Small.X64
open Bridge
open Isa Isa.Core Isa.X86

/-- What a scalar instruction shows. -/
def extra (m : SMn) (ops : List Operand) (μ : Micro) : List E :=
  let i : Instr := { mn := .s m, ops }
  Shows.bitMask i ++ Shows.stringStore i ++ Shows.division i ++ Shows.shiftCount i ++ Shows.highHalves i ++ Shows.pushed μ ++ Shows.branch μ
/-- Does for the instruction m on ops. -/
def DoesS (m : SMn) (ops : List Operand) (o : Mop) : Prop :=
  ∀ R s σ (nx : W) t l u, Rel view s σ → Within R s.mem.size → s.ip = nx.toNat → o.run R s s.flag = some (t, l) →
    Moves R o (s.reg 4) (t.reg 4) →
    ∃ μ, semS m ops = some μ ∧ Goal R { μ with leaks := μ.leaks ++ extra m ops μ } nx u s t σ (o.shows σ.rip.toNat l)
theorem DoesS.does {i : Instr} {m o} (h0 : i.mn = .s m) (hm : i.mask = 0) (h : DoesS m i.ops o) : Does view i o := by
  intro R s σ nx t l u a b c d e
  obtain ⟨μ, k, τ, x, g⟩ := h R s σ nx t l u a b c d e
  obtain ⟨mn, ops, mask, z, p, ev, vx, sees⟩ := i
  cases h0; cases hm
  refine ⟨_, τ, x, ?_, g⟩
  simp only [sem, Instr.effect, Instr.seenBy, k, Option.map_some]
  congr 3
  simp [Instr.shown, LeakRule.all, Machine.observer, LeakRule.shows, extra, Shows.prefetch, Shows.accessMask, Shows.predicate, Shows.urshr,
    Shows.dot, Shows.fmov, Shows.bitMask, Shows.stringStore, Shows.division, Shows.shiftCount, Shows.highHalves]

theorem Reads.shows' {R acc nx σ n b l} (r : Reads R acc nx σ n b l) : b.shows n l = ([(at_ acc nx σ).toNat, size acc, 0], []) := by
  simpa using r.shows []
theorem ev_op2 (acc nx σ o a b) : ev acc nx σ (.op2 o a b) = o.eval (ev acc nx σ a) (ev acc nx σ b) 0 := rfl
theorem ev_nat (acc nx σ n) : ev acc nx σ (.nat n) = .ofNat 64 n := rfl
theorem ev_shl (acc nx σ a b) (h : (ev acc nx σ b).toNat < 64) :
    (ev acc nx σ (.op2 .shl a b)).toNat = (ev acc nx σ a).toNat <<< (ev acc nx σ b).toNat % 2 ^ 64 := shl_toNat _ h 0
theorem ev_shr (acc nx σ a b) (h : (ev acc nx σ b).toNat < 64) :
    (ev acc nx σ (.op2 .shr a b)).toNat = (ev acc nx σ a).toNat >>> (ev acc nx σ b).toNat := shr_toNat _ h 0
macro "open_sem" : tactic => `(tactic| (delta semS; dsimp only))
theorem wide_iff {w : Nat} : wide w = true ↔ w = 32 ∨ w = 64 := by simp [wide]
theorem pushed_load (o : List Operand) (a b c d e) : Shows.pushed ⟨loadOf o, a, b, c, d, e⟩ = [] := by
  unfold Shows.pushed
  split
  · induction o with
    | nil => rfl
    | cons x r ih => cases x <;> first | exact ih ‹_› | rfl
  · rfl
theorem one_mem (d w : Nat) (o : Operand) : oneMem [.r d w, o] = true := by cases o <;> rfl
theorem set_reg {d w : Nat} (hd : d < 16) (hw : w = 32 ∨ w = 64) (v : E) : setReg d w v = (d, v.trunc w) := by
  unfold setReg; rw [if_neg (by omega), if_neg (by omega)]
theorem width_r {d w : Nat} (hd : d < 16) (hw : w = 32 ∨ w = 64) : (Operand.r d w).width = some w := by
  rcases hw with rfl | rfl <;> simp [Operand.width, hd, okWidth]
theorem read_r {d : Nat} (hd : d < 16) (w : Nat) : (Operand.r d w).read w = some ((E.reg d).trunc w) := by simp [Operand.read, hd]
theorem ev_trunc (acc nx σ) {w : Nat} (hw : w = 32 ∨ w = 64) (e : E) : (ev acc nx σ (e.trunc w)).toNat = (ev acc nx σ e).toNat % 2 ^ w := by
  rw [ev, eval_trunc, lo_toNat (by omega)]
theorem ev_reg {s σ} (h : Rel view s σ) (acc nx) {d w : Nat} (hd : d < 16) (hw : w = 32 ∨ w = 64) :
    (ev acc nx σ ((E.reg d).trunc w)).toNat = s.reg d % 2 ^ w := by rw [ev_trunc _ _ _ hw, h.low hd]; rfl
theorem run_alu {R s f op w d a b t l} (e : (Mop.alu op w d a b).run R s f = some (t, l)) : ∃ y l', b.val R s (w / 8) = some (y, l') ∧
    t = { s.set d (op.eval w (s.reg a % 2 ^ w) y) with flag := none } ∧ l = l' ++ op.leak w (s.reg a % 2 ^ w) y := by
  simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨y, l'⟩, e1, e⟩ := e
  dsimp only at e
  split at e <;> cases e
  exact ⟨y, l', e1, rfl, rfl⟩
theorem mod_twice (a w : Nat) : a % 2 ^ w % 2 ^ w = a % 2 ^ w := Nat.mod_mod ..

/-- add, sub, and, or, xor. -/
theorem two {m op d w b o} {g : Op} {f : Nat → E → E → E × List (Loc × E)} (hm : semS m [.r d w, b] = binary (.r d w) b true f)
    (hx : ∀ μ, extra m [.r d w, b] μ = Shows.pushed μ ++ Shows.branch μ)
    (hf : ∀ a b, (f w a b).1 = .op2 g a b ∧ ∀ x ∈ (f w a b).2.map (·.1), x ∈ Machine.flags)
    (hg : ∀ x y z : W, w ≤ 64 → (g.eval x y z).toNat % 2 ^ w = op.eval w (x.toNat % 2 ^ w) (y.toNat % 2 ^ w))
    (hl : ∀ x y, op.leak w x y = []) (h : alu op d w b = some o) : DoesS m [.r d w, b] o := by
  intro R s σ nx t l u r wi ip e mv
  unfold alu at h
  split at h <;> try cases h
  next k =>
  obtain ⟨hd, hw⟩ := k
  rw [wide_iff] at hw
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨y, l', v, rfl, rfl⟩ := run_alu e
  obtain ⟨x, rx, rd, ex, lt⟩ := reads (nx := nx) r wi (by omega) hc v
  refine ⟨_, by rw [hm]; simp only [binary, width_r hd hw, read_r hd, rx, Option.bind_eq_bind, Option.bind_some, assign, one_mem, set_reg hd hw]; rfl, ?_⟩
  simp only [hx, pushed_load, Shows.branch, Mop.shows, hl, List.append_nil, rd.shows', ite_self]
  refine goal_set r rd hd ip ?_ ?_ mv.up rfl
  · rw [List.append_nil]; exact (hf _ _).2
  rw [ev_trunc _ _ _ hw, (hf _ _).1, ev_op2, hg _ _ _ (by omega), ex, Nat.mod_eq_of_lt lt, ev_reg r _ _ hd hw, mod_twice]
theorem add_does {d w b o} (h : alu .add d w b = some o) : DoesS .add [.r d w, b] o :=
  two (g := .add) rfl (fun _ => by cases b <;> rfl) (fun _ _ => ⟨rfl, by simp [addFlags, zs, Machine.flags]⟩) (fun x y _ k => add_mod k x y) (fun _ _ => rfl) h
theorem sub_does {d w b o} (h : alu .sub d w b = some o) : DoesS .sub [.r d w, b] o :=
  two (g := .sub) rfl (fun _ => by cases b <;> rfl) (fun _ _ => ⟨rfl, by simp [subFlags, zs, Machine.flags]⟩) (fun x y _ k => sub_mod k x y) (fun _ _ => rfl) h
theorem and_does {d w b o} (h : alu .and d w b = some o) : DoesS .and [.r d w, b] o :=
  two (g := .and) rfl (fun _ => by cases b <;> rfl) (fun _ _ => ⟨rfl, by simp [logicFlags, zs, Machine.flags]⟩) (fun x y _ _ => and_mod x y) (fun _ _ => rfl) h
theorem or_does {d w b o} (h : alu .or d w b = some o) : DoesS .or [.r d w, b] o :=
  two (g := .or) rfl (fun _ => by cases b <;> rfl) (fun _ _ => ⟨rfl, by simp [logicFlags, zs, Machine.flags]⟩) (fun x y _ _ => or_mod x y) (fun _ _ => rfl) h
theorem xor_does {d w b o} (h : alu .xor d w b = some o) : DoesS .xor [.r d w, b] o :=
  two (g := .xor) rfl (fun _ => by cases b <;> rfl) (fun _ _ => ⟨rfl, by simp [logicFlags, zs, Machine.flags]⟩) (fun x y _ _ => xor_mod x y) (fun _ _ => rfl) h

theorem not_does {d w} (hd : d < 16) (hw : w = 32 ∨ w = 64) : DoesS .not [.r d w] (.alu .xor w d d (.imm (2 ^ 64 - 1))) := by
  intro R s σ nx t l u r wi ip e mv
  obtain ⟨y, l', v, rfl, rfl⟩ := run_alu e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj v)
  refine ⟨_, by rw [show semS .not [.r d w] = unary (.r d w) fun _ a => (a.not, []) from rfl]; simp only [unary, width_r hd hw, read_r hd, Option.bind_eq_bind, Option.bind_some, assign, set_reg hd hw]; rfl, ?_⟩
  rw [show ∀ μ, extra .not [.r d w] μ = Shows.pushed μ ++ Shows.branch μ from fun _ => rfl, pushed_load]
  refine goal_set (fl := []) (undef := []) r (reads_none (n := 0) (b := .imm 0) nofun) hd ip nofun ?_ mv.up rfl
  rw [ev_trunc _ _ _ hw, show 8 * (w / 8) = w by omega]
  rw [E.not, E.xor, ev_op2, Op.eval, xor_mod, ev_reg r _ _ hd hw, mod_twice]; rfl
theorem ev_high (acc nx σ e) : (ev acc nx σ (E.shr e 32)).toNat = (ev acc nx σ e).toNat / 2 ^ 32 :=
  (ev_shr _ _ _ _ _ (by rw [ev_nat]; decide)).trans (Nat.shiftRight_eq_div_pow _ 32)
theorem imul_does {d a w b c sx} {ops : List Operand} (hd : d < 16) (ha : a < 16) (hw : w = 32 ∨ w = 64) (hc : src w sx b = some c)
    (hm : semS .imul ops = imulTo (.r d w) (.r a w) b)
    (hx : ∀ μ, extra .imul ops μ = ((if w = 64 then [Operand.r a w, b].filterMap (·.read 64) else []).map (·.shr 32) ++ Shows.pushed μ) ++ Shows.branch μ) :
    DoesS .imul ops (.alu .mul w d a c) := by
  intro R s σ nx t l u r wi ip e mv
  obtain ⟨y, l', v, rfl, rfl⟩ := run_alu e
  obtain ⟨x, rx, rd, ex, lt⟩ := reads (nx := nx) r wi (by omega) hc v
  have om : oneMem [.r d w, .r a w, b] = true := by cases b <;> rfl
  have w16 : ¬ w < 16 := by omega
  refine ⟨_, by
    rw [hm]
    simp only [imulTo, width_r hd hw, read_r ha, rx, Option.bind_eq_bind, Option.bind_some, assign, om, set_reg hd hw, w16, Operand.mem?]
    rfl, ?_⟩
  simp only [hx, pushed_load, Shows.branch, Mop.shows, rd.shows, List.append_nil, show loadOf [.r a w, b] = loadOf [b] from rfl]
  refine goal_set r rd hd ip (by simp [Machine.flags]) ?_ mv.up ?_
  · rw [ev_trunc _ _ _ hw]
    rw [ev_op2, Op.eval, mul_mod (by omega), ex, Nat.mod_eq_of_lt lt, ev_reg r _ _ ha hw, mod_twice]
  · rcases hw with rfl | rfl
    · rfl
    · simp only [if_true, List.filterMap_cons, read_r ha, rx, List.filterMap_nil, List.map_cons, List.map_nil, List.nil_append, ev_high, ex,
        ev_reg r _ _ ha (.inr rfl)]
      rfl

theorem shifted {op : Alu} {k : X86.Shift} (h : op = .shl ∧ k = .shl ∨ op = .shr ∧ k = .shr ∨ op = .rol ∧ k = .rol) {w n : Nat}
    (hw : w = 32 ∨ w = 64) (h0 : 0 < n) (hn : n < w) (acc nx σ) {e : E} {a : Nat} (he : (ev acc nx σ e).toNat = a) (ha : a < 2 ^ w) :
    (ev acc nx σ (k.value w e n)).toNat % 2 ^ w = op.eval w a n := by
  have n1 : (BitVec.ofNat 64 n).toNat = n := nat_toNat (by omega)
  have n2 : (BitVec.ofNat 64 (w - n)).toNat = w - n := nat_toNat (by omega)
  have l : (ev acc nx σ (e.shl n)).toNat % 2 ^ w = a <<< n % 2 ^ w := by
    rw [E.shl, ev_shl _ _ _ _ _ (by rw [ev_nat]; omega), ev_nat, n1, he, mod_mod_pow (by omega)]
  have r (j : Nat) (hj : (BitVec.ofNat 64 j).toNat = j) (lt : j < 64) : (ev acc nx σ (e.shr j)).toNat % 2 ^ w = a >>> j := by
    rw [E.shr, ev_shr _ _ _ _ _ (by rw [ev_nat]; omega), ev_nat, hj, he, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le a j) ha)]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Alu.eval, Nat.mod_eq_of_lt hn, X86.Shift.value]
  · exact l
  · exact r n n1 (by omega)
  · rw [← l, ← r _ n2 (by omega)]; exact or_mod _ _
variable {op : Alu} {k : X86.Shift} {m : SMn} (h : m = .shl ∧ op = .shl ∧ k = .shl ∨ m = .shr ∧ op = .shr ∧ k = .shr ∨ m = .rol ∧ op = .rol ∧ k = .rol)
include h
theorem shift_imm {d w} {c : W} (h0 : c.toNat % w = 0 → w = 64) (hd : d < 16) (hw : w = 32 ∨ w = 64) : DoesS m [.r d w, .imm c] (.alu op w d d (.imm c.toNat)) := by
  intro R s σ nx t l u r wi ip e mv
  have hm : semS m [.r d w, .imm c] = X86.shift k [.r d w, .imm c] := by rcases h with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> rfl
  have h' : op = .shl ∧ k = .shl ∨ op = .shr ∧ k = .shr ∨ op = .rol ∧ k = .rol := h.imp (·.2) (·.imp (·.2) (·.2))
  have rn : Reads R none nx σ 0 (.imm 0) [] := reads_none nofun
  have lt (w) : s.reg d % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨y, l', v, rfl, rfl⟩ := run_alu e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj v)
  have hx : ∀ μ, extra m [.r d w, .imm c] μ = Shows.pushed μ ++ Shows.branch μ := fun _ => by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have sh : ∀ l, (Mop.alu op w d d (.imm c.toNat)).shows σ.rip.toNat l = [σ.rip.toNat, 0, 0, 0] := fun _ => by
    rcases h' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have cw : 2 ^ countBits w = w := by rcases hw with rfl | rfl <;> rfl
  have ee : ∀ a, op.eval w a (c.toNat % 2 ^ (8 * (w / 8))) = op.eval w a (c.toNat % w) := fun a => by
    have : c.toNat % 2 ^ (8 * (w / 8)) % w = c.toNat % w % w := by rcases hw with rfl | rfl <;> omega
    rcases h' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [Alu.eval, this]
  rw [ee] at mv ⊢
  rw [sh, hm]
  by_cases z : c.toNat % w = 0
  · obtain rfl := h0 z
    refine ⟨{}, by simp only [X86.shift, shiftImm, width_r hd hw, read_r hd, Option.bind_eq_bind, Option.bind_some, cw, z]; rfl, ?_⟩
    have : op.eval 64 (s.reg d % 2 ^ 64) (c.toNat % 64) = s.reg d := by
      have := (σ.reg d).isLt
      rw [z, r.low hd, Nat.mod_eq_of_lt this]
      rcases h' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Alu.eval, Nat.mod_eq_of_lt this, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt this]
    rw [this] at mv ⊢
    rw [hx]
    refine goal r rn [] nofun nofun nofun ((size_set ..).trans r.size.1) rfl ip mv.up rfl fun ρ _ => ⟨fun x _ => ?_, nofun⟩
    refine (reg_set r.size.1 (by omega) _ x).trans ?_
    split
    · next q => rw [q]; rfl
    · rfl
  · have lw : c.toNat % w < w := Nat.mod_lt _ (by omega)
    have : ∃ fl ud, (∀ x ∈ fl.map (·.1) ++ ud, x ∈ Machine.flags) ∧ X86.shift k [.r d w, .imm c] =
        some ⟨none, (d, (k.value w ((E.reg d).trunc w) (c.toNat % w)).trunc w) :: fl, ud, [], [], .fall⟩ := by
      simp only [X86.shift, shiftImm, width_r hd hw, read_r hd, Option.bind_eq_bind, Option.bind_some, cw, assign, set_reg hd hw,
        beq_iff_eq, z, Bool.and_eq_true, false_and, if_false, Bool.or_eq_true, decide_eq_true_eq, Nat.not_le.2 lw, or_self]
      split
      · exact ⟨_, _, by cases k <;> simp [zs, Machine.flags], rfl⟩
      · exact ⟨_, _, by cases k <;> simp [zs, Machine.flags], rfl⟩
    obtain ⟨fl, ud, a, b⟩ := this
    refine ⟨_, b, ?_⟩
    rw [hx, show (none : Option Access) = loadOf [] from rfl, pushed_load]
    refine goal_set r rn hd ip a ?_ mv.up rfl
    rw [ev_trunc _ _ _ hw]
    exact shifted h' hw (by omega) lw _ _ _ (ev_reg r _ _ hd hw) (lt w)
theorem shift_cl {d w} (h0 : op = .rol → w = 64) (hd : d < 16) (hw : w = 32 ∨ w = 64) : DoesS m [.r d w, .r 1 8] (.alu op w d d (.reg 1)) := by
  intro R s σ nx t l u r wi ip e mv
  have hm : semS m [.r d w, .r 1 8] = X86.shift k [.r d w, .r 1 8] := by rcases h with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> rfl
  have h' : op = .shl ∧ k = .shl ∨ op = .shr ∧ k = .shr ∨ op = .rol ∧ k = .rol := h.imp (·.2) (·.imp (·.2) (·.2))
  have rn : Reads R none nx σ 0 (.imm 0) [] := reads_none nofun
  have lt (w) : s.reg d % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨y, l', v, rfl, rfl⟩ := run_alu e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj v)
  have cn : (ev none nx σ ((E.reg 1).ext 0 (countBits w))).toNat = s.reg 1 % 2 ^ (8 * (w / 8)) % w := by
    refine (ext_toNat _ _ _).trans ?_
    rw [r.low (show 1 < 16 by decide)]
    rcases hw with rfl | rfl <;> simp only [countBits, E.eval, E.reg, Core.Src.eval] <;> simp <;> omega
  have lw : s.reg 1 % 2 ^ (8 * (w / 8)) % w < 64 := by have := Nat.mod_lt (s.reg 1 % 2 ^ (8 * (w / 8))) (show 0 < w by omega); omega
  have hx : ∀ μ, extra m [.r d w, .r 1 8] μ = ([(E.reg 1).ext 0 (countBits w)] ++ Shows.pushed μ) ++ Shows.branch μ := fun _ => by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [extra, Shows.bitMask, Shows.stringStore, Shows.division, Shows.shiftCount, Shows.highHalves, width_r hd hw]
  have : ∃ v, k.varValue w ((E.reg d).trunc w) (.reg rcx) = some v ∧
      (ev none nx σ v).toNat % 2 ^ w = op.eval w (s.reg d % 2 ^ w) (s.reg 1 % 2 ^ (8 * (w / 8))) := by
    have er := ev_reg r none nx hd hw
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, rfl, ?_⟩
      rw [Alu.eval, ev_shl _ _ _ _ _ (cn ▸ lw), er, mod_mod_pow (by omega)]; exact cn ▸ rfl
    · refine ⟨_, rfl, ?_⟩
      rw [Alu.eval, ev_shr _ _ _ _ _ (cn ▸ lw), er, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (lt w))]; exact cn ▸ rfl
    · obtain rfl := h0 rfl
      refine ⟨_, rfl, ?_⟩
      refine (Nat.mod_eq_of_lt (BitVec.isLt _)).trans ?_
      have cn' : (ev none nx σ ((E.reg rcx).ext 0 (countBits 64))).toNat = _ := cn
      rw [ev_op2, Op.eval, BitVec.toNat_rotateLeft, er, cn']
      simp only [Nat.mod_mod, Alu.eval]
  obtain ⟨v, a, b⟩ := this
  have w32 : ¬ w < 32 := by omega
  refine ⟨_, by
    rw [hm]
    simp only [X86.shift, shiftCl, width_r hd hw, read_r hd, Option.bind_eq_bind, Option.bind_some, a, assign, set_reg hd hw, w32]
    rfl, ?_⟩
  have sh : (Mop.alu op w d d (.reg 1)).shows σ.rip.toNat ([] ++ op.leak w (s.reg d % 2 ^ w) (s.reg 1 % 2 ^ (8 * (w / 8)))) =
      [σ.rip.toNat, 0, 0, 0, s.reg 1 % 2 ^ (8 * (w / 8)) % w] := by rcases h' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  rw [hx, sh, pushed_load]
  refine goal_set (fl := []) r rn hd ip (by simp [Machine.flags]) ?_ mv.up (congrArg (fun x => [x]) cn)
  exact (ev_trunc _ _ _ hw _).trans b
theorem shift_does {d w c o} (hs : shift op d w c = some o) : DoesS m [.r d w, c] o := by
  cases c with
  | imm c =>
    obtain ⟨a, hs⟩ := Option.ite_none_right_eq_some.1 hs
    rw [← Option.some.inj hs]; exact shift_imm h a.2.2 a.1 (wide_iff.1 a.2.1)
  | r n b =>
    obtain ⟨⟨⟨rfl, rfl⟩, a⟩, hs'⟩ := Option.ite_none_right_eq_some.1 hs
    rw [← Option.some.inj hs']; exact shift_cl h a.2.2 a.1 (wide_iff.1 a.2.1)
  | _ => cases hs

end Small.X64
