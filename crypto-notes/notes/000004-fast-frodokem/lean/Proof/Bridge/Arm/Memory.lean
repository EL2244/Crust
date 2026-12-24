import Proof.Bridge.Arm.Base

/-! # Loads and stores -/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core Isa.A64 Isa.A64.Decode FrodoAsm.Arm trace_event

variable {s : ArmState} {t : State}

theorem word_at (m : Mem) (a : W) {size i : Nat} (h : 8 * i + 8 ≤ size) :
    m.word a size i = BitVec.ofNat 64 (load_nat (a + BitVec.ofNat 64 (8 * i)) 8 m) := by
  rw [Mem.word, readNat_eq, Nat.min_eq_left (by omega)]

theorem word_first (m : Mem) (a : W) {k l : Nat} (h : 8 * l + 8 ≤ k) :
    m.word a k l = m.word a (2 * k) l := by
  rw [word_at _ _ h, word_at _ _ (by omega)]

theorem word_second (m : Mem) (a : W) {k l : Nat} (h : l < k) :
    m.word (a + BitVec.ofNat 64 (8 * k)) (8 * k) l = m.word a (2 * (8 * k)) (k + l) := by
  rw [word_at _ _ (by omega), word_at _ _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem write_write (m : Mem) (a : W) (ws vs : List W) {k : Nat} (hk : 8 * ws.length = k) (h : k < 64) :
    (m.write a k ws).write (a + BitVec.ofNat 64 k) k vs = m.write a (2 * k) (ws ++ vs) := by
  funext x
  have e : (x - (a + BitVec.ofNat 64 k)).toNat = ((x - a).toNat + (2 ^ 64 - k)) % 2 ^ 64 := by bv_omega
  have := (x - a).isLt
  simp only [Mem.write, e]
  generalize (x - a).toNat = j at *
  by_cases c : j < k
  · rw [ite_eq_right (by omega), ite_eq_left c, ite_eq_left (by omega)]
    simp only [byteOf, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show j / 8 < ws.length by omega)]
  · rw [show (j + (2 ^ 64 - k)) % 2 ^ 64 = j - k by omega, ite_eq_right c]
    by_cases d : j < 2 * k
    · rw [ite_eq_left (by omega), ite_eq_left d]
      simp only [byteOf, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (show ws.length ≤ j / 8 by omega),
        show (j - k) / 8 = j / 8 - ws.length by omega, show (j - k) % 8 = j % 8 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right d]

/-- What an access through the stack pointer requires. -/
theorem required (R : Rel s t) {n : BitVec 5}
    (h : Nat.beq n.toNat 31 = true → aligned 16 (s.registers 31)) (ld : Nat → W) :
    ((Addr.eval.req (orSp n)).map (E.eval (fun _ => 0) s.PC t.reg ld)).all (· != 0) = true := by
  by_cases c : n = 31
  · subst c
    have e : t.reg spLoc &&& 15 = 0 := by
      rw [show t.reg spLoc = s.registers 31 from (R.gpr 31).symm]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 4).trans (h rfl)
    show (W.ofBool (decide (t.reg spLoc &&& 15 = 0)) != 0 && true) = true
    rw [e]; rfl
  · have : (orSp n == 32) = false := by clear h; revert n; decide
    simp [Addr.eval.req, this]

/-- The state is `Wild`, or the stack pointer is as the instruction needs it. -/
theorem wild_or (n : Term.Ins) (s : ArmState) :
    Wild n.rel s ∨ (n.sp = true → aligned 16 (s.registers 31)) := by
  by_cases al : n.sp = true → aligned 16 (s.registers 31)
  · exact .inr al
  · exact .inl ⟨fun e => al fun _ => e, fun _ h => absurd h al⟩

theorem sim_load {parts : List Term.Micro} {i : Instr} {addr : E} {size : Nat}
    {sets : List (Loc × E)} {n : BitVec 5}
    (hm : Instr.effect i = some
      { acc := some { addr, size, load := true }, sets, require := Addr.eval.req (orSp n) })
    (h : ∀ s t, Rel s t → ∃ a x q, val s t addr = a ∧
      parts.foldl Term.Micro.step s = ⟨s.PC, x, q, s.z, s.memory, Loads a size :: s.events⟩ ∧
        Regs x q s.z (setAll t.reg (sets.map fun p =>
          (p.1, p.2.eval (fun _ => 0) s.PC t.reg (Mem.word s.memory a size))))) :
    Sim (Term.Ins.mk (Nat.beq n.toNat 31) parts).rel i := by
  refine ⟨_, hm, fun s t u R => (wild_or _ s).imp_right fun al => ?_⟩
  obtain ⟨a, x, q, rfl, hr, hR⟩ := h s t R
  rw [R.mem] at hR
  refine ⟨⟨_, t.mem, s.PC⟩, ⟨t.rip, val s t addr, size, false, []⟩, ?_, _, fun _ => hr.symm,
    hR.rel' R.mem, rfl, rfl⟩
  simp only [Micro.step, required R al, Nat.mod_one, List.map_nil, List.append_nil]
  rfl

theorem sim_store {parts : List Term.Micro} {i : Instr} {addr v : E} {size : Nat} {vs : List E}
    {sets : List (Loc × E)} {n : BitVec 5}
    (hm : Instr.effect i = some
      { acc := some { addr, size, store := v :: vs }, sets, require := Addr.eval.req (orSp n) })
    (h : ∀ s t, Rel s t → ∃ a x, val s t addr = a ∧
      parts.foldl Term.Micro.step s = ⟨s.PC, x, s.vregs, s.z,
        Mem.write s.memory a size ((v :: vs).map (val s t)), Stores a size :: s.events⟩ ∧
        Regs x s.vregs s.z (setAll t.reg (sets.map fun p => (p.1, val s t p.2)))) :
    Sim (Term.Ins.mk (Nat.beq n.toNat 31) parts).rel i := by
  refine ⟨_, hm, fun s t u R => (wild_or _ s).imp_right fun al => ?_⟩
  obtain ⟨a, x, rfl, hr, hR⟩ := h s t R
  refine ⟨⟨_, _, s.PC⟩, ⟨t.rip, val s t addr, size, true, []⟩, ?_, _, fun _ => hr.symm, hR.rel, rfl, rfl⟩
  simp only [Micro.step, required R al, Nat.mod_one, List.map_nil, List.append_nil, R.mem]
  rfl

theorem toNat_ne {d e : BitVec 5} (h : d ≠ e) : (d.toNat == e.toNat) = false :=
  beq_eq_false_iff_ne.2 fun c => h (BitVec.eq_of_toNat_eq c)

theorem one_nodup (d : Nat) : (¬ ([d].filter (· != 31)).Nodup) = False :=
  eq_false fun c => c ((List.pairwise_singleton _ d).filter _)

theorem two_nodup {d e : BitVec 5} (h : d ≠ e) :
    (¬ ([d.toNat, e.toNat].filter (· != 31)).Nodup) = False :=
  eq_false fun c => c (List.Pairwise.filter _ (by simpa using mt BitVec.eq_of_toNat_eq h))

theorem first_q (m : Mem) (a : W) (l : Nat) (h : l < 2 := by decide) :
    (BitVec.ofNat 128 (load_nat a 16 m)).extractLsb' (64 * l) 64 = m.word a (2 * 16) l :=
  (lane_load m a 16 l (by omega)).trans (word_first m a (by omega))

theorem second_q (m : Mem) (a : W) (l : Nat) (h : l < 2 := by decide) :
    (BitVec.ofNat 128 (load_nat (a + BitVec.ofNat 64 16) 16 m)).extractLsb' (64 * l) 64 =
      m.word a (2 * 16) (2 + l) :=
  (lane_load m _ 16 l (by omega)).trans (word_second m a (k := 2) h)

theorem first_d (m : Mem) (a : W) : BitVec.ofNat 64 (load_nat a 8 m) = m.word a 16 0 :=
  (word_zero m a 8).symm.trans (word_first m a (by decide))

theorem second_d (m : Mem) (a : W) :
    BitVec.ofNat 64 (load_nat (a + BitVec.ofNat 64 8) 8 m) = m.word a 16 1 :=
  (word_at m a (size := 16) (i := 1) (by decide)).symm

/-- The effect of an access. -/
local macro "access" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  arm_effect [loadInto, storeFrom, Addr.eval, Addr.writes, Addr.base, base_sp, loc_sp, lt32, BEq.rfl,
    Nat.reduceBEq, Nat.reduceMul, Nat.reduceDiv, Bool.or_true, Bool.true_or, Bool.true_and,
      Bool.or_self, List.nil_append, $ts,*])

/-- The parts of an access, run on the state `s`. -/
local macro "steps" s:ident t:ident R:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro $s $t $R
  simp only [Term.Mode.at, Term.Mode.back, List.foldl, Term.Micro.step, Term.putx, Term.putq, Term.putm,
    Term.access, ite_true, ite_false, Bool.false_eq_true, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_zero, Nat.zero_add, List.map_append,
    setAll_append, $ts,*]))

theorem val_off (R : Rel s t) (n : BitVec 5) {o : W} {k : Int} (h : BitVec.ofInt 64 k = o) :
    val s t ((E.reg (gloc n)).add (.c (.ofInt 64 k))) = s.registers n + o := by
  arm_values R [h]

/-- The base register written back. -/
theorem back (R : Rel s t) (n : BitVec 5) {o : W} {k : Int} (h : BitVec.ofInt 64 k = o) (ld : Nat → W) :
    Regs (upd s.registers n (s.registers n + o)) s.vregs s.z (setAll t.reg
      [(gloc n, ((E.reg (gloc n)).add (.c (.ofInt 64 k))).eval (fun _ => 0) s.PC t.reg ld)]) :=
  R.regs.setx n (by arm_values R [h])

theorem lane_q (R : Rel s t) (r : BitVec 5) (l : Nat) (h : l < 2) :
    val s t (lane r.toNat l) = (s.vregs r).extractLsb' (64 * l) 64 := (R.vec r l h).symm

theorem store_x (R : Rel s t) {r : BitVec 5} (h : r ≠ 31#5) (m : Mem) (a : W) :
    store64 a (s.registers r) m = m.write a 8 [val s t (zreg r)] := by
  rw [val, eval_x R h]; exact write_word m a _

theorem store_q (R : Rel s t) (r : BitVec 5) (m : Mem) (a : W) :
    store128 a (s.vregs r) m =
      m.write a 16 [val s t (lane r.toNat 0), val s t (lane r.toNat 1)] := by
  rw [lane_q R r 0 (by decide), lane_q R r 1 (by decide)]
  refine write_lanes m a _ fun l h => ?_
  have : l = 0 ∨ l = 1 := by omega
  rcases this with rfl | rfl <;> rfl

theorem store_d (R : Rel s t) (r : BitVec 5) (m : Mem) (a : W) :
    store64 a ((s.vregs r).extractLsb' (64 * 0) 64) m = m.write a 8 [val s t (lane r.toNat 0)] := by
  rw [lane_q R r 0 (by decide)]; exact write_word m a _

theorem low_d (v : W) : (v.setWidth 128).extractLsb' 0 64 = v ∧
    (v.setWidth 128).extractLsb' 64 64 = 0 := by
  constructor <;> ext k hk <;> simp [BitVec.getLsbD_of_ge, hk, show k < 128 by omega]

section
variable {d e n : BitVec 5} {o : W} {k : Int} (h : BitVec.ofInt 64 k = o)
include h

theorem ldx_off (hd : d ≠ 31#5) : Sim (Term.Ins.one false .ldx 8 d n .imm o).rel
    (plain (.ld 8 false true d.toNat (.off (orSp n) k))) := by
  apply sim_load
  · access [List.map, List.mapM_cons, List.mapM_nil, one_nodup, List.flatten_singleton, wr_x hd]
  steps s t R []
  exact ⟨_, _, _, val_off R n h, rfl, R.regs.setx d (word_zero ..).symm⟩

theorem ldx_post (hd : d ≠ 31#5) (hn : d ≠ n) : Sim (Term.Ins.one false .ldx 8 d n .post o).rel
    (plain (.ld 8 false true d.toNat (.post (orSp n) k))) := by
  have e : (d.toNat == orSp n) = false := by clear h; revert d n; decide
  apply sim_load
  · access [List.map, List.mapM_cons, List.mapM_nil, one_nodup, List.flatten_singleton, List.any, e, wr_x hd]
  steps s t R [upd_ne _ _ _ _ hn.symm]
  exact ⟨_, _, _, eval_sp R n _ _ _, congrArg (ArmState.mk _ · _ _ _ _) (upd_comm _ _ _ _ _ hn),
    (back R n h _).setx d (word_zero ..).symm⟩

theorem stx_off (hd : d ≠ 31#5) : Sim (Term.Ins.one true .stx 8 d n .imm o).rel
    (plain (.st 8 d.toNat (.off (orSp n) k))) := by
  apply sim_store
  · access []
  steps s t R []
  exact ⟨_, _, val_off R n h, congrArg (ArmState.mk _ _ _ _ · _) (store_x R hd ..), R.regs⟩

theorem ldpx_off (hd : d ≠ 31#5) (he : e ≠ 31#5) (hn : d ≠ n) (hde : d ≠ e) :
    Sim (Term.Ins.two false .ldx 8 d e n .imm o).rel
      (plain (.ldp 8 d.toNat e.toNat (.off (orSp n) k))) := by
  apply sim_load
  · access [List.map, List.mapM_cons, List.mapM_nil, two_nodup hde, toNat_ne hde, List.flatten_cons,
      List.flatten_nil, wr_x hd, wr_x he]
  steps s t R [upd_ne _ _ _ _ hn.symm]
  exact ⟨_, _, _, val_off R n h, rfl, (R.regs.setx d (first_d ..)).setx e (second_d ..)⟩

theorem stpx_off (hd : d ≠ 31#5) (he : e ≠ 31#5) : Sim (Term.Ins.two true .stx 8 d e n .imm o).rel
    (plain (.stp 8 d.toNat e.toNat (.off (orSp n) k))) := by
  apply sim_store
  · access []
  steps s t R []
  refine ⟨_, _, val_off R n h, congrArg (ArmState.mk _ _ _ _ · _) ?_, R.regs⟩
  rw [store_x R hd, store_x R he]
  exact write_write _ _ [_] [_] (k := 8) rfl (by decide)

theorem ldq_off : Sim (Term.Ins.one false .ldq 16 d n .imm o).rel
    (plain (.vldr 16 d.toNat (.off (orSp n) k))) := by
  apply sim_load
  · access []
  steps s t R []
  exact ⟨_, _, _, val_off R n h, rfl, R.regs.setq d _
    (lane_load _ _ 16 0 (by decide)) (lane_load _ _ 16 1 (by decide))⟩

theorem ldq_post : Sim (Term.Ins.one false .ldq 16 d n .post o).rel
    (plain (.vldr 16 d.toNat (.post (orSp n) k))) := by
  apply sim_load
  · access []
  steps s t R []
  exact ⟨_, _, _, eval_sp R n _ _ _, rfl, (back R n h _).setq d _
    (lane_load _ _ 16 0 (by decide)) (lane_load _ _ 16 1 (by decide))⟩

theorem stq_off : Sim (Term.Ins.one true .stq 16 d n .imm o).rel
    (plain (.vstr 16 d.toNat (.off (orSp n) k))) := by
  apply sim_store
  · access []
  steps s t R []
  exact ⟨_, _, val_off R n h, congrArg (ArmState.mk _ _ _ _ · _) (store_q R ..), R.regs⟩

theorem ldpq_off (hde : d ≠ e) : Sim (Term.Ins.two false .ldq 16 d e n .imm o).rel
    (plain (.vldp 16 d.toNat e.toNat (.off (orSp n) k))) := by
  apply sim_load
  · access [toNat_ne hde]
  steps s t R []
  exact ⟨_, _, _, val_off R n h, rfl,
    (R.regs.setq d _ (first_q _ _ 0) (first_q _ _ 1)).setq e _ (second_q _ _ 0) (second_q _ _ 1)⟩

theorem stpq_off : Sim (Term.Ins.two true .stq 16 d e n .imm o).rel
    (plain (.vstp 16 d.toNat e.toNat (.off (orSp n) k))) := by
  apply sim_store
  · access []
  steps s t R []
  refine ⟨_, _, val_off R n h, congrArg (ArmState.mk _ _ _ _ · _) ?_, R.regs⟩
  rw [store_q R d, store_q R e]
  exact write_write _ _ [_, _] [_, _] (k := 16) rfl (by decide)

theorem ldpq_post (hde : d ≠ e) : Sim (Term.Ins.two false .ldq 16 d e n .post o).rel
    (plain (.vldp 16 d.toNat e.toNat (.post (orSp n) k))) := by
  apply sim_load
  · access [toNat_ne hde]
  steps s t R []
  exact ⟨_, _, _, eval_sp R n _ _ _, rfl,
    ((back R n h _).setq d _ (first_q _ _ 0) (first_q _ _ 1)).setq e _
    (second_q _ _ 0) (second_q _ _ 1)⟩

theorem stpq_post : Sim (Term.Ins.two true .stq 16 d e n .post o).rel
    (plain (.vstp 16 d.toNat e.toNat (.post (orSp n) k))) := by
  apply sim_store
  · access []
  steps s t R []
  refine ⟨_, _, eval_sp R n _ _ _, congrArg (ArmState.mk _ _ _ _ · _) ?_, back R n h _⟩
  rw [store_q R d, store_q R e]
  exact write_write _ _ [_, _] [_, _] (k := 16) rfl (by decide)

theorem ldpd_off (hde : d ≠ e) : Sim (Term.Ins.two false .ldd 8 d e n .imm o).rel
    (plain (.vldp 8 d.toNat e.toNat (.off (orSp n) k))) := by
  apply sim_load
  · access [toNat_ne hde]
  steps s t R []
  exact ⟨_, _, _, val_off R n h, rfl,
    (R.regs.setq d _ ((low_d _).1.trans (first_d ..)) (low_d _).2).setq e _
      ((low_d _).1.trans (second_d ..)) (low_d _).2⟩

theorem stpd_off : Sim (Term.Ins.two true .std 8 d e n .imm o).rel
    (plain (.vstp 8 d.toNat e.toNat (.off (orSp n) k))) := by
  apply sim_store
  · access []
  steps s t R []
  refine ⟨_, _, val_off R n h, congrArg (ArmState.mk _ _ _ _ · _) ?_, R.regs⟩
  rw [store_d R d, store_d R e]
  exact write_write _ _ [_] [_] (k := 8) rfl (by decide)

end

/-! ## The classes -/

theorem ldrx_sound : C.ldrx.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  exact ldx_off (BitVec.ofInt_natCast ..) hc.1

theorem strx_sound : C.strx.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  exact stx_off (BitVec.ofInt_natCast ..) hc.1

theorem ldrx_post_sound : C.ldrx_post.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  exact ldx_post rfl hc.1 hc.2

theorem ldpx_sound : C.ldpx.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  exact ldpx_off rfl hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.2

theorem stpx_sound : C.stpx.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  exact stpx_off rfl hc.1 hc.2.1

theorem ldrq_sound : C.ldrq.sound := by
  intro w n h
  cases h
  exact ldq_off (BitVec.ofInt_natCast ..)

theorem strq_sound : C.strq.sound := by
  intro w n h
  cases h
  exact stq_off (BitVec.ofInt_natCast ..)

theorem ldrq_post_sound : C.ldrq_post.sound := by
  intro w n h
  cases h
  exact ldq_post rfl

theorem ldpq_sound : C.ldpq.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  exact ldpq_off rfl hc

theorem stpq_sound : C.stpq.sound := by
  intro w n h
  cases h
  exact stpq_off rfl

theorem ldpq_post_sound : C.ldpq_post.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  exact ldpq_post rfl hc

theorem stpq_post_sound : C.stpq_post.sound := by
  intro w n h
  cases h
  exact stpq_post rfl

theorem ldpd_sound : C.ldpd.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  exact ldpd_off rfl hc

theorem stpd_sound : C.stpd.sound := by
  intro w n h
  cases h
  exact stpd_off rfl

end FrodoAsm.Bridge.Arm
