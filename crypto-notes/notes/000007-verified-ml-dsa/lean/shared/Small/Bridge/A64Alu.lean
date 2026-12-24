import Small.Bridge.A64Base
/-! AArch64: sums, products, quotients. -/
namespace Small.A64
open Bridge
open Isa Isa.Core
open Isa.A64 (Ins xLoc spLoc width)

theorem acts_lea {d a e} (hd : X d) (h : ∀ s σ nx, Rel view s σ → (ev nx σ e).toNat = Adr.at s a) :
    Acts { sets := [(xLoc d, e)] } (.lea d a) := acts_x hd fun R s σ nx t l ip r _ g => by
  cases g; exact ⟨h s σ nx r ▸ rfl, rfl, .inr rfl, rfl, rfl⟩
theorem lea_imm {sub d n} {k : W} (hd : X d) (hn : X n) :
    Does view (ins (.addsub sub false true d n (.imm k))) (.lea d ⟨n, none, 0, if sub then (2 ^ 64 - k.toNat) % 2 ^ 64 else k.toNat⟩) := by
  refine (acts_lea (e := if sub then .sub (.reg (xLoc n)) (.c k) else .add (.reg (xLoc n)) (.c k)) hd fun s σ nx r => ?_).does ?_
  · have := k.isLt
    simp only [Adr.at, Rel.x r hn, Option.elim, Nat.zero_shiftLeft]
    cases sub
    · exact BitVec.toNat_add ..
    · refine (BitVec.toNat_sub ..).trans ?_
      show (2 ^ 64 - k.toNat + (σ.reg (xLoc n)).toNat) % 2 ^ 64 = _
      simp only [if_true]; omega
  · have := k.isLt
    sem_simp [hd.ne, hn.ne, rd_x hn, wr_x hd, width, E.trunc, this]
theorem lea_reg {d n m k} (hd : X d) (hn : X n) (hm : X m) (hk : k < 64) :
    Does view (ins (.addsub false false true d n (.reg m .lsl k))) (.lea d ⟨n, some m, k, 0⟩) := by
  refine (acts_lea (e := .add (.reg (xLoc n)) (if k = 0 then .reg (xLoc m) else (E.reg (xLoc m)).shl k)) hd fun s σ nx r => ?_).does ?_
  · simp only [Adr.at, Rel.x r hn, Rel.x r hm, Option.elim]
    refine (BitVec.toNat_add ..).trans ?_
    split
    · subst k; rfl
    · have : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt (by omega)
      simp only [E.shl, E.op2, E.nat, E.reg, E.eval, Src.eval, Op.eval, this, if_pos hk, BitVec.toNat_shiftLeft, Nat.add_mod_mod, Nat.add_zero]
  · sem_simp [hd.ne, hn.ne, hm.ne, rd_x hn, rd_x hm, wr_x hd, width, E.trunc, Nat.not_le.2 hk]
theorem adr {d size bcast} {o : W} (hd : X d) :
    Does view (ins (.adr d) [.mem ⟨none, none, none, o, size, bcast, true⟩]) (.near d o.toNat) := by
  refine (acts_x (e := .add .next (.c o)) (ls := []) hd fun R s σ nx t l ip r p g => ?_).does ?_
  · cases g; exact ⟨by rw [p]; rfl, rfl, .inr rfl, rfl, rfl⟩
  · sem_simp [hd.ne, wr_x hd, E.trunc, MemOp.addr]

/-- Sum or difference of words of w bits. -/
theorem eval_sum {sub : Bool} {sf} {x y : W} (hy : y.toNat < 2 ^ width sf) :
    (if sub then x - y else x + y).toNat % 2 ^ width sf = Alu.eval (width sf) x.toNat y.toNat (if sub then .sub else .add) := by
  have := x.isLt
  cases sub <;> cases sf <;> simp only [width, Alu.eval, BitVec.toNat_add, BitVec.toNat_sub, Bool.false_eq_true, if_true, if_false] at hy ⊢ <;> omega
theorem acts_sum {sub : Bool} {sf d n b e} (hd : X d) (hn : X n) (hs : ∀ n l, Src.shows n l b = ([0, 0, 0], l))
    (hv : ∀ R s σ nx, Rel view s σ → b.val R s (width sf / 8) = some ((ev nx σ e).toNat, []) ∧ (ev nx σ e).toNat < 2 ^ width sf) :
    let a := (E.reg (xLoc n)).trunc (width sf)
    Acts { sets := [(xLoc d, (if sub then a.sub e else a.add e).trunc (width sf))] } (.alu (if sub then .sub else .add) (width sf) d n b) := by
  refine acts_alu hd (fun R s σ nx r => ⟨_, (hv R s σ nx r).1, fun _ => ⟨?_, by cases sub <;> simp [Alu.leak]⟩⟩) hs
  rw [eval_trunc _ _ _ _ _ _ (width_le sf).1, Rel.x r hn, ← show _ = (σ.reg (xLoc n)).toNat % _ from eval_trunc (fun _ => 0) nx σ.reg (fun _ => 0) (.reg (xLoc n)) _ (width_le sf).1,
    ← eval_sum (hv R s σ nx r).2]
  cases sub <;> rfl
theorem add_imm {sub d n} {k : W} (hd : X d) (hn : X n) (hk : k.toNat < 2 ^ 32) :
    Does view (ins (.addsub sub false false d n (.imm k))) (.alu (if sub then .sub else .add) 32 d n (.imm k.toNat)) := by
  refine (acts_sum (sf := false) (e := .c k) hd hn (fun _ _ => rfl) fun R s σ nx r => ⟨?_, hk⟩).does ?_
  · exact congrArg (fun v => some (v, [])) (Nat.mod_eq_of_lt hk)
  · sem_simp [hd.ne, hn.ne, rd_x hn, wr_x hd, width, hk]
theorem add_reg {sub sf d n m b} (hd : X d) (hn : X n) (hm : xz m = some b) :
    Does view (ins (.addsub sub false sf d n (.reg m .lsl 0))) (.alu (if sub then .sub else .add) (width sf) d n b) := by
  obtain ⟨hw, h8⟩ := width_le sf
  obtain ⟨m32, e, he, hs, hv⟩ := rd_xz hm _ hw
  refine (acts_sum (e := e) hd hn hs fun R s σ nx r => ⟨hv R s σ _ r h8 .., h8 ▸ val_lt (hv R s σ _ r h8 ..)⟩).does ?_
  sem_simp [hd.ne, hn.ne, m32, he, rd_x hn, wr_x hd, show width sf ≠ 0 by cases sf <;> decide]

theorem udiv {sf d n m b} (hd : X d) (hn : X n) (hm : xz m = some b) :
    Does view (ins (.udiv sf d n m)) (.alu .div (width sf) d n b) := by
  obtain ⟨hw, h8⟩ := width_le sf
  obtain ⟨m32, e, he, hs, hv⟩ := rd_xz hm _ hw
  let a := (E.reg (xLoc n)).trunc (width sf)
  refine (acts_alu (e := (E.op .div2 (.c 0) a e).trunc (width sf)) (ls := [a, e]) hd (fun R s σ nx r => ⟨_, hv R s σ _ r h8 nx fun _ => 0, fun _ => ?_⟩) hs).does ?_
  · have ha : (ev nx σ a).toNat = s.reg n % 2 ^ width sf := Rel.x r hn ▸ eval_trunc _ _ _ _ _ _ hw
    refine ⟨?_, ha ▸ rfl⟩
    have lt : (ev nx σ a).toNat / (ev nx σ e).toNat < 2 ^ width sf :=
      Nat.lt_of_le_of_lt (Nat.div_le_self ..) (ha ▸ Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [eval_trunc _ _ _ _ _ _ hw, ← ha]
    show (0 * 2 ^ 64 + (ev nx σ a).toNat) / (ev nx σ e).toNat % 2 ^ 64 % _ = _
    rw [Nat.zero_mul, Nat.zero_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw), Nat.mod_eq_of_lt lt]; rfl
  · sem_simp [hd.ne, hn.ne, m32, he, rd_x hn, wr_x hd, a]
theorem eval_high (nx σ) (e : E) : (ev nx σ (e.shr 32)).toNat = (ev nx σ e).toNat / 2 ^ 32 := by
  show ((ev nx σ e) >>> 32).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem mul {sf d n m b} (hd : X d) (hn : X n) (hm : xz m = some b) :
    Does view (ins (.madd false sf d n m 31)) (.alu .mul (width sf) d n b) := by
  obtain ⟨hw, h8⟩ := width_le sf
  obtain ⟨m32, e, he, hs, hv⟩ := rd_xz hm _ hw
  let a := (E.reg (xLoc n)).trunc (width sf)
  refine (acts_alu (e := (E.add (.c 0) (.op2 .mul a e)).trunc (width sf)) (ls := if sf then [a.shr 32, e.shr 32] else []) hd
    (fun R s σ nx r => ⟨_, hv R s σ _ r h8 nx fun _ => 0, fun _ => ?_⟩) hs).does ?_
  · have ha : (ev nx σ a).toNat = s.reg n % 2 ^ width sf := Rel.x r hn ▸ eval_trunc _ _ _ _ _ _ hw
    refine ⟨?_, by rw [← ha]; cases sf; rfl; exact congr (congrArg _ (eval_high ..)) (congrArg (· :: _) (eval_high ..))⟩
    rw [eval_trunc _ _ _ _ _ _ hw, ← ha]
    show (0 + ev nx σ a * ev nx σ e).toNat % _ = _
    rw [show (0 : W) = 0#64 from rfl, BitVec.zero_add, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]; rfl
  · cases sf <;> simp [width] at he <;>
      sem_simp [hd.ne, hn.ne, m32, he, rd_x hn, wr_x hd, a, width, show ∀ w, Isa.A64.rd w 31 = some (.c 0) from fun _ => rfl]
theorem mulh {d n m b} (hd : X d) (hn : X n) (hm : xz m = some b) :
    Does view (ins (.mulh false d n m)) (.alu .mulh 64 d n b) := by
  obtain ⟨m32, e, he, hs, hv⟩ := rd_xz hm 64 (by decide)
  let a := E.reg (xLoc n)
  refine (acts_alu (e := .op2 .umulh a e) (ls := [a.shr 32, e.shr 32]) hd
    (fun R s σ nx r => ⟨_, hv R s σ _ r rfl nx fun _ => 0, fun _ => ?_⟩) hs).does ?_
  · have ha : (ev nx σ a).toNat = s.reg n % 2 ^ 64 := Rel.x r hn ▸ (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
    refine ⟨?_, by rw [← ha]; exact congr (congrArg _ (eval_high ..)) (congrArg (· :: _) (eval_high ..))⟩
    rw [← ha]
    show ((ev nx σ a).toNat * (ev nx σ e).toNat) >>> 64 % 2 ^ 64 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' (BitVec.isLt _) (BitVec.isLt _)))
  · sem_simp [hd.ne, hn.ne, m32, he, rd_x hn, wr_x hd, a, E.trunc]

end Small.A64
