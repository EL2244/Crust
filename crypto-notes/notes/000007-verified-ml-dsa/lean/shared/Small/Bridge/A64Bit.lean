import Small.Bridge.A64Base
/-! AArch64: logic, moves, shifts. -/
namespace Small.A64
open Bridge
open Isa Isa.Core
open Isa.A64 (Ins xLoc spLoc width)

section
variable {nx : W} {σ : Core.State} {s : State} (a b : E)
private theorem ev_trunc (sf) : (ev nx σ (a.trunc (width sf))).toNat = (ev nx σ a).toNat % 2 ^ width sf := eval_trunc _ _ _ _ _ _ (width_le sf).1
private theorem ev_x {n} (r : Rel view s σ) (h : X n) : (ev nx σ (.reg (xLoc n))).toNat = s.reg n := (Rel.x r h).symm
private theorem ev_c (v : W) : ev nx σ (.c v) = v := rfl
private theorem ev_and : (ev nx σ (a.and b)).toNat = (ev nx σ a).toNat &&& (ev nx σ b).toNat := BitVec.toNat_and ..
private theorem ev_or : (ev nx σ (a.or b)).toNat = (ev nx σ a).toNat ||| (ev nx σ b).toNat := BitVec.toNat_or ..
private theorem ev_xor : (ev nx σ (a.xor b)).toNat = (ev nx σ a).toNat ^^^ (ev nx σ b).toNat := BitVec.toNat_xor ..
private theorem ev_ext (lo len) (h : len ≤ 64) : (ev nx σ (a.ext lo len)).toNat = (ev nx σ a).toNat >>> lo % 2 ^ len := toNat_ext _ _ _ h
private theorem ev_shlv (h : (ev nx σ b).toNat < 64) : (ev nx σ (.op2 .shl a b)).toNat = (ev nx σ a).toNat <<< (ev nx σ b).toNat % 2 ^ 64 :=
  (congrArg BitVec.toNat (if_pos h)).trans BitVec.toNat_shiftLeft
private theorem ev_shrv (h : (ev nx σ b).toNat < 64) : (ev nx σ (.op2 .shr a b)).toNat = (ev nx σ a).toNat >>> (ev nx σ b).toNat :=
  (congrArg BitVec.toNat (if_pos h)).trans (BitVec.toNat_ushiftRight ..)
private theorem ev_nat {k} (h : k < 64) : (ev nx σ (.nat k)).toNat = k := Nat.mod_eq_of_lt (by omega)
private theorem ev_shl {k} (h : k < 64) : (ev nx σ (a.shl k)).toNat = (ev nx σ a).toNat <<< k % 2 ^ 64 := by
  rw [E.shl, ev_shlv _ _ (by rwa [ev_nat h]), ev_nat h]
private theorem ev_shr {k} (h : k < 64) : (ev nx σ (a.shr k)).toNat = (ev nx σ a).toNat >>> k := by
  rw [E.shr, ev_shrv _ _ (by rwa [ev_nat h]), ev_nat h]
end
private theorem mod_width (x sf) : x % 2 ^ 64 % 2 ^ width sf = x % 2 ^ width sf := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (width_le sf).1)
private theorem small_width {k} (sf) (h : k ≤ 64) : k % 2 ^ (8 * (width sf / 8)) = k := by cases sf <;> exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))
private theorem width_pos (sf) : width sf ≠ 0 := by cases sf <;> decide
/-- A move whose source is not in memory. -/
theorem acts_move {n d b e} (k : X d) (h : ∀ R s σ nx, Rel view s σ → Src.val R s n b = some ((ev nx σ e).toNat, []))
    (hb : ∀ n l, Src.shows n l b = ([0, 0, 0], l)) : Acts { sets := [(xLoc d, e)] } (.get n d b) :=
  acts_x k fun R s σ nx t l ip r _ g => by
    simp only [Mop.run, h R s σ nx r, Option.bind_eq_bind, Option.bind_some] at g
    cases g
    exact ⟨rfl, rfl, .inr rfl, rfl, by simp only [Mop.shows, hb]; rfl⟩
private theorem val_some {x y : Nat} (h : x = y) : some (x, ([] : List Nat)) = some (y, []) := h ▸ rfl
/-- A logical operation with the second source e. -/
theorem acts_logic {op sf d n b e} (hd : X d) (hn : X n) (hs : ∀ n l, Src.shows n l b = ([0, 0, 0], l))
    (hv : ∀ R s σ nx, Rel view s σ → Src.val R s (width sf / 8) b = some ((ev nx σ e).toNat, [])) :
    let a := (E.reg (xLoc n)).trunc (width sf)
    Acts { sets := [(xLoc d, (match op with | .and => a.and e | .orr => a.or e | .eor => a.xor e).trunc (width sf))] }
      (.alu (logic op) (width sf) d n b) := by
  refine acts_alu hd (fun R s σ nx r => ⟨_, hv R s σ nx r, fun _ => ?_⟩) hs
  have y := val_lt (hv R s σ nx r)
  rw [(width_le sf).2] at y
  have x : s.reg n % 2 ^ width sf < 2 ^ width sf := Nat.mod_lt _ (Nat.two_pow_pos _)
  cases op <;> refine ⟨?_, by simp [logic, Alu.leak]⟩ <;> simp only [ev_trunc, ev_and, ev_or, ev_xor, ev_x r hn] <;> apply Nat.mod_eq_of_lt
  · exact Nat.and_lt_two_pow _ y
  · exact Nat.or_lt_two_pow x y
  · exact Nat.xor_lt_two_pow x y

theorem mov {sf d m b} (hd : X d) (hm : xz m = some b) :
    Does view (ins (.logic .orr false false sf d 31 (.reg m .lsl 0))) (.get (width sf / 8) d b) := by
  obtain ⟨m32, e, he, hs, hv⟩ := rd_xz hm _ (width_le sf).1
  refine Acts.does (acts_move (e := ((E.c 0).or e).trunc (width sf)) hd (fun R s σ nx r => ?_) hs) ?_
  · have v := hv R s σ _ r (width_le sf).2 nx fun _ => 0
    have y := val_lt v
    rw [(width_le sf).2] at y
    rw [v, ev_trunc, ev_or, ev_c, show (0 : W).toNat = 0 from rfl, Nat.zero_or, Nat.mod_eq_of_lt y]
  · sem_simp [hd.ne, m32, he, wr_x hd, width_pos, show Isa.A64.rd (width sf) 31 = some (.c 0) from rfl]
theorem mvn {sf d m} (hd : X d) (hm : X m) :
    Does view (ins (.logic .orr false true sf d 31 (.reg m .lsl 0))) (.alu .xor (width sf) d m (.imm (2 ^ 64 - 1))) := by
  refine Acts.does (acts_alu (e := ((E.c 0).or (((E.reg (xLoc m)).trunc (width sf)).not.trunc (width sf))).trunc (width sf)) (ls := []) hd
    (fun R s σ nx r => ⟨_, rfl, fun _ => ⟨?_, rfl⟩⟩) fun _ _ => rfl) ?_
  · rw [ev_trunc, ev_or, ev_c, show (0 : W).toNat = 0 from rfl, Nat.zero_or, ev_trunc, E.not, ev_xor, ev_trunc, ev_x r hm, ev_c, (width_le sf).2,
      Nat.mod_mod, Nat.xor_mod_two_pow, Nat.mod_mod]
    rfl
  · sem_simp [hd.ne, hm.ne, rd_x hm, wr_x hd, width_pos, show Isa.A64.rd (width sf) 31 = some (.c 0) from rfl]
theorem logic_reg {op sf d n m b} (hd : X d) (hn : X n) (hm : xz m = some b) :
    Does view (ins (.logic op false false sf d n (.reg m .lsl 0))) (.alu (logic op) (width sf) d n b) := by
  obtain ⟨m32, e, he, hs, hv⟩ := rd_xz hm _ (width_le sf).1
  refine Acts.does (acts_logic (e := e) hd hn hs fun R s σ nx r => hv R s σ _ r (width_le sf).2 nx _) ?_
  sem_simp [hd.ne, hn.ne, m32, he, rd_x hn, wr_x hd, width_pos]
  rfl
theorem logic_imm {op sf d n} {k : W} (hd : X d) (hn : X n) (hk : k.toNat < 2 ^ width sf) :
    Does view (ins (.logic op false false sf d n (.imm k))) (.alu (logic op) (width sf) d n (.imm k.toNat)) := by
  refine Acts.does (acts_logic (e := .c k) hd hn (fun _ _ => rfl) fun R s σ nx r => val_some ?_) ?_
  · rw [(width_le sf).2]; exact Nat.mod_eq_of_lt hk
  · sem_simp [hd.ne, hn.ne, hk, rd_x hn, wr_x hd]
    rfl
theorem movz {sf d k h} (hd : X d) (hk : k < 2 ^ 16 ∧ 16 * h < width sf) :
    Does view (ins (.movw .movz sf d k h)) (.get (width sf / 8) d (.imm (k <<< (16 * h)))) := by
  refine Acts.does (acts_move (e := (E.c (.ofNat 64 (k * 2 ^ (16 * h)))).trunc (width sf)) hd (fun R s σ nx r => val_some ?_) fun _ _ => rfl) ?_
  · rw [ev_trunc, ev_c, BitVec.toNat_ofNat, mod_width, (width_le sf).2, Nat.shiftLeft_eq]
  · sem_simp [hd.ne, wr_x hd, Nat.not_le.2 hk.1, Nat.not_le.2 hk.2]
theorem movn {sf d k h} (hd : X d) (hk : k < 2 ^ 16 ∧ 16 * h < width sf) :
    Does view (ins (.movw .movn sf d k h)) (.get (width sf / 8) d (.imm (2 ^ 64 - 1 - k <<< (16 * h)))) := by
  refine Acts.does (acts_move (e := (E.c (~~~(.ofNat 64 (k * 2 ^ (16 * h))) &&& Isa.A64.bitMask (width sf))).trunc (width sf)) hd
    (fun R s σ nx r => val_some ?_) fun _ _ => rfl) ?_
  · have := (width_le sf).1
    have c : k * 2 ^ (16 * h) < 2 ^ 64 := by
      obtain rfl | rfl | rfl | rfl : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
      all_goals omega
    have m : (Isa.A64.bitMask (width sf)).toNat = 2 ^ width sf - 1 := by cases sf <;> rfl
    rw [ev_trunc, ev_c, BitVec.toNat_and, m, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, BitVec.toNat_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt c, (width_le sf).2, Nat.shiftLeft_eq]
  · sem_simp [hd.ne, wr_x hd, Nat.not_le.2 hk.1, Nat.not_le.2 hk.2]
/-- j bits of x, from bit s on, give way to k. -/
theorem insert_bits {x k s j t : Nat} (hx : x < 2 ^ (s + j + t)) (hk : k < 2 ^ j) :
    x &&& (2 ^ s * (2 ^ j * (2 ^ t - 1)) + (2 ^ s - 1)) ||| k * 2 ^ s = x % 2 ^ s + k * 2 ^ s + x / 2 ^ (s + j) * 2 ^ (s + j) := by
  have p := Nat.two_pow_pos s
  have e : x % 2 ^ s + k * 2 ^ s + x / 2 ^ (s + j) * 2 ^ (s + j) = 2 ^ s * (2 ^ j * (x / 2 ^ (s + j)) + k) + x % 2 ^ s := by
    generalize x / 2 ^ (s + j) = y
    rw [Nat.pow_add, Nat.mul_add, Nat.mul_comm k, Nat.mul_comm y, Nat.mul_assoc]; omega
  rw [e]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (Nat.sub_one_lt (Nat.ne_of_gt p)),
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ p), Nat.testBit_two_pow_mul_add _ hk, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases a : i < s
  · simp [a, Nat.not_le.2 a]
  by_cases b : i - s < j
  · simp [a, b, Nat.not_le.2 b, Nat.not_lt.1 a]
  have z : k.testBit (i - s) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [show i - s - j + (s + j) = i by omega]
  by_cases c : i < s + j + t
  · simp [a, b, z, Nat.not_lt.1 b, show i - s - j < t by omega]
  · simp [a, b, z, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 c)))]
theorem movk {d k h} (hd : X d) (hk : k < 2 ^ 16 ∧ 16 * h < 64) :
    Does view (ins (.movw .movk true d k h)) (.movk d k (16 * h)) := by
  refine Acts.does (acts_x (e := ((E.reg (xLoc d)).and (.c (~~~(.ofNat 64 (0xffff * 2 ^ (16 * h))) &&& Isa.A64.bitMask 64))).or
    (.c (.ofNat 64 (k * 2 ^ (16 * h))))) (ls := []) hd fun R s σ nx t l ip r _ g => ?_) ?_
  · cases g
    refine ⟨congrArg (wr s.r d) ?_, rfl, .inr rfl, rfl, rfl⟩
    have x : s.reg d < 2 ^ 64 := Rel.x r hd ▸ BitVec.isLt _
    have c : k * 2 ^ (16 * h) < 2 ^ 64 ∧ (~~~(.ofNat 64 (0xffff * 2 ^ (16 * h))) &&& Isa.A64.bitMask 64).toNat =
        2 ^ (16 * h) * (2 ^ 16 * (2 ^ (48 - 16 * h) - 1)) + (2 ^ (16 * h) - 1) := by
      obtain rfl | rfl | rfl | rfl : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
      all_goals exact ⟨by omega, by decide⟩
    rw [ev_or, ev_and, ev_x r hd, ev_c, ev_c, c.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.1, insert_bits (by rwa [show 16 * h + 16 + (48 - 16 * h) = 64 by omega]) hk.1]
  · sem_simp [hd.ne, wr_x hd, Nat.not_le.2 hk.1, Nat.not_le.2 hk.2, width, E.trunc]
theorem lsr_imm {sf d n a b} (hd : X d) (hn : X n) (ha : a < width sf) (hb : b + 1 = width sf) :
    Does view (ins (.bitfield .ubfm sf d n a b)) (.alu .shr (width sf) d n (.imm a)) := by
  have := (width_le sf).1
  refine Acts.does (acts_alu (e := (((E.reg (xLoc n)).trunc (width sf)).ext a (b - a + 1)).trunc (width sf)) (ls := []) hd
    (fun R s σ nx r => ⟨_, rfl, fun _ => ⟨?_, rfl⟩⟩) fun _ _ => rfl) ?_
  · have x : (s.reg n % 2 ^ width sf) >>> a < 2 ^ (b - a + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show b - a + 1 + a = width sf by omega]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [ev_trunc, ev_ext _ _ _ (by omega), ev_trunc, ev_x r hn, small_width sf (by omega), Alu.eval, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt x,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x (Nat.pow_le_pow_right (by decide) (by omega)))]
  · sem_simp [hd.ne, hn.ne, rd_x hn, wr_x hd, Nat.not_le.2 ha, show ¬ width sf ≤ b by omega, show a ≤ b by omega]
theorem lsl_imm {sf d n a b} (hd : X d) (hn : X n) (ha : a < width sf) (hb : b + 1 = a) :
    Does view (ins (.bitfield .ubfm sf d n a b)) (.alu .shl (width sf) d n (.imm (width sf - a))) := by
  have := (width_le sf).1
  refine Acts.does (acts_alu (e := (((((E.reg (xLoc n)).trunc (width sf)).ext 0 (b + 1)).shl (width sf - a)).trunc (width sf)).trunc (width sf)) (ls := []) hd
    (fun R s σ nx r => ⟨_, rfl, fun _ => ⟨?_, rfl⟩⟩) fun _ _ => rfl) ?_
  · rw [ev_trunc, ev_trunc, ev_shl _ (by omega), ev_ext _ _ _ (by omega), ev_trunc, ev_x r hn, small_width sf (by omega), Alu.eval,
      Nat.mod_eq_of_lt (show width sf - a < width sf by omega), mod_width, Nat.mod_mod, hb, Nat.shiftRight_zero]
    generalize s.reg n % 2 ^ width sf = x
    have e : 2 ^ width sf = 2 ^ a * 2 ^ (width sf - a) := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, e, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]
  · sem_simp [hd.ne, hn.ne, rd_x hn, wr_x hd, Nat.not_le.2 ha, show ¬ width sf ≤ b by omega, show ¬ a ≤ b by omega]
theorem uxt {sf d n b} (hd : X d) (hn : X n) (hb : b = 7 ∨ b = 15) :
    Does view (ins (.bitfield .ubfm sf d n 0 b)) (.get ((b + 1) / 8) d (.reg n)) := by
  have w : width sf = 32 ∨ width sf = 64 := by cases sf <;> decide
  refine Acts.does (acts_move (e := (((E.reg (xLoc n)).trunc (width sf)).ext 0 (b + 1)).trunc (width sf)) hd
    (fun R s σ nx r => val_some ?_) fun _ _ => rfl) ?_
  · rw [ev_trunc, ev_ext _ _ _ (by omega), ev_trunc, ev_x r hn, Nat.shiftRight_zero]
    rcases hb with rfl | rfl <;> rcases w with w | w <;> rw [w] <;> omega
  · sem_simp [hd.ne, hn.ne, rd_x hn, wr_x hd, width_pos, show ¬ width sf ≤ b by omega]
theorem ror {sf d n k} (hd : X d) (hn : X n) (hk : k < width sf) :
    Does view (ins (.extr sf d n n k)) (.alu .rol (width sf) d n (.imm (width sf - k))) := by
  have := (width_le sf).1
  let a := (E.reg (xLoc n)).trunc (width sf)
  refine Acts.does (acts_alu (e := (if k = 0 then a else ((a.shr k).or (a.shl (width sf - k))).trunc (width sf)).trunc (width sf)) (ls := []) hd
    (fun R s σ nx r => ⟨_, rfl, fun _ => ⟨?_, rfl⟩⟩) fun _ _ => rfl) ?_
  · have x : s.reg n % 2 ^ width sf < 2 ^ width sf := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [ev_trunc, small_width sf (by omega), Alu.eval]
    split
    · subst k
      rw [ev_trunc, ev_x r hn, Nat.sub_zero, Nat.mod_self, Nat.shiftLeft_zero, Nat.sub_zero, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt x, Nat.or_zero]
    · rw [ev_trunc, ev_or, ev_shr _ (by omega), ev_shl _ (by omega), ev_trunc, ev_x r hn, Nat.mod_mod, Nat.or_mod_two_pow, mod_width,
        Nat.mod_eq_of_lt (show width sf - k < width sf by omega), show width sf - (width sf - k) = k by omega, Nat.or_comm,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) x)]
  · sem_simp [hd.ne, hn.ne, rd_x hn, wr_x hd, Nat.not_le.2 hk, a]
/-- The count of a shift by a register. -/
private theorem ev_count {nx σ s m sf} (r : Rel view s σ) (hm : X m) :
    (ev nx σ (((E.reg (xLoc m)).trunc (width sf)).ext 0 (if sf then 6 else 5))).toNat = s.reg m % 2 ^ (8 * (width sf / 8)) % width sf ∧
    (ev nx σ ((E.reg (xLoc m)).ext 0 (if sf then 6 else 5))).toNat = s.reg m % 2 ^ (8 * (width sf / 8)) % width sf := by
  have h : (if sf then 6 else 5) ≤ 64 := by cases sf <;> decide
  rw [ev_ext _ _ _ h, ev_ext _ _ _ h, ev_trunc, ev_x r hm]
  generalize s.reg m = x
  cases sf
  · exact (by omega : x % 2 ^ 32 % 2 ^ 5 = x % 2 ^ 32 % 32 ∧ x % 2 ^ 5 = x % 2 ^ 32 % 32)
  · exact (by omega : x % 2 ^ 64 % 2 ^ 6 = x % 2 ^ 64 % 64 ∧ x % 2 ^ 6 = x % 2 ^ 64 % 64)
theorem lslv {sf d n m} (hd : X d) (hn : X n) (hm : X m) :
    Does view (ins (.shiftv .lsl sf d n m)) (.alu .shl (width sf) d n (.reg m)) := by
  have := (width_le sf).1
  refine Acts.does (acts_alu (e := ((E.op2 .shl ((E.reg (xLoc n)).trunc (width sf)) (((E.reg (xLoc m)).trunc (width sf)).ext 0 (if sf then 6 else 5))).trunc
    (width sf)).trunc (width sf)) (ls := [(E.reg (xLoc m)).ext 0 (if sf then 6 else 5)]) hd
    (fun R s σ nx r => ⟨_, rfl, fun _ => ⟨?_, congrArg ([·]) (ev_count r hm).2⟩⟩) fun _ _ => rfl) ?_
  · have c := Nat.mod_lt (s.reg m % 2 ^ (8 * (width sf / 8))) (Nat.pos_of_ne_zero (width_pos sf))
    rw [ev_trunc, ev_trunc, ev_shlv _ _ (by rw [(ev_count r hm).1]; omega), (ev_count r hm).1, ev_trunc, ev_x r hn, mod_width, Nat.mod_mod]
    rfl
  · sem_simp [hd.ne, hn.ne, hm.ne, rd_x hn, rd_x hm, wr_x hd, show (E.reg (xLoc m)).trunc 64 = .reg (xLoc m) from rfl]
theorem lsrv {sf d n m} (hd : X d) (hn : X n) (hm : X m) :
    Does view (ins (.shiftv .lsr sf d n m)) (.alu .shr (width sf) d n (.reg m)) := by
  have := (width_le sf).1
  refine Acts.does (acts_alu (e := (E.op2 .shr ((E.reg (xLoc n)).trunc (width sf)) (((E.reg (xLoc m)).trunc (width sf)).ext 0 (if sf then 6 else 5))).trunc
    (width sf)) (ls := [(E.reg (xLoc m)).ext 0 (if sf then 6 else 5)]) hd
    (fun R s σ nx r => ⟨_, rfl, fun _ => ⟨?_, congrArg ([·]) (ev_count r hm).2⟩⟩) fun _ _ => rfl) ?_
  · have c := Nat.mod_lt (s.reg m % 2 ^ (8 * (width sf / 8))) (Nat.pos_of_ne_zero (width_pos sf))
    rw [ev_trunc, ev_shrv _ _ (by rw [(ev_count r hm).1]; omega), (ev_count r hm).1, ev_trunc, ev_x r hn,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (Nat.mod_lt _ (Nat.two_pow_pos _)))]
    rfl
  · sem_simp [hd.ne, hn.ne, hm.ne, rd_x hn, rd_x hm, wr_x hd, show (E.reg (xLoc m)).trunc 64 = .reg (xLoc m) from rfl]

end Small.A64
