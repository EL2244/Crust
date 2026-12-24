import Refine.RimeEarned.Proof.Pack.Math
/-! # Powers, widths and the size of a group -/
noncomputable section
namespace Refine.RimeEarned.Packing
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204
set_option linter.unusedSectionVars false

/-- The best size among those below g, as the code's loop finds it. -/
def best (M g : ℕ) : ℕ := (List.range' 2 (g - 2)).foldl (fun b s => if bits M s * b < bits M b * s then s else b) 1
def Fit (M : ℕ) : Prop := 2 ≤ M ∧ M ≤ 256 ∧ 0 < group M ∧ M ^ group M ≤ 2 ^ 64 ∧ group M ≤ 64 ∧
  ∀ g ≤ 65, 2 ≤ g → M ^ (g - 1) ≤ 2 ^ 64 → 2 ^ 64 < M ^ g → best M g = group M
theorem rows_fit : ∀ ρ ∈ rows, Fit ρ.L ∧ Fit ρ.L'' := by unfold Fit; decide +kernel
theorem best_succ (M : ℕ) {g : ℕ} (h : 2 ≤ g) :
    best M (g + 1) = if bits M g * best M g < bits M (best M g) * g then g else best M g := by
  unfold best
  rw [show g + 1 - 2 = g - 2 + 1 by omega, List.range'_concat, List.foldl_append, show 2 + 1 * (g - 2) = g by omega]; rfl
theorem pow_cap {M g : ℕ} (hM : 2 ≤ M) (h : M ^ g ≤ 2 ^ 64) : g ≤ 64 := by
  by_contra c
  have : 2 ^ 65 ≤ M ^ g := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_le_pow_left hM g)
  omega

@[step] theorem from_128_32 (x : U32) : lift (core.convert.num.FromU128U32.from x) ⦃ y => y.val = x.val ⦄ := by simp [lift]
@[step] theorem from_128_16 (x : U16) : lift (core.convert.num.FromU128U16.from x) ⦃ y => y.val = x.val ⦄ := by simp [lift]
@[step] theorem from_128_8 (x : U8) : lift (core.convert.num.FromU128U8.from x) ⦃ y => y.val = x.val ⦄ := by simp [lift]
@[step] theorem from_64_32 (x : U32) : lift (core.convert.num.FromU64U32.from x) ⦃ y => y.val = x.val ⦄ := by simp [lift]
@[step] theorem from_16_8 (x : U8) : lift (core.convert.num.FromU16U8.from x) ⦃ y => y.val = x.val ⦄ := by simp [lift]
theorem power_spec (M : U32) (g : Usize) (hM : 1 ≤ M.val) (h : M.val ^ g.val ≤ 2 ^ 64) : pack.power M g ⦃ r => r.val = M.val ^ g.val ⦄ := by
  unfold pack.power pack.power_loop
  refine index_loop _ (fun k p => p.val = M.val ^ k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' p hi e hp
    simp only [pack.power_loop.body, e, bind_tc_ok]
    step as ⟨m, hm⟩
    have : M.val ^ (i.val + 1) ≤ M.val ^ g.val := Nat.pow_le_pow_right hM hi
    have hm' : m.val = M.val := hm
    rw [pow_succ] at this
    step as ⟨p1, h1⟩
    exact ⟨_, rfl, by rw [h1, hp, hm', pow_succ]⟩
  · intro it it' p e hp
    simp [pack.power_loop.body, e, hp]
theorem leading (x : U128) : (core.num.U128.leading_zeros x).val = 128 - Nat.size x.val := by
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.leadingZeros]
  split
  · next h => have : x.val = 0 := by show x.bv.toNat = 0; rw [h]; rfl
              rw [this]; rfl
  · next h =>
    have h0 : x.val ≠ 0 := fun c => h (BitVec.eq_of_toNat_eq c)
    have : Nat.size x.val = Nat.log 2 x.val + 1 := le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _))
      (Nat.lt_size.2 (Nat.pow_log_le_self 2 h0))
    rw [this, Nat.mod_eq_of_lt (by omega)]
    show 128 - Nat.log 2 x.val - 1 = _
    omega
theorem width_spec (M : U32) (g : Usize) (hM : 1 ≤ M.val) (h : M.val ^ g.val ≤ 2 ^ 64) : pack.width M g ⦃ r => r.val = bits M.val g.val ⦄ := by
  unfold pack.width
  refine spec_bind (power_spec M g hM h) fun p hp => ?_
  have : 0 < M.val ^ g.val := by positivity
  have hb := bits_le h hM
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have e : i2.val = 128 - bits M.val g.val := by rw [h2, leading, h1, hp]; rfl
  have e3 : i3.val = i2.val := by rw [h3]; scalar_tac
  step as ⟨r, hr⟩
  omega
theorem group_spec (M : U32) (h : Fit M.val) : pack.group M ⦃ r => r.val = group M.val ⦄ := by
  obtain ⟨h2, h256, -, -, -, hb⟩ := h
  unfold pack.group pack.group_loop
  refine loop.spec_decr_nat (fun x => 66 - x.2.val)
    (fun x => 2 ≤ x.2.val ∧ M.val ^ (x.2.val - 1) ≤ 2 ^ 64 ∧ x.1.val = best M.val x.2.val ∧ x.1.val < x.2.val) _ _ _ ?_
    ⟨by simp, by simp; omega, by simp [best], by simp⟩
  rintro ⟨b, g⟩ ⟨g2, gp, eb, lb⟩
  dsimp only at g2 gp eb lb
  have g64 := pow_cap h2 gp
  simp only [pack.group_loop.body]
  step as ⟨i, hi⟩
  refine spec_bind (power_spec M i (by omega) (hi ▸ gp)) fun i1 h1 => ?_
  step as ⟨m, hm⟩
  have hm' : m.val = M.val := hm
  have e : M.val ^ g.val = i1.val * m.val := by rw [h1, hi, hm', ← pow_succ]; congr 1; omega
  have : i1.val * m.val ≤ 2 ^ 64 * 256 := Nat.mul_le_mul (by rw [h1, hi]; exact gp) (by omega)
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have h4' : i4.val = 2 ^ 64 := by rw [h4]; simp [U128.size, U128.numBits]
  split
  · next c =>
    have c : M.val ^ g.val ≤ 2 ^ 64 := by rw [e, ← h3, ← h4']; exact c
    have cb : M.val ^ b.val ≤ 2 ^ 64 := (Nat.pow_le_pow_right (by omega) lb.le).trans c
    have := bits_le c (by omega)
    have := bits_le cb (by omega)
    have := pow_cap h2 c
    refine spec_bind (width_spec M g (by omega) c) fun i5 h5 => ?_
    have : i5.val * b.val ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i6, h6⟩
    refine spec_bind (width_spec M b (by omega) cb) fun i7 h7 => ?_
    have : i7.val * g.val ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i8, h8⟩
    have s := best_succ M.val g2
    rw [← eb, ← h5, ← h7, ← h6, ← h8] at s
    split
    · next d =>
      simp only [bind_tc_ok]
      step as ⟨g1, hg⟩
      rw [if_pos (by scalar_tac)] at s
      exact ⟨by omega, by rw [hg]; exact c, by rw [hg, s], by omega, by omega⟩
    · next d =>
      simp only [bind_tc_ok]
      step as ⟨g1, hg⟩
      rw [if_neg (by scalar_tac)] at s
      exact ⟨by omega, by rw [hg]; exact c, by rw [hg, s], by omega, by omega⟩
  · next c =>
    have c : 2 ^ 64 < M.val ^ g.val := by rw [e, ← h3, ← h4']; scalar_tac
    simp only [spec_ok]
    rw [eb, hb _ (by omega) g2 gp c]
theorem Fit.pow {M s : ℕ} (h : Fit M) (hs : s ≤ group M) : M ^ s ≤ 2 ^ 64 := (Nat.pow_le_pow_right (by have := h.1; omega) hs).trans h.2.2.2.1
theorem Fit.bits {M s : ℕ} (h : Fit M) (hs : s ≤ group M) : bits M s ≤ 64 := bits_le (h.pow hs) (by have := h.1; omega)
theorem grouped_len_spec (M : U32) (n : Usize) (h : Fit M.val) (hn : n.val ≤ 2 ^ 20) :
    pack.grouped_len M n ⦃ r => r.val = encLen M.val n.val ⦄ := by
  unfold pack.grouped_len
  have h1 := h.1
  have h0 := h.2.2.1
  refine spec_bind (group_spec M h) fun g hg => ?_
  step as ⟨i, hi⟩
  refine spec_bind (width_spec M g (by omega) (h.pow hg.le)) fun i1 h1 => ?_
  have b1 := h.bits hg.le
  have : i.val ≤ n.val := hi ▸ Nat.div_le_self _ _
  have : i.val * i1.val ≤ 2 ^ 20 * 64 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have l3 : i3.val ≤ group M.val := by rw [h3, hg]; exact (Nat.mod_lt _ h0).le
  refine spec_bind (width_spec M i3 (by omega) (h.pow l3)) fun i4 h4 => ?_
  have b4 := h.bits l3
  step as ⟨i5, h5⟩
  step as ⟨r, hr⟩
  rw [hr, h5, h2, h4, h3, h1, hi, hg]; rfl
theorem group_value_spec (v : Slice U16) (M : U32) (hv : ∀ x ∈ nats v.val, x < M.val) (h : M.val ^ v.length ≤ 2 ^ 64) :
    pack.group_value v M ⦃ r => r.val = Nat.ofDigits M.val (nats v.val) ⦄ := by
  unfold pack.group_value pack.group_value_loop
  refine index_loop _ (fun k (x : U128) => x.val = Nat.ofDigits M.val ((nats v.val).drop (v.length - k))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < v.length := by simpa using hi
    have hi' : v.length - (i.val + 1) < v.val.length := by simp only [Slice.length] at *; omega
    simp only [pack.group_value_loop.body, e, bind_tc_ok]
    have d : (nats v.val).drop (v.length - (i.val + 1)) = (v.val[v.length - (i.val + 1)]).val :: (nats v.val).drop (v.length - i.val) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi'), show v.length - (i.val + 1) + 1 = v.length - i.val by omega]; simp [nats]
    have lt := ofDigits_lt (M := M.val) ((nats v.val).drop (v.length - (i.val + 1))) fun y hy => hv y (List.mem_of_mem_drop hy)
    have hM : 1 ≤ M.val := by have := hv _ (List.getElem_mem (l := nats v.val) (n := i.val) (by simpa)); omega
    have : M.val ^ ((nats v.val).drop (v.length - (i.val + 1))).length ≤ M.val ^ v.length := Nat.pow_le_pow_right hM (by simp)
    rw [d, Nat.ofDigits_cons, ← hx] at lt
    rw [d] at this
    step as ⟨m, hm⟩
    have hm' : m.val = M.val := hm
    have : x.val * m.val < 2 ^ 64 := by rw [hm', Nat.mul_comm]; omega
    step as ⟨i2, h2⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    have e6 : i7.val = (v.val[v.length - (i.val + 1)]).val := by
      have : i5.val = v.length - (i.val + 1) := by
        have : v.len.val = v.length := by simp
        omega
      simp only [h7, h6, this]
    step as ⟨x1, h1⟩
    exact ⟨_, rfl, by rw [d, Nat.ofDigits_cons, ← hx, h1, h2, e6, hm']; ring⟩
  · intro it it' x e hx
    simp only [pack.group_value_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using hx⟩
theorem split_group_spec (x : U64) (M : U32) (s : Usize) (out : alloc.vec.Vec U16) (hM : 1 ≤ M.val ∧ M.val ≤ 256)
    (ho : out.length + s.val ≤ 2 ^ 21) : pack.split_group x M s out
    ⦃ b r => (b = true ↔ x.val < M.val ^ s.val) ∧ nats r.val = nats out.val ++ split M.val s.val x.val ⦄ := by
  unfold pack.split_group pack.split_group_loop
  refine spec_bind (index_loop _ (fun k (y : U64 × alloc.vec.Vec U16) => y.1.val = x.val / M.val ^ k ∧
    nats y.2.val = nats out.val ++ split M.val k x.val) (fun y => y.1.val = x.val / M.val ^ s.val ∧
    nats y.2.val = nats out.val ++ split M.val s.val x.val) _ _ _ (by simp) (by simp [split]) ?_ ?_) ?_
  · rintro i it it' ⟨y, o⟩ hi e ⟨hy, ho'⟩
    dsimp only at hy ho'
    have hi : i.val < s.val := hi
    have hl : o.val.length = out.val.length + i.val := by simpa [split] using congrArg List.length ho'
    simp only [pack.split_group_loop.body, e, bind_tc_ok]
    step as ⟨m, hm⟩
    have hm' : m.val = M.val := hm
    step as ⟨i1, h1⟩
    have : i1.val < M.val := by rw [h1, hm']; exact Nat.mod_lt _ (by omega)
    step as ⟨i2, h2⟩
    have e2 : i2.val = i1.val := by rw [h2]; scalar_tac
    step as ⟨o1, h3⟩
    step as ⟨m2, hm2⟩
    have hm2' : m2.val = M.val := hm2
    step as ⟨y1, h4⟩
    refine ⟨_, rfl, by rw [h4, hy, hm2', Nat.div_div_eq_div_mul, pow_succ], ?_⟩
    rw [h3, nats_append, ho', List.append_assoc]
    simp [split, List.range_succ, nats, e2, h1, hy, hm']
  · rintro it it' ⟨y, o⟩ e h
    simp only [pack.split_group_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
  · rintro ⟨y, o⟩ ⟨hy, ho'⟩
    dsimp only at hy ho'
    refine (spec_ok _).2 ⟨?_, ho'⟩
    rw [decide_eq_true_eq, ← Nat.div_eq_zero_iff_lt (by have := hM.1; positivity), ← hy]
    scalar_tac
end Refine.RimeEarned.Packing
