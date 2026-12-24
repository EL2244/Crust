import Refine.SeedEngine.Proof.Fields
import Refine.Mldsa.Proof.Scalar
/-! # Residues, their points and weights -/
noncomputable section
namespace Refine.SeedEngine.Proof.Residue
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset
open Refine.Mldsa (Gives read)

theorem _root_.Refine.SeedEngine.Proof.addQ_spec
    {x y} (a b : U32) (ha : IsQ a x) (hb : IsQ b y) : mldsa.ring.add a b ⦃ r => IsQ r (x + y) ⦄ :=
  spec_mono (Refine.Mldsa.add_spec a b ha.1 hb.1) fun _ h => ⟨h.1, ha.2 ▸ hb.2 ▸ h.2⟩
theorem _root_.Refine.SeedEngine.Proof.subQ_spec
    {x y} (a b : U32) (ha : IsQ a x) (hb : IsQ b y) : mldsa.ring.sub a b ⦃ r => IsQ r (x - y) ⦄ :=
  spec_mono (Refine.Mldsa.sub_spec a b ha.1 hb.1) fun _ h => ⟨h.1, ha.2 ▸ hb.2 ▸ h.2⟩
theorem _root_.Refine.SeedEngine.Proof.mulQ_spec
    {x y} (a b : U32) (ha : IsQ a x) (hb : IsQ b y) : mldsa.ring.mul a b ⦃ r => IsQ r (x * y) ⦄ :=
  spec_mono (Refine.Mldsa.mul_spec a b ha.1 hb.1) fun _ h => ⟨h.1, ha.2 ▸ hb.2 ▸ h.2⟩
theorem isQ_of_val {a : U32} {n : ℕ} (h : a.val = n) (hn : n < q) : IsQ a (n : Fq) := ⟨h ▸ hn, by rw [res, h]⟩
theorem isQ_self {a : U32} (h : a.val < q) : IsQ a (res a) := ⟨h, rfl⟩
theorem isQ_one : IsQ 1#u32 1 := ⟨by decide, by simp [res]⟩

@[step] theorem _root_.Refine.SeedEngine.Proof.reduce_word_spec (x : U64) : fq.reduce_word x ⦃ r => r.val = x.val % q ⦄ := by
  unfold fq.reduce_word
  have hx : x.val < 2 ^ 64 := x.hBounds
  step as ⟨i, ei, _⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2, _⟩
  have e2' : i2.val = 2 ^ 41 := by rw [e2]; simp [U64.size, U64.numBits]
  step as ⟨i3, e3, _⟩
  step as ⟨i4, e4, _⟩
  step as ⟨i5, e5⟩
  have ei' : i.val = x.val / 2 ^ 41 := by rw [ei, Nat.shiftRight_eq_div_pow]
  have e1' : i1.val = x.val / 2 ^ 41 * 1834752 := by
    rw [e1, core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64, ei']
    exact Nat.mod_eq_of_lt (by show _ * 1834752 < _; omega)
  have e4' : i4.val = x.val % 2 ^ 41 := by rw [e4]; exact Rust.Scalar.and_low (by omega)
  have e5' : i5.val = x.val / 2 ^ 41 * 1834752 + x.val % 2 ^ 41 := by
    rw [e5, core.num.U64.wrapping_add_val_eq, Refine.Mldsa.size64, e1', e4']; omega
  refine spec_mono (Refine.Mldsa.reduce_spec _ (by omega)) fun r hr => ?_
  rw [hr, e5', Refine.Mldsa.q_val]; show _ = _ % 8380417; omega

/-- The low bit of a shifted word. -/
theorem low_bit {U u i b : U32} (ei : i.val = U.val >>> u.val) (eb : b.val = (i &&& 1#u32).val) :
    b = 1#u32 ↔ U.val.testBit u.val := by
  rw [UScalar.eq_equiv, eb, UScalar.val_and, ei, Nat.testBit, Nat.and_comm]
  simp [Nat.one_and_eq_mod_two]
theorem leading32 (x : U32) : (core.num.U32.leading_zeros x).val = 32 - Nat.size x.val := by
  have hs : Nat.size x.val ≤ 32 := Nat.size_le.2 x.bv.isLt
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.leadingZeros]
  split
  · next h => rw [show x.val = 0 from congrArg BitVec.toNat h]; rfl
  · next h =>
    have h0 : x.val ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have e : Nat.size x.val = Nat.log 2 x.val + 1 := le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _))
      (Nat.lt_size.2 (Nat.pow_log_le_self 2 h0))
    show (32 - Nat.log 2 x.val - 1) % 2 ^ 32 = _
    omega
theorem mod_succ_bit (e k : ℕ) : e % 2 ^ (k + 1) = e % 2 ^ k + if e.testBit k then 2 ^ k else 0 := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (e / 2 ^ k) with h | h <;> simp [h]

@[step] theorem _root_.Refine.SeedEngine.Proof.powerQ_spec
    (x e : U32) (h : x.val < q) : fq.power x e ⦃ r => IsQ r (res x ^ e.val) ⦄ := by
  unfold fq.power fq.power_loop
  have hl := leading32 e
  have hs : Nat.size e.val ≤ 32 := Nat.size_le.2 e.bv.isLt
  simp only [lift, bind_tc_ok]
  step as ⟨n, en, _⟩
  have en' : n.val = Nat.size e.val := by omega
  refine span_loop steps32 _ (fun k s => IsQ s.1 (res x ^ (e.val % 2 ^ k)) ∧ IsQ s.2 (res x ^ 2 ^ k)) _ _ _ _
    ⟨by simpa [Nat.mod_one] using isQ_one, by simpa using isQ_self h⟩ ?_ ?_
  · rintro i it it' ⟨out, base⟩ - hi en ⟨ho, hb⟩
    simp only [fq.power_loop.body, en, bind_tc_ok]
    step as ⟨i1, e1, _⟩
    step as ⟨i2, e2, _⟩
    have hbit := low_bit e1 e2
    have h1 : (if i2 = 1#u32 then mldsa.ring.mul out base else ok out) ⦃ r => IsQ r (res x ^ (e.val % 2 ^ (i.val + 1))) ⦄ := by
      rw [mod_succ_bit]
      split <;> rename_i c
      · rw [if_pos (hbit.1 c), pow_add]; exact mulQ_spec _ _ ho hb
      · rw [if_neg (mt hbit.2 c)]; simpa using ho
    refine spec_bind h1 fun o ho' => spec_bind (mulQ_spec _ _ hb hb) fun b hb' => ?_
    refine (spec_ok _).2 (.inl ⟨_, rfl, ho', ?_⟩)
    rwa [pow_succ, pow_mul, pow_two]
  · rintro it it' ⟨out, base⟩ en ⟨ho, -⟩
    simp only [fq.power_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show max (0#u32).val n.val = e.val.size by rw [en']; simp, Nat.mod_eq_of_lt (Nat.lt_size_self _)] at ho

theorem pow_sub_two {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x : ZMod p) : x ^ (p - 2) = Ring.inverse x := by
  rw [Ring.inverse_eq_inv']
  by_cases h : x = 0
  · rw [h, inv_zero, zero_pow (by omega)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one h]
@[step] theorem _root_.Refine.SeedEngine.Proof.inverseQ_spec
    (x : U32) (h : x.val < q) : fq.inverse x ⦃ r => IsQ r (Ring.inverse (res x)) ⦄ := by
  unfold fq.inverse
  have hq := Refine.Mldsa.Q_val
  step as ⟨i, ei, _⟩
  refine spec_mono (powerQ_spec x i h) fun r hr => ?_
  rwa [show i.val = q - 2 by rw [ei, hq], pow_sub_two (by decide)] at hr
theorem inverseQ_spec' {y} (x : U32) (h : IsQ x y) : fq.inverse x ⦃ r => IsQ r y⁻¹ ⦄ :=
  spec_mono (inverseQ_spec x h.1) fun r hr => by rwa [h.2, Ring.inverse_eq_inv'] at hr

theorem prod_filter_succ {M : Type} [CommMonoid M] (p : ℕ → Prop) [DecidablePred p] (f : ℕ → M) (k : ℕ) :
    ∏ u ∈ (range (k + 1)).filter p, f u = (∏ u ∈ (range k).filter p, f u) * if p k then f k else 1 := by
  rw [prod_filter, prod_filter, prod_range_succ]

@[step] theorem _root_.Refine.SeedEngine.Proof.phiQ_spec (U : U32) (j s : Usize) (hj : j.val < 32) (hs : s.val ≤ 32) :
    fq.phi_at U j s ⦃ r => IsQ r (phi pointQ (-s.val) U.val j.val) ⦄ := by
  unfold fq.phi_at
  have h : fq.phi_at_loop { start := 0#u32, «end» := 32#u32 } U j s 1#u32 1#u32 ⦃ r =>
      IsQ r.1 (∏ u ∈ members U.val, (pointQ u - pointQ j.val)) ∧ IsQ r.2 (∏ u ∈ members U.val, (pointQ u + s.val)) ⦄ := by
    unfold fq.phi_at_loop
    refine span_loop steps32 _ (fun k r => IsQ r.1 (∏ u ∈ (range k).filter (U.val.testBit ·), (pointQ u - pointQ j.val)) ∧
      IsQ r.2 (∏ u ∈ (range k).filter (U.val.testBit ·), (pointQ u + s.val))) _ _ _ _
      ⟨by simpa using isQ_one, by simpa using isQ_one⟩ ?_ ?_
    · rintro u it it' ⟨a, b⟩ - hu en ⟨ha, hb⟩
      have hu : u.val < 32 := hu
      simp only [fq.phi_at_loop.body, en, bind_tc_ok]
      step as ⟨i1, e1, _⟩
      step as ⟨i2, e2, _⟩
      have hbit := low_bit e1 e2
      rw [prod_filter_succ, prod_filter_succ]
      split <;> rename_i c
      · rw [if_pos (hbit.1 c), if_pos (hbit.1 c)]
        step as ⟨x, ex⟩
        step as ⟨y, ey⟩
        have ey' : y.val = j.val := by rw [ey, UScalar.cast_val_eq]; simp; omega
        step as ⟨z, ez⟩
        refine spec_bind (subQ_spec x z (isQ_of_val ex (by show _ < 8380417; omega))
          (isQ_of_val (n := j.val + 1) (by omega) (by show _ < 8380417; omega))) fun d hd => ?_
        refine spec_bind (mulQ_spec _ _ ha hd) fun a' ha' => ?_
        step as ⟨x', ex'⟩
        step as ⟨t, et⟩
        have et' : t.val = s.val := by rw [et, UScalar.cast_val_eq]; simp; omega
        step as ⟨v, ev⟩
        refine spec_bind (mulQ_spec _ _ hb (isQ_of_val (a := v) (n := u.val + 1 + s.val) (by omega) (by show _ < 8380417; omega)))
          fun b' hb' => ?_
        exact (spec_ok _).2 (.inl ⟨_, rfl, ha', by rwa [Nat.cast_add] at hb'⟩)
      · rw [if_neg (mt hbit.2 c), if_neg (mt hbit.2 c), mul_one, mul_one]
        exact (spec_ok _).2 (.inl ⟨_, rfl, ha, hb⟩)
    · rintro it it' ⟨a, b⟩ en h
      simp only [fq.phi_at_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind h ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine spec_bind (inverseQ_spec' b hb) fun i hi => spec_mono (mulQ_spec _ _ ha hi) fun r hr => ?_
  convert hr using 1
  rw [phi, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun u _ => ?_
  rw [Ring.inverse_eq_inv', ← neg_mul_neg, ← inv_neg]; congr 2 <;> ring

theorem members_without (U : U32) {i : U32} {j : ℕ} (hj : j < 32) (h : i.val = 2 ^ j) :
    members (U &&& ~~~i).val = (members U.val).erase j := by
  ext u
  rw [mem_erase, mem_members, mem_members, UScalar.val_and, Nat.testBit_and]
  by_cases hu : u < 32
  · have : (~~~i).val.testBit u = !i.val.testBit u := by
      show (~~~i.bv).getLsbD u = !i.bv.getLsbD u
      simp [hu]
    rw [this, h, Nat.testBit_two_pow]
    by_cases c : j = u
    · simp [c]
    · simp [c, hu, Ne.symm c]
  · simp [hu]
@[step] theorem _root_.Refine.SeedEngine.Proof.lagrange_atQ_spec (U : U32) (j s : Usize) (hj : j.val < 32) (hs : s.val ≤ 32) :
    fq.lagrange_at U j s ⦃ r => IsQ r (weight pointQ (-s.val) U.val j.val) ⦄ := by
  unfold fq.lagrange_at
  step as ⟨i, ei, _⟩
  have ei' : i.val = 2 ^ j.val := by
    rw [ei, Nat.shiftLeft_eq, U32.size, U32.numBits]
    simpa using Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two hj)
  simp only [lift, bind_tc_ok]
  refine spec_bind (phiQ_spec _ j s hj hs) fun p hp => spec_mono (inverseQ_spec' p hp) fun r hr => ?_
  convert hr using 1
  rw [phi, weight, members_without U hj ei', ← prod_inv_distrib]
  refine prod_congr rfl fun u _ => ?_
  rw [Ring.inverse_eq_inv', mul_inv, inv_inv, mul_comm]
@[step] theorem _root_.Refine.SeedEngine.Proof.lagrangeQ_spec (U : U32) (j : Usize) (hj : j.val < 32) :
    fq.lagrange U j ⦃ r => IsQ r (weight pointQ 0 U.val j.val) ⦄ := by
  unfold fq.lagrange
  simpa using lagrange_atQ_spec U j 0#usize hj (by simp)
theorem _root_.Refine.SeedEngine.Proof.inQ : InQ := ⟨reduce_word_spec, fun x e h => ⟨powerQ_spec x e h, inverseQ_spec x h⟩,
  fun U j s hj hs => ⟨phiQ_spec U j s hj hs, lagrange_atQ_spec U j s hj hs, lagrangeQ_spec U j hj⟩⟩
theorem _root_.Refine.SeedEngine.Proof.inQ_holds : InQ := inQ

end Refine.SeedEngine.Proof.Residue
