import Refine.Nunatak.Proof.ValuesRing
/-! # The public test and the early test -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak
attribute [local simp] commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len ringQ lateBits

theorem iadd {x y z : I32} (e : z = core.num.I32.wrapping_add x y) (h1 : -2147483648 ≤ x.val + y.val)
    (h2 : x.val + y.val < 2147483648) : z.val = x.val + y.val := by
  rw [e, core.num.I32.wrapping_add_val_eq]; simp only [Int.bmod]; omega
theorem isub {x y z : I32} (e : z = core.num.I32.wrapping_sub x y) (h1 : -2147483648 ≤ x.val - y.val)
    (h2 : x.val - y.val < 2147483648) : z.val = x.val - y.val := by
  rw [e, core.num.I32.wrapping_sub_val_eq]; simp only [Int.bmod]; omega
theorem or_bits {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a ||| b ≤ 1 ∧ (a ||| b = 0 ↔ a = 0 ∧ b = 0) := by
  interval_cases a <;> interval_cases b <;> simp
theorem not_bit {c : Prop} [Decidable c] : 1 ^^^ (if c then 1 else 0 : ℕ) = if c then 0 else 1 := by split <;> rfl

@[step] theorem below_spec (a b : U32) (ha : a.val < 2 ^ 31) (hb : b.val < 2 ^ 31) :
    online.below a b ⦃ r => r.val = if a.val < b.val then 1 else 0 ⦄ := by
  unfold online.below
  step as ⟨i, hi⟩
  step as ⟨r, hr, _⟩
  rw [hr, hi, core.num.U32.wrapping_sub_val_eq, Scalar.size_eq, Nat.shiftRight_eq_div_pow]
  show (_ + (2 ^ 32 - _)) % 2 ^ 32 / 2 ^ 31 = _
  split <;> omega

@[step] theorem above_spec (a b : I32) (ha : a.val.natAbs < 2 ^ 30) (hb : b.val.natAbs < 2 ^ 30) :
    online.above a b ⦃ r => r.val = if b.val < a.val then 1 else 0 ⦄ := by
  unfold online.above
  step as ⟨i, hi⟩
  have hi := isub hi (by omega) (by omega)
  step as ⟨j, hj⟩
  step as ⟨r, hr, _⟩
  rw [hr, hj, IScalar.hcast_val_eq, hi, Nat.shiftRight_eq_div_pow]
  show ((_ : ℤ) % 2 ^ 32).toNat / 2 ^ 31 = _
  split <;> omega

@[step] theorem t1_low : params.T1_LOW ⦃ r => r.val = 3648 ⦄ := by
  unfold params.T1_LOW params.BETA params.COMMIT_CELL; step*
@[step] theorem t1_end : params.T1_END ⦃ r => r.val = 8376769 ⦄ := by
  unfold params.T1_END; step as ⟨i, hi⟩; step as ⟨j, hj, _⟩ <;> simp [*]
@[step] theorem t3_low : params.T3_LOW ⦃ r => r.val = 1696 ⦄ := by
  unfold params.T3_LOW params.BETA params.NONCE_CELL; step*
@[step] theorem t3_end : params.T3_END ⦃ r => r.val = 8378721 ⦄ := by
  unfold params.T3_END; step as ⟨i, hi⟩; step as ⟨j, hj, _⟩ <;> simp [*]
@[step] theorem last_top : online.LAST_TOP ⦃ r => r.val = 65472 ⦄ := by
  unfold online.LAST_TOP
  step as ⟨i, hi, _⟩
  · simp
  step as ⟨j, hj, _⟩
  · simp
  rw [hj, hi]; simp

@[step] theorem span_spec (h : U32) : online.span h ⦃ r => r.val = if h.val = 65472 then 0 else 127 ⦄ := by
  unfold online.span
  step as ⟨i, hi⟩
  split
  · rename_i e; simp [e, hi]
  · rename_i e
    have : h.val ≠ 65472 := fun e' => e (by scalar_tac)
    step as ⟨c, hc, _⟩
    · simp
    have hc' : c.val = 128 := by rw [hc, lateBits]; simp [U32.size, U32.numBits]
    step as ⟨d, hd, _⟩
    simp [this, hd, hc']

theorem nonce_window_spec (psi : Slice U32) (P : Vec 5 Fq) (h : Below q psi.val P) :
    online.nonce_window psi ⦃ r => r.val ≤ 1 ∧ (r.val = 0 ↔ ∀ i, 1696 ≤ (P i).val ∧ (P i).val < q - 1696) ⦄ := by
  obtain ⟨l, v⟩ := below_at.1 h
  unfold online.nonce_window online.nonce_window_loop
  refine index_loop _ (fun k (o : U32) => o.val ≤ 1 ∧ (o.val = 0 ↔ ∀ i : Fin (5 * 256), i.val < k →
    1696 ≤ (P i).val ∧ (P i).val < q - 1696)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < 5 * 256 := by simpa using hi
    have e0 := v ⟨i, hi⟩
    have b0 := val_lt_q (P ⟨i, hi⟩)
    simp only [online.nonce_window_loop.body, e, bind_tc_ok]
    step with at_slice as ⟨a, ha⟩
    have ea : a.val = (P ⟨i, hi⟩).val := by rw [ha]; exact e0
    step as ⟨t, ht⟩
    step as ⟨b1, hb1⟩
    step with at_slice as ⟨a', ha'⟩
    have ea' : a'.val = (P ⟨i, hi⟩).val := by rw [ha']; exact e0
    step as ⟨t', ht'⟩
    step as ⟨b2, hb2⟩
    step as ⟨c, hc, _⟩
    step as ⟨d, hd, _⟩
    step as ⟨f, hf, _⟩
    have c' : c.val = if a'.val < t'.val then 0 else 1 := by rw [hc, UScalar.val_xor, hb2]; exact not_bit
    have d' := or_bits (a := b1.val) (b := c.val) (by rw [hb1]; split <;> omega) (by rw [c']; split <;> omega)
    rw [UScalar.val_or] at hd hf
    have f' := or_bits h1 (hd ▸ d'.1)
    refine ⟨_, rfl, by rw [hf, hd]; rw [hd] at f'; exact f'.1, ?_⟩
    rw [hf, f'.2, h2, hd, d'.2, hb1, c', ea, ea', ht, ht']
    have qv := q_num
    constructor
    · rintro ⟨h3, h4, h5⟩ k hk
      by_cases e : k.val = i.val
      · obtain rfl : k = ⟨i, hi⟩ := Fin.ext e
        split_ifs at h4 h5 <;> omega
      · exact h3 k (by omega)
    · intro h3
      have := h3 ⟨i, hi⟩ (by simp)
      exact ⟨fun k hk => h3 k (by omega), by rw [if_neg (by omega)], by rw [if_pos (by omega)]⟩
  · rintro it it' o e ⟨h1, h2⟩
    simp only [online.nonce_window_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, h2.trans ⟨fun h i => h i (by simpa using i.isLt), fun h i _ => h i⟩⟩

/-- Coefficient k could take a hint, for ψ' from lo to up. -/
def Hinted (lo up w e : ℤ) : Prop :=
  261888 < (up + w - 8 * G + 432) / 16 + e ∨ -((429 - (lo + w - 8 * G)) / 16) + e ≤ -261888

theorem card_step {n : ℕ} (P : Fin n → Prop) (i : Fin n) :
    (Finset.univ.filter fun k : Fin n => k.val < i.val + 1 ∧ P k).card =
      (Finset.univ.filter fun k : Fin n => k.val < i.val ∧ P k).card + if P i then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [lt_self_iff_false, false_and, if_false, zero_add, lt_add_one, true_and]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have : k.val ≠ i.val := fun e => Finset.ne_of_mem_erase hk (Fin.ext e)
  have : k.val < i.val ↔ k.val < i.val + 1 := by omega
  simp only [this]

theorem commit_window_spec (bottom top w1 : Slice U32) (ct0 : Slice I32) (lo up : Fin (6 * 256) → ℕ)
    (W : Vec 6 (ZMod 16)) (E : Vec 6 ℤ) (h1 : nats bottom.val = List.ofFn lo) (h2 : nats top.val = List.ofFn up)
    (hw : Below 16 w1.val W) (he : IntsAre ct0.val E) (b1 : ∀ k, lo k < 2 ^ 24) (b2 : ∀ k, up k < 2 ^ 24)
    (b3 : ∀ k, (E k).natAbs ≤ 200704) :
    online.commit_window bottom top w1 ct0 ⦃ r => r.val ≤ 1 ∧ (r.val = 0 ↔ (∀ k, 3648 ≤ lo k ∧ up k < 8376769) ∧
      (Finset.univ.filter fun k => Hinted (lo k) (up k) (W k).val (E k)).card ≤ 55) ⦄ := by
  obtain ⟨l1, v1⟩ := nats_eq_iff.1 h1
  obtain ⟨l2, v2⟩ := nats_eq_iff.1 h2
  obtain ⟨l3, v3⟩ := below_at.1 hw
  obtain ⟨l4, v4⟩ := ints_eq_iff.1 he
  have loop : online.commit_window_loop ⟨0#usize, params.COMMIT_LEN⟩ bottom top w1 ct0 0#u32 0#u32 ⦃ o n => o.val ≤ 1 ∧
      (o.val = 0 ↔ ∀ k, 3648 ≤ lo k ∧ up k < 8376769) ∧
      n.val = (Finset.univ.filter fun k => Hinted (lo k) (up k) (W k).val (E k)).card ⦄ := by
    unfold online.commit_window_loop
    refine index_loop _ (fun j (x : U32 × U32) => x.1.val ≤ 1 ∧
      (x.1.val = 0 ↔ ∀ k : Fin (6 * 256), k.val < j → 3648 ≤ lo k ∧ up k < 8376769) ∧ x.2.val ≤ j ∧
      x.2.val = (Finset.univ.filter fun k : Fin (6 * 256) => k.val < j ∧ Hinted (lo k) (up k) (W k).val (E k)).card)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨o, n⟩ hi e ⟨g1, g2, g3, g4⟩
      dsimp only at g1 g2 g3 g4
      have hi : i.val < 6 * 256 := by simpa using hi
      have e1 := v1 ⟨i, hi⟩; have e2 := v2 ⟨i, hi⟩; have e3 := v3 ⟨i, hi⟩; have e4 := v4 ⟨i, hi⟩
      have c1 := b1 ⟨i, hi⟩; have c2 := b2 ⟨i, hi⟩; have c3 := ZMod.val_lt (W ⟨i, hi⟩); have c4 := b3 ⟨i, hi⟩
      dsimp only at e1 e2 e3 e4
      generalize hlo : lo ⟨i, hi⟩ = x at e1 c1
      generalize hup : up ⟨i, hi⟩ = y at e2 c2
      generalize hW : (W ⟨i, hi⟩).val = w at e3 c3
      generalize hE : E ⟨i, hi⟩ = z at e4 c4
      simp only [online.commit_window_loop.body, e, bind_tc_ok]
      step with at_slice as ⟨i1, k1⟩
      have k1 : i1.val = x := by rw [k1, e1]
      step as ⟨i2, k2⟩
      step as ⟨i3, k3⟩
      step with at_slice as ⟨i4, k4⟩
      have k4 : i4.val = y := by rw [k4, e2]
      step as ⟨i5, k5⟩
      step as ⟨i6, k6⟩
      step as ⟨i7, k7, _⟩
      step as ⟨i8, k8, _⟩
      step as ⟨o', ko, _⟩
      step with at_slice as ⟨i9, k9⟩
      have k9 : i9.val = w := by rw [k9, e3]
      step with UScalar.hcast_inBounds_spec as ⟨i10, k10⟩
      step with UScalar.hcast_inBounds_spec as ⟨i11, k11⟩
      · simp only [g_val]; scalar_tac
      rw [g_val] at k11
      step as ⟨i12, k12⟩
      step as ⟨sh, ksh⟩
      have ksh := isub ksh (by omega) (by omega)
      step with at_slice as ⟨i13, k13⟩
      have k13 : i13.val = y := by rw [k13, e2]
      step with UScalar.hcast_inBounds_spec as ⟨i14, k14⟩
      step as ⟨i15, k15⟩
      have k15 := iadd k15 (by omega) (by omega)
      step as ⟨i16, k16⟩
      have k16 := iadd k16 (by rw [hint_up]; omega) (by rw [hint_up]; omega)
      rw [hint_up] at k16
      step as ⟨i17, k17, _⟩
      rw [Scalar.shr_eq] at k17
      have k17 : i17.val = i16.val / 16 := k17
      step with at_slice as ⟨i18, k18⟩
      have k18 : i18.val = z := by rw [k18, e4]
      step as ⟨u, ku⟩
      have ku := iadd ku (by omega) (by omega)
      step with at_slice as ⟨i19, k19⟩
      have k19 : i19.val = z := by rw [k19, e4]
      step as ⟨i20, k20⟩
      have k20 := isub k20 (by rw [hint_down]; omega) (by rw [hint_down]; omega)
      rw [hint_down] at k20
      step with at_slice as ⟨i21, k21⟩
      have k21 : i21.val = x := by rw [k21, e1]
      step with UScalar.hcast_inBounds_spec as ⟨i22, k22⟩
      step as ⟨i23, k23⟩
      have k23 := isub k23 (by omega) (by omega)
      step as ⟨i24, k24, _⟩
      rw [Scalar.shr_eq] at k24
      have k24 : i24.val = i23.val / 16 := k24
      step as ⟨d, kd⟩
      have kd := isub kd (by omega) (by omega)
      step with UScalar.hcast_inBounds_spec as ⟨i25, k25⟩
      · simp only [gamma2_val]; scalar_tac
      rw [gamma2_val] at k25
      have : u.val.natAbs < 2 ^ 30 := by omega
      have : i25.val.natAbs < 2 ^ 30 := by omega
      step as ⟨i26, k26⟩
      step with UScalar.hcast_inBounds_spec as ⟨i27, k27⟩
      · simp only [gamma2_val]; scalar_tac
      rw [gamma2_val] at k27
      step as ⟨i28, k28⟩
      have : d.val.natAbs < 2 ^ 30 := by omega
      have : i28.val.natAbs < 2 ^ 30 := by omega
      step as ⟨i29, k29⟩
      step as ⟨i30, k30, _⟩
      step as ⟨i31, k31, _⟩
      step as ⟨n', kn⟩
      have j7 : i7.val = if i4.val < i5.val then 0 else 1 := by rw [k7, UScalar.val_xor, k6]; exact not_bit
      have j30 : i30.val = if i28.val < d.val then 0 else 1 := by rw [k30, UScalar.val_xor, k29]; exact not_bit
      rw [UScalar.val_or] at k8 ko k31
      have j8 := or_bits (a := i3.val) (b := i7.val) (by rw [k3]; split <;> omega) (by rw [j7]; split <;> omega)
      have jo := or_bits g1 (k8 ▸ j8.1)
      have j31 := or_bits (a := i26.val) (b := i30.val) (by rw [k26]; split <;> omega) (by rw [j30]; split <;> omega)
      rw [← k31] at j31
      have hint : i31.val = if Hinted x y w z then 1 else 0 := by
        have : i31.val = 0 ↔ ¬ Hinted x y w z := by
          rw [j31.2, k26, j30, Hinted]
          have gv : ((G : ℕ) : ℤ) = 523776 := rfl
          have eu : u.val = ((y : ℤ) + w - 8 * 523776 + 432) / 16 + z := by omega
          have ed : d.val = -((429 - ((x : ℤ) + w - 8 * 523776)) / 16) + z := by omega
          have e25 : i25.val = 261888 := k25
          have e28 : i28.val = -261888 := by omega
          rw [gv, ← eu, ← ed, e25, e28]
          split_ifs <;> simp <;> omega
        split_ifs with c
        · have := j31.1; have : i31.val ≠ 0 := by tauto
          omega
        · exact this.2 c
      have kn : n'.val = n.val + i31.val := by
        rw [kn, core.num.U32.wrapping_add_val_eq, Scalar.size_eq]
        exact Nat.mod_eq_of_lt (by have := j31.1; show _ < 2 ^ 32; omega)
      refine ⟨_, rfl, by rw [ko, k8]; rw [k8] at jo; exact jo.1, ?_, by have := j31.1; dsimp only; omega, ?_⟩
      · dsimp only
        rw [ko, jo.2, g2, k8, j8.2, k3, j7, k1, k2, k4, k5]
        constructor
        · rintro ⟨h3, h4, h5⟩ k hk
          by_cases e : k.val = i.val
          · obtain rfl : k = ⟨i, hi⟩ := Fin.ext e
            rw [hlo, hup]
            split_ifs at h4 h5 <;> omega
          · exact h3 k (by omega)
        · intro h3
          have := h3 ⟨i, hi⟩ (by simp)
          rw [hlo, hup] at this
          exact ⟨fun k hk => h3 k (by omega), by rw [if_neg (by omega)], by rw [if_pos (by omega)]⟩
      · dsimp only
        rw [kn, g4, hint, ← hlo, ← hup, ← hW, ← hE]
        exact (card_step (fun k => Hinted (lo k) (up k) (W k).val (E k)) ⟨i, hi⟩).symm
    · rintro it it' ⟨o, n⟩ e ⟨g1, g2, _, g4⟩
      simp only [online.commit_window_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, g1, g2.trans ⟨fun h i => h i (by simpa using i.isLt), fun h i _ => h i⟩, g4.trans ?_⟩
      rw [commitLen]
      have (k : Fin (6 * 256)) : (k.val < 1536) = True := eq_true k.isLt
      simp only [this, true_and]
  unfold online.commit_window
  step with loop as ⟨o, n, g1, g2, g3⟩
  have : n.val ≤ 1536 := g3 ▸ (Finset.card_le_univ _).trans (by simp)
  step as ⟨i, hi⟩
  · simp [U32.max, U32.numBits]
  rw [omega_val] at hi
  step as ⟨a, ha⟩
  step as ⟨b, hb, _⟩
  have j : b.val = if n.val < i.val then 0 else 1 := by rw [hb, UScalar.val_xor, ha]; exact not_bit
  have k := or_bits g1 (show b.val ≤ 1 by rw [j]; split <;> omega)
  rw [UScalar.val_or]
  refine ⟨k.1, ?_⟩
  rw [k.2, g2, j, ← g3, hi]
  split_ifs <;> simp <;> omega

theorem zero_iff (x : U32) : decide (x = 0#u32) = true ↔ x.val = 0 := by
  simp only [decide_eq_true_eq]; constructor <;> intro h <;> scalar_tac

@[step] theorem passes_spec (psi psi2 w1 : Slice U32) (ct0 : Slice I32) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (P : Vec 5 Fq)
    (P' : Vec 6 Fq) (W : Vec 6 (ZMod 16)) (h1 : Below q psi.val P) (h2 : Below q psi2.val P') (hw : Below 16 w1.val W)
    (ht : IntsAre ct0.val (scale c (low t))) (hc : Ball c) :
    online.passes psi psi2 w1 ct0 ⦃ b => b = true ↔ Passes t c (W, P', P) ⦄ := by
  unfold online.passes
  step with commit_window_spec psi2 psi2 w1 ct0 (fun k => (P' k).val) (fun k => (P' k).val) W _ h2 h2 hw ht
    (fun k => by have := val_lt_q (P' k); omega) (fun k => by have := val_lt_q (P' k); omega) (ct0_small hc t) as ⟨a, a1, a2⟩
  step with nonce_window_spec psi P h1 as ⟨b, b1, b2⟩
  step as ⟨d, hd, _⟩
  step as ⟨f, hf⟩
  rw [hf, zero_iff, hd, UScalar.val_or, (or_bits a1 b1).2, a2, b2, and_assoc]
  exact and_congr Iff.rfl (and_congr (iff_of_eq (congrArg (fun s : Finset (Fin (6 * 256)) => s.card ≤ 55)
    (Finset.ext fun k => by simp only [Finset.mem_filter]; rfl))) Iff.rfl)

@[step] theorem early_spec (own : online.Responses) (high w1 : Slice U32) (ct0 : Slice I32) (t : Vec 6 Fq)
    (c : Fin 256 → ℤ) (A C : Vec 6 Fq) (hi : Vec 6 (Fin (2 ^ 16))) (W : Vec 6 (ZMod 16))
    (ha : Below q (own.commit.val[0]!).val A) (hb : Below q (own.commit.val[1]!).val C) (hh : Fins high.val hi)
    (htop : ∀ k, (hi k).val ≤ 65472) (hw : Below 16 w1.val W) (ht : IntsAre ct0.val (scale c (low t))) (hc : Ball c) :
    online.early own high w1 ct0 ⦃ b => b = true ↔ EarlyRule.specified.opens t c W (A + C) hi ⦄ := by
  obtain ⟨l1, v1⟩ := below_at.1 ha
  obtain ⟨l2, v2⟩ := below_at.1 hb
  obtain ⟨l3, v3⟩ := fins_iff.1 hh
  let lo (k : Fin (6 * 256)) : ℕ := ((A + C) k + ((128 * (hi k).val : ℕ) : Fq)).val
  let up (k : Fin (6 * 256)) : ℕ := lo k + if (hi k).val = 65472 then 0 else 127
  have loop (b0 t0 : alloc.vec.Vec U32) (m1 : b0.val.length = 1536) (m2 : t0.val.length = 1536) :
      online.early_loop ⟨0#usize, params.COMMIT_LEN⟩ own high b0 t0 ⦃ x y =>
        nats x.val = List.ofFn lo ∧ nats y.val = List.ofFn up ⦄ := by
    unfold online.early_loop
    refine index_loop _ (fun j (x : alloc.vec.Vec U32 × alloc.vec.Vec U32) => x.1.val.length = 1536 ∧
      x.2.val.length = 1536 ∧ ∀ k : Fin (6 * 256), k.val < j → (x.1.val[k.val]!).val = lo k ∧ (x.2.val[k.val]!).val = up k)
      _ _ _ _ (by simp) ⟨m1, m2, by simp⟩ ?_ ?_
    · rintro i it it' ⟨x, y⟩ hi' e ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have hi' : i.val < 6 * 256 := by simpa using hi'
      have e1 := v1 ⟨i, hi'⟩; have e2 := v2 ⟨i, hi'⟩; have e3 := v3 ⟨i, hi'⟩
      have c1 := val_lt_q (A ⟨i, hi'⟩); have c2 := val_lt_q (C ⟨i, hi'⟩); have c3 := htop ⟨i, hi'⟩
      dsimp only at e1 e2 e3
      have qv := q_num
      simp only [online.early_loop.body, e, bind_tc_ok]
      step with at_zero as ⟨w, hw⟩
      subst hw
      step with at_vecu as ⟨i1, k1⟩
      rw [← k1] at e1
      step with at_one as ⟨w, hw⟩
      subst hw
      step with at_vecu as ⟨i2, k2⟩
      rw [← k2] at e2
      step with Mldsa.add_spec as ⟨i3, k3, k3'⟩
      step with at_slice as ⟨i4, k4⟩
      rw [← k4] at e3
      step as ⟨i5, k5, _⟩
      · simp
      have k5 : i5.val = 128 * (hi ⟨i, hi'⟩).val := by
        rw [k5, lateBits, Nat.shiftLeft_eq, e3, U32.size, U32.numBits]
        show _ % 2 ^ 32 = _
        omega
      step with Mldsa.add_spec as ⟨i6, k6, k6'⟩
      have j6 : i6.val = lo ⟨i, hi'⟩ := residue_of_cast k6 (by rw [k6', k3', k5, e1, e2]; simp)
      step as ⟨_, back, _, hb⟩
      subst hb
      step with at_vecu as ⟨i7, k7⟩
      have k7 : i7 = i6 := by rw [k7]; simp_lists
      step with at_slice as ⟨i8, k8⟩
      rw [← k4] at k8
      step as ⟨i9, k9⟩
      step as ⟨i10, k10⟩
      have j10 : i10.val = up ⟨i, hi'⟩ := by
        rw [k10, core.num.U32.wrapping_add_val_eq, Scalar.size_eq, k7, k9, k8, e3, j6]
        exact Nat.mod_eq_of_lt (by rw [← j6]; show _ < 2 ^ 32; split <;> omega)
      step as ⟨_, back, _, hb⟩
      subst hb
      refine ⟨_, rfl, by simp [g1], by simp [g2], fun k hk => ?_⟩
      dsimp only
      by_cases e : k.val = i.val
      · obtain rfl : k = ⟨i, hi'⟩ := Fin.ext e
        rw [← j6, ← j10]; constructor <;> simp_lists
      · rw [← (g3 k (by omega)).1, ← (g3 k (by omega)).2]; constructor <;> simp_lists
    · rintro it it' ⟨x, y⟩ e ⟨g1, g2, g3⟩
      simp only [online.early_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, nats_eq_iff.2 ⟨g1, fun k => (g3 k (by simpa using k.isLt)).1⟩,
        nats_eq_iff.2 ⟨g2, fun k => (g3 k (by simpa using k.isLt)).2⟩⟩
  have blo : ∀ k, lo k < 8380417 := fun k => val_lt_q _
  unfold online.early
  step with zeros_spec as ⟨b0, m1⟩
  step with zeros_spec as ⟨t0, m2⟩
  step with loop b0 t0 (by simpa using m1) (by simpa using m2) as ⟨x, y, hx, hy⟩
  step with commit_window_spec x.deref y.deref w1 ct0 lo up W _ (by rwa [deref_val]) (by rwa [deref_val]) hw ht
    (fun k => by have := blo k; omega) (fun k => by have := blo k; simp only [up]; split <;> omega) (ct0_small hc t)
    as ⟨a, a1, a2⟩
  step as ⟨f, hf⟩
  step
  step
  rw [hf, zero_iff, a2]
  show _ ↔ (∀ k, (hi k).val ≤ 65472) ∧ Early t c W (A + C) hi
  rw [and_iff_right htop]
  refine and_congr (forall_congr' fun k => ?_) (iff_of_eq (congrArg (fun s : Finset (Fin (6 * 256)) => s.card ≤ 55)
    (Finset.ext fun k => ?_)))
  · show 3648 ≤ lo k ∧ lo k + (if (hi k).val = 65472 then 0 else 127) < 8376769 ↔ (3648 : ℤ) ≤ lo k ∧ (lo k + if (hi k).val = 65472 then 0 else 127 : ℤ) < (8380417 : ℕ) - 3648
    split <;> omega
  · have : (up k : ℤ) = lo k + if (hi k).val = 65472 then 0 else 127 := by simp only [up]; split <;> simp
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr Iff.rfl ?_
    show Hinted (lo k) (up k) _ _ ↔ _
    rw [this]
    rfl

end Refine.Nunatak
