import Refine.Stateless.Proof.SignRing
/-! # The tests (T1) to (T3) -/
noncomputable section
namespace Refine.Stateless.Sign
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open _root_.Nunatak (G ctOf cOf)
open Refine.Nunatak hiding commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len deref_val
  rows_spec transform_spec below_spec above_spec t1_low t1_end t3_low t3_end signature_spec Hinted
open nunatak_stateless
attribute [local simp] commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len k_val l_val parties_val
  beta_val tilde_len ringQ

@[step] theorem below_spec (a b : U32) (ha : a.val < 2 ^ 31) (hb : b.val < 2 ^ 31) :
    sign.below a b ⦃ r => r.val = if a.val < b.val then 1 else 0 ⦄ := Nunatak.below_spec a b ha hb
@[step] theorem above_spec (a b : I32) (ha : a.val.natAbs < 2 ^ 30) (hb : b.val.natAbs < 2 ^ 30) :
    sign.above a b ⦃ r => r.val = if b.val < a.val then 1 else 0 ⦄ := Nunatak.above_spec a b ha hb
@[step] theorem t1_low : params.T1_LOW ⦃ r => r.val = 3728 ⦄ := by
  unfold params.T1_LOW params.BETA; step*
@[step] theorem t1_end : params.T1_END ⦃ r => r.val = 8376689 ⦄ := by
  unfold params.T1_END; step as ⟨i, hi⟩; step as ⟨j, hj, _⟩ <;> simp [*]
@[step] theorem t3_low : params.T3_LOW ⦃ r => r.val = 1696 ⦄ := by
  unfold params.T3_LOW params.BETA; step*
@[step] theorem t3_end : params.T3_END ⦃ r => r.val = 8378785 ⦄ := by
  unfold params.T3_END params.BETA
  step as ⟨i, hi, _⟩
  · simp
  step as ⟨j, hj⟩
  simp at hi
  step as ⟨k, hk, _⟩
  omega

/-- Polynomial p of the words has a value outside [lo, hi). -/
def Out (v : List U32) (lo hi p : ℕ) : Prop := ∃ j < 256, ¬ (lo ≤ (v[256 * p + j]!).val ∧ (v[256 * p + j]!).val < hi)

theorem outside_inner (v : Slice U32) (lo hi : U32) (p : Usize) (hl : 256 * (p.val + 1) ≤ v.val.length)
    (hv : ∀ i < v.val.length, (v.val[i]!).val < 2 ^ 31) (h1 : lo.val < 2 ^ 31) (h2 : hi.val < 2 ^ 31) :
    sign.first_outside_loop0_loop0 ⟨0#usize, 256#usize⟩ v lo hi p 0#u32 ⦃ o =>
      o.val = if Out v.val lo.val hi.val p.val then 1 else 0 ⦄ := by
  have := v.property
  unfold sign.first_outside_loop0_loop0
  refine index_loop _ (fun k (o : U32) => o.val ≤ 1 ∧ (o.val = 0 ↔ ∀ j < k,
    lo.val ≤ (v.val[256 * p.val + j]!).val ∧ (v.val[256 * p.val + j]!).val < hi.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' o hj e ⟨g1, g2⟩
    have hj : j.val < 256 := hj
    simp only [sign.first_outside_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, hi1⟩
    step with at_slice as ⟨x, hx⟩
    have bx : x.val < 2 ^ 31 := hx ▸ hv _ (by omega)
    rw [hi1, ei] at hx
    step as ⟨b1, hb1⟩
    step as ⟨b2, hb2⟩
    step as ⟨c, hc, _⟩
    step as ⟨d, hd, _⟩
    step as ⟨f, hf, _⟩
    have c' : c.val = if x.val < hi.val then 0 else 1 := by rw [hc, UScalar.val_xor, hb2]; exact not_bit
    have d' := or_bits (a := b1.val) (b := c.val) (by rw [hb1]; split <;> omega) (by rw [c']; split <;> omega)
    rw [UScalar.val_or] at hd hf
    have f' := or_bits g1 (hd ▸ d'.1)
    refine ⟨_, rfl, by rw [hf, hd]; rw [hd] at f'; exact f'.1, ?_⟩
    rw [hf, f'.2, g2, hd, d'.2, hb1, c', Nat.forall_lt_succ_right, ← hx]
    refine and_congr_right fun _ => ?_
    split_ifs <;> simp <;> omega
  · rintro it it' o e ⟨g1, g2⟩
    simp only [sign.first_outside_loop0_loop0.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    split
    · rename_i c
      obtain ⟨j, hj, c⟩ := c
      have : o.val ≠ 0 := fun z => c (g2.1 z j hj)
      omega
    · rename_i c
      exact g2.2 fun j hj => by_contra fun h => c ⟨j, hj, h⟩

theorem select_val (a b o : U32) (c : Prop) [Decidable c] (h : o.val = if c then 1 else 0) :
    ((a &&& core.num.U32.wrapping_sub 0#u32 o) ||| (b &&& ~~~ core.num.U32.wrapping_sub 0#u32 o)).val =
      if c then a.val else b.val := by
  by_cases hc : c
  · obtain rfl : o = 1#u32 := UScalar.eq_of_val_eq (by simpa [hc] using h)
    rw [if_pos hc]
    show (a.bv &&& BitVec.allOnes 32 ||| b.bv &&& ~~~ BitVec.allOnes 32).toNat = _
    simp
  · obtain rfl : o = 0#u32 := UScalar.eq_of_val_eq (by simpa [hc] using h)
    rw [if_neg hc]
    show (a.bv &&& 0#32 ||| b.bv &&& ~~~ 0#32).toNat = _
    simp

/-- r is the least place below n with the property P, or n if there is none. -/
def Least (n : ℕ) (P : ℕ → Prop) (r : ℕ) : Prop := r ≤ n ∧ (r < n → P r) ∧ ∀ p < r, ¬ P p

theorem first_outside_spec (v : Slice U32) (count : Usize) (lo hi : U32) (hc : count.val ≤ 6)
    (hl : 256 * count.val ≤ v.val.length) (hv : ∀ i < v.val.length, (v.val[i]!).val < 2 ^ 31) (h1 : lo.val < 2 ^ 31)
    (h2 : hi.val < 2 ^ 31) :
    sign.first_outside v count lo hi ⦃ r => Least count.val (Out v.val lo.val hi.val) r.val ⦄ := by
  unfold sign.first_outside sign.first_outside_loop0
  step as ⟨f, hf⟩
  have hf : f.val = count.val := by rw [hf]; simp; omega
  refine index_loop _ (fun k (r : U32) => count.val - k ≤ r.val ∧ r.val ≤ count.val ∧
    (r.val < count.val → Out v.val lo.val hi.val r.val) ∧ ∀ p < r.val, count.val - k ≤ p → ¬ Out v.val lo.val hi.val p)
    _ _ _ _ (by simp) ⟨by simp [hf], by omega, by omega, fun p h h' => by simp at h'; omega⟩ ?_ ?_
  · rintro k it it' r hk e ⟨g1, g2, g3, g4⟩
    simp only [sign.first_outside_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei, _⟩
    step as ⟨p, hp, _⟩
    step with outside_inner v lo hi p (by omega) hv h1 h2 as ⟨o, ho⟩
    simp only [lift, bind_tc_ok]
    have e1 : (UScalar.cast .U32 p).val = p.val := by simp; omega
    have s := select_val (UScalar.cast .U32 p) r o _ ho
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [s, e1]
    split
    · rename_i c
      exact ⟨by omega, by omega, fun _ => c, fun x h h' => by omega⟩
    · rename_i c
      refine ⟨by omega, g2, g3, fun x h h' => ?_⟩
      by_cases e : x = p.val
      · exact e ▸ c
      · exact g4 x h (by omega)
  · rintro it it' r e ⟨_, g2, g3, g4⟩
    simp only [sign.first_outside_loop0.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, g2, g3, fun p h => g4 p h (by omega)⟩

theorem find_least {n r : ℕ} {P : ℕ → Prop} {Q : Fin n → Prop} [DecidablePred Q] (h : Least n P r) (e : ∀ p, Q p ↔ P p.val) :
    ((List.finRange n).find? fun p => decide (Q p)).map (·.val) = if r < n then some r else none := by
  split
  · rename_i c
    have : (List.finRange n).find? (fun p => decide (Q p)) = some ⟨r, c⟩ := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simpa [e] using h.2.1 c, r, by simpa using c, by simp, fun j hj => ?_⟩
      simpa [e] using h.2.2 j hj
    rw [this]; rfl
  · rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro p _
    simpa [e] using h.2.2 p (by have := p.isLt; have := h.1; omega)

theorem out_iff {n : ℕ} {v : List U32} {x : Vec n Fq} (h : Below q v x) (lo hi : ℕ) (p : Fin n) :
    (∃ k : Fin 256, ¬ (lo ≤ (x (finProdFinEquiv (p, k))).val ∧ (x (finProdFinEquiv (p, k))).val < hi)) ↔
      Out v lo hi p.val := by
  have e (k : Fin 256) : (x (finProdFinEquiv (p, k))).val = (v[256 * p.val + k.val]!).val := by
    rw [← (below_at.1 h).2, place_val]
  simp only [e]
  exact ⟨fun ⟨k, c⟩ => ⟨k, k.isLt, c⟩, fun ⟨k, hk, c⟩ => ⟨⟨k, hk⟩, c⟩⟩
theorem words_small {n : ℕ} {v : List U32} {x : Fin n → Fq} (h : Below q v x) : ∀ i < v.length, (v[i]!).val < 2 ^ 31 :=
  fun i hi => by
    obtain ⟨l, e⟩ := below_at.1 h
    have := val_lt_q (x ⟨i, by omega⟩)
    rw [← e] at this
    dsimp only at this
    omega
theorem firstLow_none {x : Vec 6 Fq} : firstLow x = none ↔ ∀ k, InLowWindow (x k) := by
  simp only [firstLow, List.find?_eq_none, List.mem_finRange, decide_eq_true_eq, not_exists, not_not, forall_true_left]
  exact ⟨fun h k => finProdFinEquiv.apply_symm_apply k ▸ h k.divNat k.modNat, fun h p k => h _⟩
theorem firstResp_none {x : Vec 5 Fq} : firstResp x = none ↔ ∀ k, InResponseWindow (x k) := by
  simp only [firstResp, List.find?_eq_none, List.mem_finRange, decide_eq_true_eq, not_exists, not_not, forall_true_left]
  exact ⟨fun h k => finProdFinEquiv.apply_symm_apply k ▸ h k.divNat k.modNat, fun h p k => h _⟩

theorem add_i32 (x y : I32) (h1 : -2147483648 ≤ x.val + y.val) (h2 : x.val + y.val < 2147483648) :
    x + y ⦃ z => z.val = x.val + y.val ⦄ := I32.add_spec (by scalar_tac) (by scalar_tac)
theorem sub_i32 (x y : I32) (h1 : -2147483648 ≤ x.val - y.val) (h2 : x.val - y.val < 2147483648) :
    x - y ⦃ z => z.val = x.val - y.val ⦄ := I32.sub_spec (by scalar_tac) (by scalar_tac)

/-- Coefficient k could take a hint. -/
def Hinted (y w e : ℤ) : Prop :=
  261888 < (y + w - 8 * G + 576) / 16 + e ∨ -((572 - (y + w - 8 * G)) / 16) + e ≤ -261888

theorem hints_spec (psi2 : Slice U32) (w1 : Slice U8) (ct0 : Slice I32) (P : Vec 6 Fq) (W : Vec 6 (ZMod 16)) (E : Vec 6 ℤ)
    (h1 : Below q psi2.val P) (hw : Below 16 w1.val W) (he : IntsAre ct0.val E) (b3 : ∀ k, (E k).natAbs ≤ 200704) :
    sign.hints psi2 w1 ct0 ⦃ n => n.val = (Finset.univ.filter fun k => Hinted (P k).val (W k).val (E k)).card ⦄ := by
  obtain ⟨l1, v1⟩ := below_at.1 h1
  obtain ⟨l3, v3⟩ := below_at.1 hw
  obtain ⟨l4, v4⟩ := ints_eq_iff.1 he
  unfold sign.hints sign.hints_loop
  refine index_loop _ (fun j (x : U32) => x.val ≤ j ∧
    x.val = (Finset.univ.filter fun k : Fin (6 * 256) => k.val < j ∧ Hinted (P k).val (W k).val (E k)).card)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' n hi e ⟨g3, g4⟩
    have hi : i.val < 6 * 256 := by simpa using hi
    have e1 := v1 ⟨i, hi⟩; have e3 := v3 ⟨i, hi⟩; have e4 := v4 ⟨i, hi⟩
    have c1 := val_lt_q (P ⟨i, hi⟩); have c3 := ZMod.val_lt (W ⟨i, hi⟩); have c4 := b3 ⟨i, hi⟩
    dsimp only at e1 e3 e4
    generalize hP : (P ⟨i, hi⟩).val = x at e1 c1
    generalize hW : (W ⟨i, hi⟩).val = w at e3 c3
    generalize hE : E ⟨i, hi⟩ = z at e4 c4
    simp only [sign.hints_loop.body, e, bind_tc_ok]
    step with at_slice as ⟨i1, k1⟩
    have k1 : i1.val = x := by rw [k1, e1]
    step with UScalar.hcast_inBounds_spec as ⟨i2, k2⟩
    step with at_slice as ⟨i3, k3⟩
    have k3 : i3.val = w := by rw [k3, e3]
    step with UScalar.hcast_inBounds_spec as ⟨i4, k4⟩
    step as ⟨i5, k5⟩
    have k5 := iadd k5 (by omega) (by omega)
    step with UScalar.hcast_inBounds_spec as ⟨i6, k6⟩
    · simp only [g_val]; scalar_tac
    rw [g_val] at k6
    step as ⟨i7, k7⟩
    step as ⟨y, ky⟩
    have ky := isub ky (by omega) (by omega)
    step with IScalar.cast_inBounds_spec as ⟨i8, k8⟩
    · simp only [hint_up]; scalar_tac
    rw [hint_up] at k8
    step with add_i32 y i8 (by omega) (by omega) as ⟨i9, k9⟩
    step as ⟨i10, k10, _⟩
    rw [Scalar.shr_eq] at k10
    have k10 : i10.val = i9.val / 16 := k10
    step with at_slice as ⟨i11, k11⟩
    have k11 : i11.val = z := by rw [k11, e4]
    step with add_i32 i10 i11 (by omega) (by omega) as ⟨u, ku⟩
    step with IScalar.cast_inBounds_spec as ⟨i12, k12⟩
    · simp only [hint_down]; scalar_tac
    rw [hint_down] at k12
    step with sub_i32 i12 y (by omega) (by omega) as ⟨i13, k13⟩
    step as ⟨i14, k14, _⟩
    rw [Scalar.shr_eq] at k14
    have k14 : i14.val = i13.val / 16 := k14
    step as ⟨i15, k15⟩
    step with at_slice as ⟨i16, k16⟩
    have k16 : i16.val = z := by rw [k16, e4]
    step with add_i32 i15 i16 (by omega) (by omega) as ⟨d, kd⟩
    have : u.val.natAbs < 2 ^ 30 := by omega
    step with above_spec u params.GAMMA2 this (by simp) as ⟨i17, k17⟩
    step as ⟨i18, k18⟩
    · simp only [gamma2_val]; scalar_tac
    rw [gamma2_val] at k17 k18
    have : d.val.natAbs < 2 ^ 30 := by omega
    have : i18.val.natAbs < 2 ^ 30 := by omega
    step as ⟨i19, k19⟩
    step as ⟨i20, k20, _⟩
    step as ⟨i21, k21, _⟩
    have j20 : i20.val = if i18.val < d.val then 0 else 1 := by rw [k20, UScalar.val_xor, k19]; exact not_bit
    rw [UScalar.val_or] at k21
    have j21 := or_bits (a := i17.val) (b := i20.val) (by rw [k17]; split <;> omega) (by rw [j20]; split <;> omega)
    rw [← k21] at j21
    have hint : i21.val = if Hinted x w z then 1 else 0 := by
      have : i21.val = 0 ↔ ¬ Hinted x w z := by
        rw [j21.2, k17, j20, Hinted]
        have gv : ((G : ℕ) : ℤ) = 523776 := rfl
        have eu : u.val = ((x : ℤ) + w - 8 * 523776 + 576) / 16 + z := by omega
        have ed : d.val = -((572 - ((x : ℤ) + w - 8 * 523776)) / 16) + z := by omega
        have e18 : i18.val = -261888 := by omega
        rw [gv, ← eu, ← ed, e18]
        split_ifs <;> simp <;> omega
      split_ifs with c
      · have := j21.1; have : i21.val ≠ 0 := by tauto
        omega
      · exact this.2 c
    have := j21.1
    step as ⟨n', kn⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [kn, g4, hint, ← hP, ← hW, ← hE]
    exact (card_step (fun k => Hinted (P k).val (W k).val (E k)) ⟨i, hi⟩).symm
  · rintro it it' n e ⟨_, g4⟩
    simp only [sign.hints_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, g4.trans ?_⟩
    rw [commitLen]
    have (k : Fin (6 * 256)) : (k.val < 1536) = True := eq_true k.isLt
    simp only [this, true_and]

@[step] theorem low_test_spec (v : Slice U32) (w : Slice U8) (e : Slice I32) (ψ : Vec 6 Fq) (w1 : Vec 6 (ZMod 16))
    (t : Vec 6 Fq) (c : Fin 256 → ℤ) (hv : Below q v.val ψ) (hw : Below 16 w.val w1) (hc : Ball c)
    (he : IntsAre e.val (scale c (Common.low t))) : sign.low_test v w e ⦃ r => match r with
      | .Pass => PassesLow t c w1 ψ
      | .Window p => (firstLow ψ).map (·.val) = some p.val
      | .Hints => firstLow ψ = none ∧ ¬ FewHints t c w1 ψ ⦄ := by
  have l := hv.length
  unfold sign.low_test
  step as ⟨lo, hlo⟩
  step as ⟨hi, hhi⟩
  step with first_outside_spec v params.K lo hi (by simp) (by simp [l]) (words_small hv) (by omega) (by omega) as ⟨f, hf⟩
  rw [k_val, hlo, hhi] at hf
  have key : (firstLow ψ).map (·.val) = if f.val < 6 then some f.val else none :=
    find_least hf fun p => out_iff hv 3728 8376689 p
  step as ⟨f', hf'⟩
  subst hf'
  step as ⟨g, hg⟩
  have hg : g.val = f'.val := by rw [hg]; simp
  split
  · rename_i c1
    have : f'.val < 6 := by have := k_val; scalar_tac
    simp only [WP.spec_ok]
    rw [key, if_pos this, hg]
  · rename_i c1
    have : ¬ f'.val < 6 := by have := k_val; scalar_tac
    rw [if_neg this, Option.map_eq_none_iff] at key
    step with hints_spec v w e ψ w1 _ hv hw he (ct0_small hc t) as ⟨n, hn⟩
    have few : FewHints t c w1 ψ ↔ n.val ≤ 55 := by
      rw [hn]
      exact iff_of_eq (congrArg (fun s : Finset (Fin (6 * 256)) => s.card ≤ 55)
        (Finset.ext fun k => by simp only [Finset.mem_filter]; rfl))
    have : n.val ≤ 1536 := hn ▸ (Finset.card_le_univ _).trans (by simp)
    step as ⟨o, ho⟩
    have ho : o.val = 55 := by rw [ho]; simp
    step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb, _⟩
    have j : b.val = if n.val < i.val then 0 else 1 := by rw [hb, UScalar.val_xor, ha]; exact not_bit
    step as ⟨b', hb'⟩
    subst hb'
    split
    · rename_i c2
      have : b'.val = 1 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨key, ?_⟩
      rw [few]; split at j <;> omega
    · rename_i c2
      have : b'.val ≠ 1 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨firstLow_none.1 key, ?_⟩
      rw [few]; split at j <;> omega

@[step] theorem window_fails_spec (v : Slice U32) (x : Fin 256 → Fq) (hv : Below q v.val x) :
    sign.window_fails v ⦃ b => b = true ↔ ∃ k, ¬ InLowWindow (x k) ⦄ := by
  obtain ⟨l, e⟩ := below_at.1 hv
  unfold sign.window_fails
  step as ⟨lo, hlo⟩
  step as ⟨hi, hhi⟩
  step with first_outside_spec v 1#usize lo hi (by simp) (by simp [l]) (words_small hv) (by omega) (by omega) as ⟨f, hf⟩
  rw [hlo, hhi] at hf
  step as ⟨f', hf'⟩
  subst hf'
  have o : (∃ k, ¬ InLowWindow (x k)) ↔ Out v.val 3728 8376689 0 := by
    simp only [Out, InLowWindow, ← e, Nat.mul_zero, Nat.zero_add]
    exact ⟨fun ⟨k, c⟩ => ⟨k, k.isLt, c⟩, fun ⟨k, hk, c⟩ => ⟨⟨k, hk⟩, c⟩⟩
  rw [zero_iff, o]
  exact ⟨fun z => z ▸ hf.2.1 (by simp [z]), fun h => by_contra fun z => hf.2.2 0 (by omega) h⟩

@[step] theorem high_test_spec (v : Slice U32) (ψ : Vec 5 Fq) (hv : Below q v.val ψ) :
    sign.high_test v ⦃ r => r.map (·.val) = (firstResp ψ).map (·.val) ⦄ := by
  have l := hv.length
  unfold sign.high_test
  step as ⟨lo, hlo⟩
  step as ⟨hi, hhi⟩
  step with first_outside_spec v params.L lo hi (by simp) (by simp [l]) (words_small hv) (by omega) (by omega) as ⟨f, hf⟩
  rw [l_val, hlo, hhi] at hf
  have key : (firstResp ψ).map (·.val) = if f.val < 5 then some f.val else none :=
    find_least hf fun p => out_iff hv 1696 8378785 p
  step as ⟨f', hf'⟩
  subst hf'
  step as ⟨g, hg⟩
  have hg : g.val = f'.val := by rw [hg]; simp
  split
  · rename_i c1
    have : f'.val < 5 := by have := l_val; scalar_tac
    simp only [WP.spec_ok]
    rw [key, if_pos this, ← hg]; rfl
  · rename_i c1
    have : ¬ f'.val < 5 := by have := l_val; scalar_tac
    simp only [WP.spec_ok]
    rw [key, if_neg this]; rfl

end Refine.Stateless.Sign
