import Refine.Nunatak.Proof.ValuesWindow
import Refine.Nunatak.Proof.ValuesHash
import Refine.Nunatak.Proof.Tags
/-! # The arithmetic of signing: the expected tag and the response, with the lemmas of the other files of values -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak
attribute [local simp] commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len ringQ lateBits

@[step] theorem expected_spec (i : Signer) (S : Setting) (L : Link) (batch : online.BatchHeld) (held : online.Held)
    (c : Mldsa.Poly) (other : online.Other) (x : Fin 256 → ℤ) (v : ModPair) (hb : HoldsBatch i S L batch)
    (hh : HoldsAttempt i S held) (hc : IsChallenge c x) (hv : IsPair other.nonce.val other.commit.val v) :
    online.expected batch held c other ⦃ t => IsTag t (expectedTag S.r x i.rev v) ⦄ := by
  unfold online.expected
  step with plus_spec _ _ hh.keys.1 hh.keys.2.1 as ⟨a, ha⟩
  step with combine_spec c batch.key_masks.deref hc (by rw [deref_val]; exact hb.masks) as ⟨a1, h1⟩
  step with plus_spec _ _ ha h1 as ⟨m, hm⟩
  step with apply_spec batch.chi other.nonce.deref other.commit.deref hb.chi (by rw [deref_val, deref_val]; exact hv)
    as ⟨a2, h2⟩
  refine WP.spec_mono (plus_spec _ _ h2 hm) fun t ht => ?_
  rwa [← add_assoc, ← add_assoc] at ht

theorem ior_zero (x y : I32) : (x ||| y).val = 0 ↔ x.val = 0 ∧ y.val = 0 := by
  have z (w : I32) : w.val = 0 ↔ w.bv = 0#32 := by
    show w.bv.toInt = 0 ↔ _
    exact ⟨fun h => BitVec.eq_of_toInt_eq (by simpa using h), fun h => by rw [h]; rfl⟩
  rw [z, z, z]
  show x.bv ||| y.bv = 0#32 ↔ _
  exact BitVec.or_eq_zero_iff

section Response
variable (psi : Slice U32) (held : online.Held) (other : online.Other) (P : Vec 5 Fq) (g u dA dC : Vec 5 (ZMod 8))
  (mA m mC : Vec 5 ℤ)
/-- What the loops of response keep below place k. -/
def Responded (k : ℕ) (z : Std.Array Mldsa.Poly 7#usize) (rest : I32) : Prop :=
  (∀ i : Fin (5 * 256), i.val < k → ((z.val[i.val / 256]!).val[i.val % 256]!).val =
    (zOf g P (fun i => (dA i).val + (u i).val + (dC i).val) (mA + m + mC) i).val) ∧
  (rest.val = 0 ↔ ∀ i : Fin (5 * 256), i.val < k → (8 : ℤ) ∣ (P i).val + (g i).val - ((dA i).val + (u i).val + (dC i).val))

set_option maxHeartbeats 1600000 in
theorem response_inner (hp : Below q psi.val P) (hg : Below 8 held.rounding.val g)
    (hA : Below 8 (held.dither.val[0]!).val dA) (hC : Below 8 (held.dither.val[1]!).val dC) (hu : Below 8 other.dither.val u)
    (kA : IntsAre (held.mask.val[0]!).val mA) (kC : IntsAre (held.mask.val[1]!).val mC) (km : IntsAre other.mask.val m)
    (rA : ∀ j, (mA j).natAbs ≤ 171) (rC : ∀ j, (mC j).natAbs ≤ 171) (rm : ∀ j, (m j).natAbs ≤ 171)
    (z : Std.Array Mldsa.Poly 7#usize) (rest : I32) (p : Usize) (hp5 : p.val < 5)
    (h0 : Responded P g u dA dC mA m mC (256 * p.val) z rest) :
    online.response_loop0_loop0 ⟨0#usize, 256#usize⟩ psi held other z rest p ⦃ a b z' r =>
      a = held ∧ b = other ∧ Responded P g u dA dC mA m mC (256 * (p.val + 1)) z' r ⦄ := by
  obtain ⟨l1, v1⟩ := below_at.1 hp
  obtain ⟨l2, v2⟩ := below_at.1 hg
  obtain ⟨l3, v3⟩ := below_at.1 hA
  obtain ⟨l4, v4⟩ := below_at.1 hC
  obtain ⟨l5, v5⟩ := below_at.1 hu
  obtain ⟨l6, v6⟩ := ints_eq_iff.1 kA
  obtain ⟨l7, v7⟩ := ints_eq_iff.1 kC
  obtain ⟨l8, v8⟩ := ints_eq_iff.1 km
  unfold online.response_loop0_loop0
  refine index_loop _ (fun k (x : Std.Array Mldsa.Poly 7#usize × I32) =>
    Responded P g u dA dC mA m mC (256 * p.val + k) x.1 x.2) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro j it it' ⟨y, r⟩ hj e ⟨g1, g2⟩
    have hj : j.val < 256 := hj
    dsimp only at g1 g2
    simp only [online.response_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have hn : i1.val < 5 * 256 := by omega
    have e1 := v1 ⟨_, hn⟩; have e2 := v2 ⟨_, hn⟩; have e3 := v3 ⟨_, hn⟩; have e4 := v4 ⟨_, hn⟩
    have e5 := v5 ⟨_, hn⟩; have e6 := v6 ⟨_, hn⟩; have e7 := v7 ⟨_, hn⟩; have e8 := v8 ⟨_, hn⟩
    have c1 := val_lt_q (P ⟨_, hn⟩); have c2 := ZMod.val_lt (g ⟨_, hn⟩); have c3 := ZMod.val_lt (dA ⟨_, hn⟩)
    have c4 := ZMod.val_lt (dC ⟨_, hn⟩); have c5 := ZMod.val_lt (u ⟨_, hn⟩)
    have c6 := rA ⟨_, hn⟩; have c7 := rC ⟨_, hn⟩; have c8 := rm ⟨_, hn⟩
    dsimp only at e1 e2 e3 e4 e5 e6 e7 e8
    step with at_zero as ⟨w, hw⟩
    subst hw
    step with at_vecu as ⟨i2, k2⟩
    rw [← k2] at e3
    step with UScalar.hcast_inBounds_spec as ⟨i3, k3⟩
    step with at_one as ⟨w, hw⟩
    subst hw
    step with at_vecu as ⟨i4, k4⟩
    rw [← k4] at e4
    step with UScalar.hcast_inBounds_spec as ⟨i5, k5⟩
    step as ⟨i6, k6⟩
    have k6 := iadd k6 (by omega) (by omega)
    step with at_vecu as ⟨i7, k7⟩
    rw [← k7] at e5
    step with UScalar.hcast_inBounds_spec as ⟨i8, k8⟩
    step as ⟨d, kd⟩
    have kd := iadd kd (by omega) (by omega)
    step with at_slice as ⟨i9, k9⟩
    rw [← k9] at e1
    step with UScalar.hcast_inBounds_spec as ⟨i10, k10⟩
    step with at_vecu as ⟨i11, k11⟩
    rw [← k11] at e2
    step with UScalar.hcast_inBounds_spec as ⟨i12, k12⟩
    step as ⟨i13, k13⟩
    have k13 := iadd k13 (by omega) (by omega)
    step as ⟨t, kt⟩
    have kt := isub kt (by omega) (by omega)
    step as ⟨i14, k14⟩
    step as ⟨r', kr⟩
    step with at_zero as ⟨w, hw⟩
    subst hw
    step with at_vecu as ⟨i15, k15⟩
    rw [← k15] at e6
    step with at_one as ⟨w, hw⟩
    subst hw
    step with at_vecu as ⟨i16, k16⟩
    rw [← k16] at e7
    step as ⟨i17, k17⟩
    have k17 := iadd k17 (by omega) (by omega)
    step with at_vecu as ⟨i18, k18⟩
    rw [← k18] at e8
    step as ⟨ms, kms⟩
    have kms := iadd kms (by omega) (by omega)
    step as ⟨i19, k19, _⟩
    rw [Scalar.shr_eq] at k19
    have k19 : i19.val = t.val / 8 := k19
    step with UScalar.hcast_inBounds_spec as ⟨i20, k20⟩
    · simp only [g_val]; scalar_tac
    rw [g_val] at k20
    step as ⟨i21, k21⟩
    have k21 := isub k21 (by omega) (by omega)
    step as ⟨i22, k22⟩
    have k22 := isub k22 (by omega) (by omega)
    have qv := q_num
    have : i22.val.natAbs < q := by omega
    step with Mldsa.from_signed_spec as ⟨i23, k23⟩
    step as ⟨a, back, ha, hb⟩
    step as ⟨a1, ha1⟩
    have ha : a = y.val[p.val]! := by rw [ha, getElem!_pos]
    have et : t.val = (P ⟨_, hn⟩).val + (g ⟨_, hn⟩).val -
      ((dA ⟨_, hn⟩).val + (u ⟨_, hn⟩).val + (dC ⟨_, hn⟩).val : ℤ) := by omega
    have j23 : i23.val = (zOf g P (fun i => (dA i).val + (u i).val + (dC i).val) (mA + m + mC) ⟨_, hn⟩).val := by
      refine residue_of_cast (by have := Int.emod_lt_of_pos i22.val (show (0 : ℤ) < (q : ℕ) by decide); omega) ?_
      have : ((i23.val : ℤ) : Fq) = ((i22.val : ℤ) : Fq) := by rw [k23]; exact ZMod.intCast_mod _ q
      rw [Int.cast_natCast] at this
      rw [this, k22, k21, k19, k20, kms, k17, et, e6, e7, e8]
      simp only [zOf, Pi.add_apply]
      push_cast; ring
    have j14 : i14.val = t.val % 8 := by rw [k14]; exact Scalar.i32_and_low t 7#i32 (k := 3) (by norm_num) rfl
    refine ⟨_, rfl, fun k hk => ?_, ?_⟩
    · dsimp only
      rw [hb, ha1, ha]
      by_cases e : k.val = i1.val
      · obtain rfl : k = ⟨_, hn⟩ := Fin.ext e
        have d1 : i1.val / 256 = p.val := by omega
        have d2 : i1.val % 256 = j.val := by omega
        dsimp only
        rw [d1, d2, ← j23]; simp_lists
      · rw [← g1 k (by omega)]
        by_cases e' : k.val / 256 = p.val
        · have : k.val % 256 ≠ j.val := by omega
          rw [e']; simp_lists
        · have := k.isLt
          simp_lists
    · dsimp only
      rw [kr, ior_zero, g2, j14, et]
      constructor
      · rintro ⟨h3, h4⟩ k hk
        by_cases e : k.val = i1.val
        · obtain rfl : k = ⟨_, hn⟩ := Fin.ext e
          exact Int.dvd_of_emod_eq_zero h4
        · exact h3 k (by omega)
      · exact fun h3 => ⟨fun k hk => h3 k (by omega), Int.emod_eq_zero_of_dvd (h3 ⟨_, hn⟩ (by dsimp only; omega))⟩
  · rintro it it' ⟨y, r⟩ e h
    simp only [online.response_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, rfl, rfl, h⟩
end Response

theorem maskOf_small (p : AttemptPiece) (j : Fin (5 * 256)) : (maskOf p j).natAbs ≤ 171 := by
  have := (p.1 j).isLt; unfold maskOf; omega

@[step] theorem response_spec (S : Setting) (psi : Slice U32) (held : online.Held) (other : online.Other) (P : Vec 5 Fq)
    (u : Vec 5 (ZMod 8)) (m : Vec 5 ℤ) (hp : Below q psi.val P) (hh : HoldsAttempt 0 S held)
    (hu : Below 8 other.dither.val u) (hm : IntsAre other.mask.val m) (hr : ∀ j, -171 ≤ m j ∧ m j ≤ 170) :
    online.response psi held other ⦃ r =>
      (r.isSome ↔ ∀ j, (8 : ℤ) ∣ (P j).val + (S.n.g j).val - ditherSum (update (fun K => dither (S.n.X K)) 1 u) j) ∧
      ∀ z ∈ r, IsZ z (zOf S.n.g P (ditherSum (update (fun K => dither (S.n.X K)) 1 u))
        (maskOf (S.r.P 0) + m + maskOf (S.r.P 2))) ⦄ := by
  have eU : ditherSum (update (fun K => dither (S.n.X K)) 1 u) =
      fun i => ((dither (S.n.X 0) i).val + (u i).val + (dither (S.n.X 2) i).val : ℤ) := by
    funext i; simp [ditherSum, Fin.sum_univ_three]
  rw [eU]
  unfold online.response
  step as ⟨n, hn⟩
  have hn : n.val = 5 := by rw [hn]; simp
  have loop : online.response_loop0 ⟨0#usize, n⟩ psi held other (Array.repeat 7#usize (Array.repeat 256#usize 0#u32)) 0#i32
      ⦃ z r => Responded P S.n.g u (dither (S.n.X 0)) (dither (S.n.X 2)) (maskOf (S.r.P 0)) m (maskOf (S.r.P 2)) 1280 z r ⦄ := by
    unfold online.response_loop0
    refine index_loop _ (fun k (x : online.Held × online.Other × Std.Array Mldsa.Poly 7#usize × I32) =>
      x.1 = held ∧ x.2.1 = other ∧ Responded P S.n.g u (dither (S.n.X 0)) (dither (S.n.X 2)) (maskOf (S.r.P 0)) m
        (maskOf (S.r.P 2)) (256 * k) x.2.2.1 x.2.2.2) _ _ _ _ (by simp) ⟨rfl, rfl, by simp, by simp⟩ ?_ ?_
    · rintro p it it' ⟨a, b, y, r⟩ hp' e ⟨rfl, rfl, h⟩
      simp only [online.response_loop0.body, e, bind_tc_ok]
      step with response_inner psi a b P _ u _ _ _ m _ hp hh.rounding hh.own.dither hh.common.dither hu hh.own.mask
        hh.common.mask hm (maskOf_small _) (maskOf_small _) (fun j => by have := hr j; omega) y r p (by omega) h
        as ⟨a', b', y', r', h1, h2, h3⟩
      exact ⟨_, rfl, h1, h2, h3⟩
    · rintro it it' ⟨a, b, y, r⟩ e ⟨_, _, h⟩
      simp only [online.response_loop0.body, e, bind_tc_ok]
      rw [hn] at h
      exact ⟨_, rfl, h⟩
  step with loop as ⟨z, r, h⟩
  obtain ⟨g1, g2⟩ := h
  step as ⟨b, hb⟩
  subst hb
  have g2 : r.val = 0 ↔ ∀ i, (8 : ℤ) ∣ (P i).val + (S.n.g i).val -
      ((dither (S.n.X 0) i).val + (u i).val + (dither (S.n.X 2) i).val) :=
    g2.trans ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
  split
  · rename_i c
    have : r.val ≠ 0 := by scalar_tac
    simp only [WP.spec_ok, Option.isSome_none, ← g2]
    simp [this]
  · rename_i c
    have : r.val = 0 := by simpa using c
    simp only [Std.lift, ct.open_slice, bind_tc_ok, WP.spec_ok, Option.isSome_some, ← g2, this, true_and, Option.mem_def,
      Option.some.injEq, forall_eq']
    refine ⟨⟨by simp, fun p hp j hj => ?_⟩, funext fun i => ?_⟩
    · have := g1 ⟨256 * p + j, by omega⟩ (by dsimp only; omega)
      dsimp only at this
      rw [show (256 * p + j) / 256 = p by omega, show (256 * p + j) % 256 = j by omega] at this
      rw [this]; exact ZMod.val_lt _
    · have := g1 i i.isLt
      simp only [Fips204.toVec, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
      rw [this]; simp

end Refine.Nunatak
