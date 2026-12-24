import Refine.RimeWider.Proof.Rows
import Refine.AllLive.Proof.Piece
/-! # The product with a challenge mod q, and powers -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (get_set slice_index vec_index fill_list fill_held replicate_get word_at copies_spec fqs_apply toVec_vq)
open Refine.Mldsa (read_spec set_get slice_set_get repeat_get rq vq q_val Q_val size32)

namespace Piece
theorem add_eq (a b : U32) : piece.add a b = mldsa.ring.add a b := by
  simp [piece.add, mldsa.ring.add, mldsa.ring.reduce_once, mldsa.ring.sign_mask, core.hint.black_box, lift, bind_assoc]
theorem negate_eq (v : U32) : piece.negate v = mldsa.ring.sub 0#u32 v := by
  simp [piece.negate, mldsa.ring.sub, mldsa.ring.sign_mask, core.hint.black_box, lift, bind_assoc]
/-- Coefficient t of X^e x. -/
def turned (x : Poly) (e t : ℕ) : Fq := if e ≤ t then ((x.val[t - e]!).val : Fq) else -((x.val[t + 256 - e]!).val : Fq)

theorem add_turned_spec (out x : Poly) (e : Usize) (up : Bool) (he : e.val < 256) (ho : Red out) (hx : Red x) :
    piece.add_turned out x e up ⦃ y => Red y ∧
      ∀ t < 256, ((y.val[t]!).val : Fq) = (out.val[t]!).val + (if up then 1 else -1) * turned x e.val t ⦄ := by
  unfold piece.add_turned piece.add_turned_loop
  refine index_loop _ (fun k (y : Poly) => Red y ∧ ∀ t < 256, ((y.val[t]!).val : Fq) = (out.val[t]!).val +
    if (t + 256 - e.val) % 256 < k then (if up then 1 else -1) * turned x e.val t else 0) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro j it it' y hj e' ⟨hr, hy⟩
    have hj' : j.val < 256 := by simpa using hj
    unfold piece.add_turned_loop.body
    simp only [e', bind_tc_ok]
    step as ⟨i, hi⟩
    have term : (if (i >= 256#usize) = up then do
          let i1 ← Array.index_usize x j
          piece.negate i1
        else Array.index_usize x j) ⦃ u => u.val < q ∧ (u.val : Fq) = (if up then 1 else -1) * turned x e.val ((j.val + e.val) % 256) ⦄ := by
      have c : (i >= 256#usize) ↔ 256 ≤ j.val + e.val := by rw [← hi]; rfl
      have tv : turned x e.val ((j.val + e.val) % 256) =
          if 256 ≤ j.val + e.val then -((x.val[j.val]!).val : Fq) else (x.val[j.val]!).val := by
        unfold turned
        split_ifs with a b b <;> first | omega | (congr 4; omega)
      split
      · rename_i d
        refine spec_bind (read_spec x j (by simpa using hj')) fun a ha => ?_
        rw [negate_eq]
        refine spec_mono (Refine.Mldsa.sub_spec _ a (by decide) (ha ▸ hx _ hj')) fun u ⟨u1, u2⟩ => ⟨u1, ?_⟩
        rw [u2, tv, ha]
        cases up <;> simp only [c, eq_iff_iff, Bool.false_eq_true, iff_false, iff_true] at d <;> simp [d]
      · rename_i d
        refine spec_mono (read_spec x j (by simpa using hj')) fun u hu => ⟨hu ▸ hx _ hj', ?_⟩
        rw [tv, hu]
        cases up <;> simp only [c, eq_iff_iff, Bool.false_eq_true, iff_false, iff_true, not_not] at d <;> simp [d]
    refine spec_bind term fun u ⟨u1, u2⟩ => ?_
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have l2 : i2.val < 256 := by omega
    refine spec_bind (read_spec y i2 (by simpa using l2)) fun a ha => ?_
    rw [add_eq]
    refine spec_bind (Refine.Mldsa.add_spec a u (ha ▸ hr _ l2) u1) fun w ⟨w1, w2⟩ => ?_
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have e6 : i6.val = (j.val + e.val) % 256 := by omega
    have e2 : i2.val = (j.val + e.val) % 256 := by omega
    step as ⟨z, hz⟩
    refine ⟨_, rfl, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hz, set_get _ _ _ _ (by simp; omega)]
      split_ifs
      exacts [w1, hr t ht]
    · rw [hz, set_get _ _ _ _ (by simp; omega)]
      by_cases c : t = i6.val
      · rw [if_pos c, w2, u2, ha, e2, ← e6, ← c, hy t ht, if_neg (show ¬ (t + 256 - e.val) % 256 < j.val by omega),
          if_pos (show (t + 256 - e.val) % 256 < j.val + 1 by omega), add_zero]
      · rw [if_neg c, hy t ht]
        congr 1
        exact if_congr (by omega) rfl rfl
  · rintro it it' y e' ⟨hr, hy⟩
    simp only [piece.add_turned_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr, fun t ht => by rw [hy t ht, if_pos (by simp; omega)]⟩

/-- The words of a challenge with coefficients of size at most 1. -/
theorem chal_cases {c : Poly} (hc : Red c) (h1 : ∀ k, |chal c k| ≤ 1) (e : Fin 256) :
    (chal c e : Fq) = if (c.val[e.val]!).val = 0 then 0 else if (c.val[e.val]!).val = 1 then 1 else -1 := by
  have a := hc e.val e.isLt
  have b := h1 e
  unfold chal at b ⊢
  generalize (c.val[e.val]!).val = w at *
  have : modpm w q = if w = 0 then 0 else if w = 1 then 1 else -1 := by
    rw [abs_le] at b
    simp only [modpm, Common.q] at a b ⊢
    split_ifs at b ⊢ <;> omega
  rw [this]; split_ifs <;> simp
theorem scale_turned {n : ℕ} (c : Rime.Challenge) (v : List Poly) (p : Fin (n * 256)) :
    scale c (fqs n v) p = ∑ e : Fin 256, (c e : Fq) * turned v[p.val / 256]! e.val (p.val % 256) := by
  unfold scale ringMul
  rw [← (Equiv.subLeft p.modNat).sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he := e.isLt
  have hk : p.modNat.val = p.val % 256 := rfl
  have hk' : p.val % 256 < 256 := by omega
  have hd : (p.modNat - e).val = (256 - e.val + p.val % 256) % 256 := by rw [Fin.sub_def, hk]
  have w : fqs n v (finProdFinEquiv (p.divNat, p.modNat - e)) =
      (((v[p.val / 256]!).val[(256 - e.val + p.val % 256) % 256]!).val : Fq) := by
    rw [fqs, show (finProdFinEquiv (p.divNat, p.modNat - e)).val = 256 * (p.val / 256) + (p.modNat - e).val by
      simp [finProdFinEquiv, add_comm], word_at _ _ _ (p.modNat - e).isLt, hd]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, w, turned, Fin.le_def, hd, hk]
  split_ifs with a b b
  · rw [show (256 - e.val + p.val % 256) % 256 = p.val % 256 - e.val by omega]
  · omega
  · omega
  · rw [show (256 - e.val + p.val % 256) % 256 = p.val % 256 + 256 - e.val by omega]; ring

end Piece
open Piece

/-- Polynomial l of c times a vector. -/
theorem times_challenge_spec (c x : Poly) (hc : Red c) (h1 : ∀ k, |chal c k| ≤ 1) (hx : Red x) : piece.times_challenge c x ⦃ y =>
    Red y ∧ ∀ {n : ℕ} (v : List Poly) (p : Fin (n * 256)), x = v[p.val / 256]! →
      ((y.val[p.val % 256]!).val : Fq) = scale (chal c) (fqs n v) p ⦄ := by
  unfold piece.times_challenge piece.times_challenge_loop
  refine index_loop _ (fun k (y : Poly) => Red y ∧ ∀ t < 256, ((y.val[t]!).val : Fq) =
    ∑ e ∈ Finset.range k, (chal c (.ofNat _ e) : Fq) * turned x e t) _ _ _ _ (by simp) ⟨fun t ht => ?_, fun t ht => ?_⟩ ?_ ?_
  · rw [repeat_get _ _ _ (by simpa using ht)]; decide
  · rw [repeat_get _ _ _ (by simpa using ht)]; simp
  · rintro e it it' y he e' ⟨hr, hy⟩
    have he' : e.val < 256 := by simpa using he
    have k := chal_cases hc h1 ⟨e.val, he'⟩
    rw [show (⟨e.val, he'⟩ : Fin 256) = .ofNat _ e.val from Fin.ext (Nat.mod_eq_of_lt he').symm] at k
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt he'] at k
    unfold piece.times_challenge_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (read_spec c e (by simpa using he')) fun a ha => ?_
    rw [← ha] at k
    split
    · rename_i d
      have d' : a.val ≠ 0 := by scalar_tac
      refine spec_bind (read_spec c e (by simpa using he')) fun a' ha' => ?_
      refine spec_bind (add_turned_spec y x e _ he' hr hx) fun z ⟨z1, z2⟩ => (spec_ok _).2 ⟨_, rfl, z1, fun t ht => ?_⟩
      rw [z2 t ht, Finset.sum_range_succ, hy t ht, k, if_neg d', ha', ← ha]
      simp only [decide_eq_true_eq, UScalar.eq_equiv]
      rfl
    · rename_i d
      have d' : a.val = 0 := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, hr, fun t ht => by rw [Finset.sum_range_succ, hy t ht, k, if_pos d', zero_mul, add_zero]⟩
  · rintro it it' y e' ⟨hr, hy⟩
    simp only [piece.times_challenge_loop.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hr, fun v p hv => ?_⟩
    rw [hy _ (by omega), scale_turned, ← hv, show (256#usize).val = 256 from rfl, Finset.sum_range]
    exact Finset.sum_congr rfl fun e _ => by rw [Fin.ofNat_val_eq_self]

theorem Piece.next_i32 (it : core.ops.range.Range I32) : core.iter.range.IteratorRange.next core.iter.range.StepI32 it ⦃ o it' =>
    if it.start.val < it.end.val then o = some it.start ∧ it'.start.val = it.start.val + 1 ∧ it'.end = it.end else o = none ⦄ := by
  have e1 : core.iter.range.StepI32.partialOrdInst.lt it.start it.end = ok (decide (it.start.val < it.end.val)) := rfl
  have e2 : core.iter.range.StepI32.cloneInst.clone it.start = ok it.start := rfl
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  by_cases h : it.start.val < it.end.val
  · have h1 : it.start.val + 1 ≤ IScalar.max .I32 := by scalar_tac
    simp only [h, decide_true, if_true, bind_tc_ok]
    have key : core.iter.range.IScalarStep.forward_checked it.start 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = it.start.val + 1 ⦄ := by
      unfold core.iter.range.IScalarStep.forward_checked
      rw [dif_pos (by simpa using h1)]
      exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind key ?_
    rintro _ ⟨n, rfl, hn⟩
    simp [hn]
  · simp [h]
theorem power_spec (x e : U32) (h : x.val < q) : group.power x e ⦃ y => y.val < q ∧ (y.val : Fq) = (x.val : Fq) ^ e.val ⦄ := by
  unfold group.power group.power_loop
  refine loop.spec_decr_nat (fun s : core.ops.range.Range I32 × U32 => (32 - s.1.start.val).toNat)
    (fun s => s.1.end = 32#i32 ∧ ∃ k : ℕ, s.1.start.val = (k : ℤ) ∧ k ≤ 32 ∧
    s.2.val < q ∧ (s.2.val : Fq) = (x.val : Fq) ^ (e.val / 2 ^ (32 - k))) _ _ _ ?_
    ⟨rfl, 0, rfl, by omega, by decide, by rw [Nat.div_eq_of_lt (by scalar_tac)]; simp⟩
  rintro ⟨it, out⟩ ⟨h1, k, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h4 h5
  unfold group.power_loop.body
  refine spec_bind (next_i32 it) ?_
  rintro ⟨o, it'⟩ ho
  simp only [h1, h2] at ho
  split_ifs at ho with c
  · obtain ⟨rfl, s1, s2⟩ := ho
    have c' : k < 32 := by simpa using c
    simp only [uncurry_apply_pair]
    refine spec_bind (Refine.Mldsa.mul_spec out out h4 h4) fun a ⟨a1, a2⟩ => ?_
    step as ⟨i, hi⟩
    step as ⟨i1, hi1, _⟩
    simp only [lift, bind_tc_ok]
    have ei : i.val.toNat = 31 - k := by omega
    have bit : (i1 &&& 1#u32).val = e.val / 2 ^ (31 - k) % 2 := by
      rw [UScalar.val_and, hi1, Nat.shiftRight_eq_div_pow]
      exact (congrArg (fun t => e.val / 2 ^ t &&& 1) ei).trans (Nat.and_one_is_mod _)
    have half : e.val / 2 ^ (32 - k) = e.val / 2 ^ (31 - k) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, show 31 - k + 1 = 32 - k by omega]
    have next : 32 - (k + 1) = 31 - k := by omega
    split
    · rename_i d
      have d' : e.val / 2 ^ (31 - k) % 2 = 1 := by rw [← bit, d]; rfl
      refine spec_bind (Refine.Mldsa.mul_spec a x a1 h) fun b ⟨b1, b2⟩ => (spec_ok _).2 ⟨s2, ⟨k + 1, s1, by omega, b1, ?_⟩, ?_⟩
      · dsimp only
        rw [b2, a2, h5, next, ← pow_add, ← pow_succ]; congr 1; omega
      · dsimp only; omega
    · rename_i d
      have d' : e.val / 2 ^ (31 - k) % 2 ≠ 1 := fun z => d (UScalar.eq_of_val_eq (bit.trans z))
      refine (spec_ok _).2 ⟨s2, ⟨k + 1, s1, by omega, a1, ?_⟩, ?_⟩
      · dsimp only
        rw [a2, h5, next, ← pow_add]; congr 1; omega
      · dsimp only; omega
  · subst ho
    have : k = 32 := by have : ¬ (k : ℤ) < 32 := by simpa using c
                        omega
    subst this
    exact (spec_ok _).2 ⟨h4, by simpa using h5⟩
theorem pow_inv (a : Fq) : a ^ (q - 2) = a⁻¹ := by
  have : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  by_cases h : a = 0
  · rw [h, zero_pow (by decide)]; exact (ZMod.inv_zero q).symm
  · have k : a * a ^ (q - 2) = 1 := by
      rw [← pow_succ', show q - 2 + 1 = q - 1 from rfl]; exact ZMod.pow_card_sub_one_eq_one h
    exact (ZMod.inv_eq_of_mul_eq_one q a _ k).symm
end Refine.RimeWider
