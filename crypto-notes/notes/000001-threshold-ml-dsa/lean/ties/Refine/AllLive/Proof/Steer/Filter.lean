import Refine.AllLive.Proof.Pack
import Refine.AllLive.Proof.Steer.Base
import Common.Regularity.Proof.CellsBall
/-! # steer.rs: a candidate's hash and challenge, and the filter -/
namespace AllLive.Tie.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust all_live AllLive.Tie.SteerModel
open Rime (Phase phase turn co phases cells nearest times conj least shiftOf)
open AllLive (Row Filter)
open Refine.Mldsa (Poly SignedPoly Red rq ri si centre1 norm1 intProduct AllUnder AllRed vq vi IsMatrix)

/-- The words c hold the signs f, with q - 1 for -1. -/
def Signs (c : Poly) (f : ℕ → ℤ) : Prop :=
  ∀ n < 256, ((c.val[n]!).val = 0 ∧ f n = 0) ∨ ((c.val[n]!).val = 1 ∧ f n = 1) ∨ ((c.val[n]!).val = 8380416 ∧ f n = -1)
theorem ball_signs (x : Array U8 256#usize) : all_live.steer.ball x ⦃ c => Signs c (Regularity.ball (Rust.fixed 256 x.val)).1 ⦄ := by
  have hx : x.val.length = 256 := x.property
  rw [Regularity.ball, ofFn_fixed _ _ hx]
  set o := Rust.fixed 256 x.val with ho
  let st (n : ℕ) := ((((bytes x.val).drop 8).take (n - 8)).foldl (Regularity.ballStep o) (fun _ => 0, 207))
  have hT : (IScalar.hcast .Usize params.TAU).val = 49 := by
    have e : params.TAU.val = 49 := by unfold params.TAU; rfl
    have := (spec_ok _).1 (IScalar.hcast_inBounds_spec .Usize params.TAU (by scalar_tac))
    omega
  unfold all_live.steer.ball all_live.steer.ball_loop
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i0, hi0⟩
  refine span_loop stepsSize _ (fun n (s : Poly × Usize) => Signs s.1 (st n).1 ∧ s.2.val = (st n).2 ∧
    207 ≤ s.2.val ∧ s.2.val ≤ 256) _ _ _ _ ⟨fun n hn => .inl ⟨by rw [repeat_get _ _ hn]; rfl, rfl⟩, show i0.val = 207 by omega,
    show 207 ≤ i0.val by omega, show i0.val ≤ 256 by omega⟩ ?_ ?_
  · rintro a it it' ⟨c, i⟩ h8 ha e ⟨h1, h2, h3, h4⟩
    have h8' : 8 ≤ a.val := h8
    have ha' : a.val < 256 := ha
    dsimp only at h1 h2 h3 h4
    have hst : st (a.val + 1) = Regularity.ballStep o ((st a.val).1, (st a.val).2) (byte (x.val[a.val]'(by omega))) := by
      simp only [st]
      rw [show a.val + 1 - 8 = a.val - 8 + 1 by omega, List.take_add_one, List.getElem?_drop,
        show 8 + (a.val - 8) = a.val by omega, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
        List.foldl_append]
      simp [bytes]
    unfold all_live.steer.ball_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨j, hj⟩
    have hj' : j.val = (byte (x.val[a.val]'(by omega))).val := by rw [byte_val, ← hb]; scalar_tac
    have hjl : j.val < 256 := hj' ▸ (byte _).isLt
    rw [hst, Regularity.ballStep, ← h2, ← hj']
    by_cases c0 : i.val < 256 ∧ j.val ≤ i.val
    · obtain ⟨c1, c2⟩ := c0
      rw [if_pos (by scalar_tac), if_pos (by scalar_tac), if_pos ⟨c1, c2⟩]
      simp only [Std.lift, bind_tc_ok]
      step as ⟨n0, hn0⟩
      step as ⟨n, hn'⟩
      have hn : n.val = i.val - 207 := by omega
      refine spec_bind (array_index c j hjl) fun v hv => ?_
      step as ⟨d, hd⟩
      step as ⟨n3, hn3⟩
      refine spec_bind (array_index x n3 (by show _ < 256; omega)) fun y hy => ?_
      step as ⟨n5, hn5⟩
      step as ⟨y6, hy6⟩
      step as ⟨y7, hy7⟩
      have hl : n3.val < 256 := by omega
      have hbit : (o (Fin.ofNat 256 ((i.val - 207) / 8))).val.testBit ((i.val - 207) % 8) = decide (y7.val = 1) := by
        have : (o (Fin.ofNat 256 ((i.val - 207) / 8))).val = y.val := by
          rw [ho, Rust.fixed, fix, Fin.val_ofNat, ← hn, ← hn3, Nat.mod_eq_of_lt hl, AllLive.Tie.bytes_getD, hy, byte_val]
        rw [this, Nat.testBit_eq_decide_div_mod_eq, hy7, hy6, Nat.shiftRight_eq_div_pow, hn5, hn]
      have hQ : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
      have put (z : U32) (s : ℤ) (hz : (z.val = 1 ∧ s = 1) ∨ (z.val = 8380416 ∧ s = -1)) :
          Signs (d.set j z) (Function.update (Function.update (st a.val).1 i.val ((st a.val).1 j.val)) j.val s) := by
        intro m hm
        rw [array_set _ _ hjl, hd, array_set _ _ c1, Function.update_apply, Function.update_apply]
        split_ifs with e1 e2
        · exact .inr hz
        · rw [hv]; exact h1 _ hjl
        · exact h1 _ hm
      rw [hbit]
      by_cases c7 : y7 = 1#u8
      · rw [if_pos c7, if_pos (by rw [c7]; rfl)]
        step as ⟨z, hz⟩
        step as ⟨g, hg⟩
        step as ⟨i9, hi9⟩
        exact .inl ⟨_, rfl, hg ▸ put z _ (.inr ⟨by omega, rfl⟩), hi9, by dsimp only; omega, by dsimp only; omega⟩
      · rw [if_neg c7, if_neg (by simp only [decide_eq_true_eq]; scalar_tac)]
        simp only [bind_tc_ok]
        step as ⟨g, hg⟩
        step as ⟨i9, hi9⟩
        exact .inl ⟨_, rfl, hg ▸ put _ _ (.inl ⟨rfl, rfl⟩), hi9, by dsimp only; omega, by dsimp only; omega⟩
    · rw [if_neg c0]
      split_ifs with c1 c2
      · exact absurd ⟨by scalar_tac, by scalar_tac⟩ c0
      all_goals exact (spec_ok _).2 (.inl ⟨_, rfl, h1, rfl, h3, h4⟩)
  · rintro it it' ⟨c, i⟩ e ⟨h1, -⟩
    unfold all_live.steer.ball_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [st] at h1
    rwa [List.take_of_length_le (by simp [hx])] at h1
theorem ball_spec (x : Array U8 256#usize) :
    all_live.steer.ball x ⦃ c => Red c ∧ chal c = sampleInBall (Rust.fixed 256 x.val) ⦄ := by
  refine spec_mono (ball_signs x) fun c h => ⟨fun k hk => ?_, funext fun k => ?_⟩
  · have := h k hk
    simp only [q]; omega
  · rw [Regularity.sampleInBall_eq, chal]
    rcases h k k.isLt with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> rfl
theorem Holds.under {m n : ℕ} [NeZero m] {v : List Poly} {x : Vec n (ZMod m)} (h : Holds n v x) : AllUnder m v n :=
  ⟨h.1.ge, fun l hl k hk => by
    have := h.2 ⟨l * 256 + k, by omega⟩
    rw [show (Fin.divNat (⟨l * 256 + k, by omega⟩ : Fin (n * 256))).val = l by simp only [Fin.divNat]; omega,
      show (Fin.modNat (⟨l * 256 + k, by omega⟩ : Fin (n * 256))).val = k by simp only [Fin.modNat]; omega] at this
    exact (show _ = _ from this) ▸ ZMod.val_lt _⟩
theorem Holds.vi {m : ℕ} {v : List Poly} {x : Vec 6 (ZMod m)} (h : Holds 6 v x) : vi v 6 = polys fun i => ((x i).val : ℤ) := by
  refine Vector.ext fun l hl => Vector.ext fun k hk => ?_
  have := h.2 (finProdFinEquiv (⟨l, hl⟩, ⟨k, hk⟩))
  rw [(pair_div _ _).1, (pair_div _ _).2] at this
  simp only [Refine.Mldsa.vi, ri, polys, Vector.getElem_ofFn]
  exact congrArg _ this
theorem candidate_spec [all_live.Ext] {φ : Fns} {O : Oracles} (hX : Computes φ O) (mu : Array U8 64#usize) (offset : U32)
    (w1 : alloc.vec.Vec Poly) {x : Vec 6 (ZMod 16)} (hw : Holds 6 w1.val x) :
    all_live.steer.candidate mu offset w1 ⦃ p => p.offset = offset ∧ p.w1 = w1 ∧
      bytes p.hash.val = take 48 (O.fips (bytes mu.val ++ w1Encode x)) ∧ Red p.c ∧
      chal p.c = sampleInBall (O.fips (take 48 (O.fips (bytes mu.val ++ w1Encode x)))) ⦄ := by
  have eH : params.HASH.val = 48 := by unfold params.HASH; rfl
  have lw : w1.deref.val.length = 6 := by rw [deref_val, hw.1]
  have ep : packed 4 6 (word w1.val) = w1Encode x := (congrArg (bitPack 4) (funext hw.2)).trans (w1Encode_form x).symm
  unfold all_live.steer.candidate
  rw [K_val]
  step as ⟨n, en⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  replace lz : z.val.length = 768 := by have : z.val.length = n.val := lz; omega
  simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  refine spec_bind (put_spec _ 4#u32 _ 0#usize (by decide) (by decide) (by rw [lw, deref_val]; exact hw.under)
    (by rw [lw]; exact lz.ge)) fun b hb => ?_
  have eb : bytes b.val = w1Encode x := by
    have := hb.1
    rw [lw, deref_val, show (4#u32).val = 4 from rfl, show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append,
      List.drop_of_length_le (by rw [packed_length, bytes_length]; exact lz.le), List.append_nil, ep] at this
    exact this
  simp only [Array.to_slice_mut]
  refine spec_bind (hX.h _ _) fun a ha => ?_
  rw [Array.val_to_slice, deref_val, show bytes (⟨b⟩ : alloc.vec.Vec U8).val = w1Encode x from eb] at ha
  step as ⟨u, u1, u2⟩
  step as ⟨v, ev⟩
  obtain ⟨h, eh, hh⟩ : ∃ h : Array U8 48#usize, h = (Array.repeat 48#usize 0#u8).from_slice v ∧ h.val = u.val :=
    ⟨_, rfl, by rw [ev]; exact Array.from_slice_val _ _ (by simpa [eH] using u2)⟩
  rw [← eh]
  have e1 : bytes h.val = take 48 (O.fips (bytes mu.val ++ w1Encode x)) := by
    rw [hh, u1, take, ← ha, ofFn_fixed 256 _ a.property, eH, ← bytes_take, Array.val_to_slice]; rfl
  refine spec_bind (hX.h _ _) fun a' ha' => spec_bind (ball_spec a') fun c ⟨c1, c2⟩ => (spec_ok _).2 ⟨rfl, rfl, e1, c1, ?_⟩
  rw [c2, ha', Array.val_to_slice, e1]
  exact congrArg (fun y => sampleInBall (O.fips y)) (List.append_nil _)
theorem sum_flat (f : Fin 256 → ℤ) (hf : ∀ k, |f k| ≤ 1) (g : Fin 256 → ℤ) (hg : ∀ k, |g k| ≤ 1) (k : Fin 256) : |times f g k| ≤ 256 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun e _ => ?_).trans (by simp))
  rw [abs_mul]
  refine mul_le_one₀ ?_ (abs_nonneg _) (hg e)
  split_ifs
  · exact hf _
  · rw [abs_neg]; exact hf _
theorem centred_chal (c : Poly) (hc : Red c) : mldsa.ring.centred c ⦃ a => ∀ k : Fin 256, (a.val[k.val]!).val = chal c k ⦄ :=
  spec_mono (Refine.Mldsa.centred_spec c hc) fun a ha k => by
    rw [← Refine.Mldsa.si_getElem a k k.isLt, ha, Refine.Mldsa.centre1_get c hc k k.isLt]; rfl
theorem admissible_spec (c : Poly) (hc : Red c) (one : ∀ k, |chal c k| ≤ 1) :
    all_live.steer.admissible c ⦃ b => b = true ↔ Filter (chal c) ⦄ := by
  have one' (k : Fin 256) : |conj (chal c) k| ≤ 1 := by
    unfold conj; split_ifs
    · exact one _
    · rw [abs_neg]; exact one _
  have get (k : Fin 256) : (centre1 (rq c))[k] = chal c k := Refine.Mldsa.centre1_get c hc k k.isLt
  have n2 (j : Fin 256) : (centre1 (rq c))[j].natAbs ≤ 1 := by have := abs_le.1 (one j); rw [get]; omega
  have n3 : ∑ j : Fin 256, (centre1 (rq c))[j].natAbs ≤ 256 :=
    (sum_le_card_nsmul _ _ 1 fun j _ => n2 j).trans (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
  unfold all_live.steer.admissible all_live.steer.admissible_loop0
  refine spec_bind (centred_chal c hc) fun u hu => ?_
  refine spec_bind (fill_loop _ (fun i (x : I32) => x.val = -(u.val[256 - i]!).val) _ _ _ (by simp) (by simp) ?_ ?_) fun p ⟨p1, p2⟩ => ?_
  · intro i it it' o h1 hi e _ _
    have h1' : 1 ≤ i.val := h1
    have hi' : i.val < 256 := hi
    unfold all_live.steer.admissible_loop0.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (Usize.sub_spec (by clear * - hi'; scalar_tac)) fun j ⟨hj, _⟩ => ?_
    replace hj : j.val = 256 - i.val := hj
    refine spec_bind (array_index u j (by show _ < 256; omega)) fun x hx => ?_
    have b := abs_le.1 (one ⟨j.val, by omega⟩)
    rw [← hu, ← hx] at b
    refine spec_bind (HNeg.hNeg.step x fun e => by clear * - b e; scalar_tac) fun z hz => ?_
    exact spec_bind (Array.update_spec o i z (by simpa using hi)) fun o' ho => (spec_ok _).2 ⟨z, by rw [hz, hx, hj], by rw [ho]⟩
  · intro it it' o e
    unfold all_live.steer.admissible_loop0.body; unfold nextOf at e
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 rfl
  have hp (k : Fin 256) : (si p)[k]'k.isLt = conj (chal c) k := by
    rw [Fin.getElem_fin, Refine.Mldsa.si_getElem p k k.isLt, conj]
    split_ifs with z
    · rw [p2 _ (.inl (by rw [z]; decide)), hu, z]
    · have z' : k.val ≠ 0 := fun e => z (Fin.ext e)
      have : (-k).val = 256 - k.val := by rw [Fin.val_neg, if_neg z]
      rw [p1 _ (by show 1 ≤ _; omega) k.isLt, ← this, hu]
  have n1 : norm1 (si p) ≤ 1 := (Refine.Mldsa.norm1_le _ _).2 fun j => by have := abs_le.1 (one' j); rw [hp]; omega
  refine spec_bind (Refine.Mldsa.challenge_times_spec c p hc ((Refine.Mldsa.norm1_le _ _).2 n2) ?_) fun a ha => ?_
  · exact (Nat.mul_le_mul n3 n1).trans_lt (by norm_num)
  have ea (k : Fin 256) : (a.val[k.val]!).val = times (chal c) (conj (chal c)) k := by
    rw [← Refine.Mldsa.si_getElem a k k.isLt, ha, intProduct, Vector.getElem_ofFn]
    exact sum_congr rfl fun e _ => by rw [get, hp]
  have hs (k) : |times (chal c) (conj (chal c)) k| ≤ 256 := sum_flat _ one _ one' k
  unfold AllLive.Filter
  generalize times (chal c) (conj (chal c)) = f at ea hs
  clear * - ea hs
  have : all_live.steer.admissible_loop1 { start := 1#usize, «end» := 128#usize } a 0#i64 ⦃ s =>
      s.val = ∑ m : Fin 256 with 1 ≤ m.val ∧ m.val ≤ 127, f m ^ 2 ⦄ := by
    unfold all_live.steer.admissible_loop1
    refine range_loop _ 128 (fun i (x : I64) => 1 ≤ i ∧ x.val = ∑ k : Fin 256 with k.val < i, (if 1 ≤ k.val then f k ^ 2 else 0) ∧
      x.val.natAbs ≤ i * 65536) _ _ _ rfl (by decide) ⟨le_rfl, ?z, Nat.zero_le _⟩ ?_ ?_
    case z => exact (sum_eq_zero fun k hk => if_neg (by have : k.val < 1 := (mem_filter.1 hk).2; omega)).symm
    · rintro i it it' s hi e ⟨h2, h3, h4⟩
      have hi' : i.val < 256 := by omega
      unfold all_live.steer.admissible_loop1.body
      dsimp only; rw [e]; simp only [bind_tc_ok, Std.lift]
      refine spec_bind (array_index a i hi') fun x hx => spec_bind (array_index a i hi') fun y hy => ?_
      have ex : x.val = f ⟨_, hi'⟩ := hx ▸ ea ⟨_, hi'⟩
      have ey : y.val = f ⟨_, hi'⟩ := hy ▸ ea ⟨_, hi'⟩
      have h49 := abs_le.1 (hs ⟨_, hi'⟩)
      have hm : 0 ≤ x.val * y.val ∧ x.val * y.val ≤ 65536 := by
        rw [ex, ey]; exact ⟨mul_self_nonneg _, by nlinarith [h49.1, h49.2]⟩
      have cx : (IScalar.cast .I64 x).val = x.val := by simp
      have cy : (IScalar.cast .I64 y).val = y.val := by simp
      refine spec_bind (times64 _ _ (by rw [cx, cy]; omega)) fun v hv => ?_
      rw [cx, cy] at hv
      refine spec_bind (add64 _ _ (by omega)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, by omega, ?_, by omega⟩
      rw [sum_below_succ _ _ hi', ← h3, if_pos h2, hs', hv, ex, ey, sq]
    · rintro it s e ⟨_, h3, _⟩
      unfold all_live.steer.admissible_loop1.body
      dsimp only; rw [e]; simp only [bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h3, ← sum_filter, filter_filter]
      exact sum_congr (filter_congr fun k _ => by omega) fun _ _ => rfl
  refine spec_bind this fun s hs' => (spec_ok _).2 ?_
  rw [← hs', decide_eq_true_iff]
  unfold params.FILTER
  exact Iff.rfl
end AllLive.Tie.Steer
