import Refine.MoulinMajority.Proof.Decode.DecodeMath
import Refine.MoulinMajority.Proof.Decode.SolveBase
open MoulinMajority
/-! # Rows, division and evaluation -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Polynomial
variable {F K : Type} {I : field.Scalar F} [_root_.Field K] {A : Arith I K}

theorem divide_spec (a m : Slice F) {n d : ℕ} {g p : ℕ → K} (ha : A.Has a.val n g) (hm : A.Has m.val (d + 1) p) (hp : p d = 1)
    (hd : d < n) : decode.divide I a m ⦃ r => match r with
      | some c => ∃ z, A.Has c.val (n - d) z ∧ pol n g = pol (n - d) z * pol (d + 1) p
      | none => ¬ pol (d + 1) p ∣ pol n g ⦄ := by
  unfold decode.divide
  have h1 := ha.2.1
  have h2 := hm.2.1
  step as ⟨d', hd'⟩
  have hd'' : d'.val = d := by scalar_tac
  rw [if_neg (by scalar_tac)]
  step with alloc.slice.Slice.to_vec_spec _ a (fun x _ => A.clone x) as ⟨rest, hr⟩
  step as ⟨l, hl⟩
  have hl' : l.val = n - d := by scalar_tac
  step with Arith.zero A as ⟨z, hz, hz'⟩
  step with alloc.vec.from_elem_spec _ z l (A.clone z) as ⟨q, hq, hq'⟩
  have hq0 : A.Has q.val (n - d) fun _ => 0 := by rw [hq, ← hz', hl']; exact Arith.has_replicate _ hz
  have key : decode.divide_loop I m d' rest q (alloc.vec.Vec.len q) ⦃ rest' q' => ∃ r c, A.Has rest'.val n r ∧ A.Has q'.val (n - d) c ∧
      (∀ k, d ≤ k → k < n → r k = 0) ∧ pol n g = pol (n - d) c * pol (d + 1) p + pol n r ⦄ := by
    unfold decode.divide_loop
    refine loop.spec_decr_nat (fun s => s.2.2.val) (fun s => s.2.2.val ≤ n - d ∧ ∃ r c, A.Has s.1.val n r ∧ A.Has s.2.1.val (n - d) c ∧
      (∀ k < s.2.2.val, c k = 0) ∧ (∀ k, s.2.2.val + d ≤ k → k < n → r k = 0) ∧ pol n g = pol (n - d) c * pol (d + 1) p + pol n r)
      _ _ _ ?_ ⟨by scalar_tac, g, _, by rw [hr] at ha; exact ha, hq0, fun _ _ => rfl, fun k h1 h2 => by scalar_tac,
        by rw [pol_eq_zero (n := n - d) fun _ _ => rfl]; simp⟩
    rintro ⟨rs, qs, i⟩ ⟨hi, r, c, h3, h4, h5, h6, h7⟩
    dsimp only at hi h3 h4 h5 h6
    simp only [decode.divide_loop.body]
    have := h3.2.1
    have := h4.2.1
    have := rs.property
    split_ifs with c0
    · have c1 : 0 < i.val := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨k, hk⟩
      have hk' : k.val < rs.val.length := by omega
      step as ⟨w, hw⟩
      have hw' := h3.at hk'
      rw [← hw] at hw'
      step as ⟨u, back, _, hb⟩
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry]
      step with take_spec rs.slice m j w h3 hm hw'.1 (by omega) as ⟨s, hs⟩
      rw [hb]
      refine ⟨by omega, ⟨_, _, hs, by simpa using h4.set j.val hw'.1, fun x hx => ?_, fun x hx hx' => ?_, ?_⟩, by omega⟩
      · rw [if_neg (by omega), h5 x (by omega)]
      · by_cases e : x = k.val
        · rw [if_pos (by omega), hw'.2, e, show k.val - j.val = d by omega, hp]; simp
        · rw [if_neg (by omega), h6 x (by omega) hx']
      · rw [divide_step (by omega) (by omega) (h5 _ (by omega)), h7]
    · have c1 : i.val = 0 := by scalar_tac
      exact (spec_ok _).2 ⟨r, c, h3, h4, fun k a b => h6 k (by omega) b, h7⟩
  step with key as ⟨rs, qs, r, c, h3, h4, h5, h6⟩
  have := h3.2.1
  step as ⟨s, hs, _⟩
  have hs' : A.Has s.val d r := by rw [hs, hd'']; simpa [List.slice] using h3.take hd.le
  step with zero_spec s hs' as ⟨b, hb⟩
  split_ifs with c0
  · refine (spec_ok _).2 ⟨c, h4, ?_⟩
    rw [h6, pol_eq_zero (r := r) fun k hk => (lt_or_ge k d).elim (hb.1 c0 k) (h5 k · hk), add_zero]
  · refine (spec_ok _).2 fun h => c0 (hb.2 (rest_zero hp hd.le h5 ?_))
    rw [h6] at h
    exact (dvd_add_right (dvd_mul_left _ _)).1 h
theorem row_spec (x y : F) (e q : Usize) (hx : A.good x) (hy : A.good y) (he : e.val < q.val) (hq : e.val + q.val < Usize.max) :
    decode.row I x y e q ⦃ r => A.Has r.val (e.val + q.val + 1) (bw e.val q.val (A.val x) (A.val y)) ⦄ := by
  unfold decode.row
  step with Arith.one A as ⟨o, ho, ho'⟩
  have key : decode.row_loop0 I ⟨0#usize, q⟩ x (alloc.vec.Vec.new F) o ⦃ r => A.Has r.val q.val (A.val x ^ ·) ⦄ := by
    unfold decode.row_loop0
    refine span_loop (σ := alloc.vec.Vec F × F) _ (fun i s => A.Has s.1.val i (A.val x ^ ·) ∧ A.good s.2 ∧ A.val s.2 = A.val x ^ i)
      _ _ _ (_, o) (by simp) ⟨Arith.has_nil _, ho, by simpa using ho'⟩ ?_ ?_
    · rintro i it it' ⟨s, w⟩ _ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      simp only [decode.row_loop0.body, nextOf] at e ⊢
      rw [e]; simp only [bind_tc_ok]
      have := h1.2.1
      step as ⟨v, hv⟩
      step with A.mul w x h2 hx as ⟨u, hu, hu'⟩
      exact ⟨hv ▸ h1.snoc h2 h3, hu, by rw [hu', h3, pow_succ]⟩
    · rintro it ⟨s, w⟩ e hs
      simp only [decode.row_loop0.body, nextOf] at e ⊢
      rw [e]; simpa using hs.1
  step with key as ⟨ps, hp⟩
  have := hp.2.1
  have key1 : decode.row_loop1 I ⟨0#usize, e⟩ y ps (alloc.vec.Vec.new F) ⦃ r => A.Has r.val e.val fun k => -(A.val y * A.val x ^ k) ⦄ := by
    unfold decode.row_loop1
    refine span_loop _ (fun i s => A.Has s.val i fun k => -(A.val y * A.val x ^ k)) _ _ _ _ (by simp) (Arith.has_nil _) ?_ ?_
    · intro i it it' s _ hi e' hs
      simp only [decode.row_loop1.body, nextOf] at e' ⊢
      rw [e']; simp only [bind_tc_ok]
      have hi' : i.val < ps.val.length := by omega
      have := hs.2.1
      step as ⟨t, ht⟩
      step with A.mul y t hy (ht ▸ (hp.at hi').1) as ⟨u, hu, hu'⟩
      step with A.neg u hu as ⟨w, hw, hw'⟩
      step as ⟨v, hv⟩
      rw [hv]; exact hs.snoc hw (by rw [hw', hu', ht, (hp.at hi').2])
    · intro it s e' hs
      simp only [decode.row_loop1.body, nextOf] at e' ⊢
      rw [e']; simpa using hs
  step with key1 as ⟨r, hr⟩
  have := hr.2.1
  step with extend_spec _ A.clone r (alloc.vec.Vec.deref ps) (by simp; omega) as ⟨r1, hr1⟩
  have he' : e.val < ps.val.length := by omega
  step as ⟨t, ht⟩
  step with A.mul y t hy (ht ▸ (hp.at he').1) as ⟨u, hu, hu'⟩
  rw [deref_val] at hr1
  have : r1.val.length = e.val + q.val := by rw [hr1]; simp; omega
  step as ⟨v, hv⟩
  rw [hv, hr1]
  refine Arith.Has.snoc ((hr.append hp).congr fun k hk => ?_) hu ?_
  · rw [bw, if_pos hk]
  · rw [hu', ht, (hp.at he').2, bw, if_neg (by omega), if_neg (by omega)]
theorem meets_spec (a xs ys : Slice F) {n : ℕ} {x y : ℕ → K} (ha : A.Good a.val) (hx : A.Has xs.val n x) (hy : A.Has ys.val n y) :
    decode.meets I a xs ys ⦃ r => r.val = #{i ∈ range n | (A.poly a.val).eval (x i) = y i} ⦄ := by
  unfold decode.meets decode.meets_loop
  have hn := hx.2.1
  have hn' := hy.2.1
  refine span_loop _ (fun j (s : Usize) => s.val = #{i ∈ range j | (A.poly a.val).eval (x i) = y i}) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s _ hi e hs
    simp only [decode.meets_loop.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    have hi' : i.val < xs.val.length := by simpa using hi
    have hi'' : i.val < ys.val.length := by omega
    have hle : s.val ≤ i.val := hs ▸ (card_filter_le _ _).trans (by simp)
    have := xs.property
    step as ⟨t, ht⟩
    step with evaluate_spec a t ha (ht ▸ (hx.at hi').1) as ⟨u, hu, hu'⟩
    step as ⟨t2, ht2⟩
    step with A.eq_spec hu (ht2 ▸ (hy.at hi'').1) as ⟨b, hb⟩
    rw [hu', ht, ht2, (hx.at hi').2, (hy.at hi'').2] at hb
    rw [range_add_one, filter_insert]
    split_ifs with c c' c'
    · step as ⟨s1, hs1⟩
      rw [card_insert_of_notMem (by simp), hs1, hs]
    · exact absurd (hb.1 c) c'
    · exact absurd (hb.2 c') c
    · exact (spec_ok _).2 ⟨rfl, hs⟩
  · intro it s e hs
    simp only [decode.meets_loop.body, nextOf] at e ⊢
    rw [e]; simpa [hn] using hs
theorem misses_pts {xs ys : List F} {n : ℕ} {x y : ℕ → K} (hx : A.Has xs n x) (hy : A.Has ys n y) (a : K[X]) :
    Judge.misses a (A.pts xs ys) = #{i ∈ range n | a.eval (x i) ≠ y i} := by
  have h1 := hx.2.1
  have h2 := hy.2.1
  have : A.pts xs ys = (List.range n).map fun i => (x i, y i) := List.ext_getElem (by simp [Arith.pts, h1, h2]) fun i a b => by
    have : i < n := by simpa using b
    simp [Arith.pts, (hx.at (by omega : i < xs.length)).2, (hy.at (by omega : i < ys.length)).2]
  rw [this, Judge.misses, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext i; simp
end Refine.Moulin.Plan
