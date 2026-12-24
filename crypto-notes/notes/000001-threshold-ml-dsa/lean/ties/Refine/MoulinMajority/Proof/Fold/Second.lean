import Refine.MoulinMajority.Proof.Fold.Sums
import Refine.MoulinMajority.Proof.Fold.Weights
open Moulin MoulinMajority MoulinMajority.Check
/-! # The second fold, and the values of both folds at a coin -/
noncomputable section
namespace Refine.Moulin.Fold
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Refine.Moulin.Check Refine.Moulin.Eng
variable {P : Plan}
/-- Entry b of the inverses is 1/(2 k2 - b). -/
def invAt (P : Plan) (b : ℕ) : Fp := ((2 * P.k2 - b - 1).factorial : Fp) * ((2 * P.k2 - b).factorial : Fp)⁻¹
/-- H of the second fold at opened point number m. -/
def fourthAt (P : Plan) (c : MClaim) (m : ℕ) : Kp := P.fourth.H c (algebraMap Fp Kp ((if m < 1 then m else m + 1 : ℕ) : Fp))
theorem inverses_spec (hP : Sized P) {k2 i4 i5 : Usize} (ek : k2.val = P.k2) (e5 : i5.val = 2 * k2.val) {up down : alloc.vec.Vec field.Fp}
    (hu : Tab IsP up.val (2 * P.k2 + 1) fun i => (i.factorial : Fp)) (hd : Tab IsP down.val (2 * P.k2 + 1) fun i => (i.factorial : Fp)⁻¹) :
    fold.second_products_loop0 ⟨0#usize, i5⟩ k2 up down (alloc.vec.Vec.with_capacity field.Fp i4) ⦃ v =>
      Tab IsP v.val (2 * P.k2) (invAt P) ⦄ := by
  obtain ⟨-, h0, h24, -⟩ := bounds hP
  have hPm : Moulin.P = 16476570255361 := rfl
  unfold fold.second_products_loop0
  refine span_loop _ (fun k (v : alloc.vec.Vec field.Fp) => Tab IsP v.val k (invAt P)) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
  · rintro j it it' v - hj e hv
    have := hv.len
    simp only [fold.second_products_loop0.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step as ⟨m1, em1⟩
    step as ⟨m2, em2⟩
    step with vec_get up m2 hu as ⟨a, ha⟩
    step as ⟨n, en⟩
    step as ⟨n1, en1⟩
    obtain rfl : n1 = m1 := UScalar.eq_of_val_eq (by omega)
    step with vec_get down n1 hd as ⟨b, hb⟩
    step with fp_mul ha hb as ⟨d, hd⟩
    step as ⟨v', ev⟩
    rw [em2, em1, em, ek] at hd
    exact ⟨_, rfl, ev ▸ hv.push hd⟩
  · rintro it it' v e hv
    simp only [fold.second_products_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, (show i5.val = 2 * P.k2 by omega) ▸ hv⟩
/-- The elements times the inverse of their products of differences. -/
def scaledAt (P : Plan) (z : ℕ → Kp) (j : ℕ) : Kp := apart (P.k2 + 1) Nat.cast j • z j
theorem low_spec (hP : Sized P) {c : MClaim} {x y : Slice K} (hx : Tab KIs x.val (P.k2 + 1) c.x) (hy : Tab KIs y.val (P.k2 + 1) c.y)
    {points : alloc.vec.Vec (Array field.Fp 2#usize)} (hp : Pts points.val (P.k2 + 1) Nat.cast) {n : Usize} (en : n.val = P.k2 + 1) :
    fold.second_products_loop1 ⟨0#usize, n⟩ x y points (alloc.vec.Vec.new K) (alloc.vec.Vec.new K) (alloc.vec.Vec.new K) ⦃ r =>
      Tab KIs r.1.val (P.k2 + 1) (scaledAt P c.x) ∧ Tab KIs r.2.1.val (P.k2 + 1) (scaledAt P c.y) ∧ Tab KIs r.2.2.val P.k2 (fourthAt P c) ⦄ := by
  obtain ⟨-, h0, h24, -⟩ := bounds hP
  have hPm : Moulin.P = 16476570255361 := rfl
  unfold fold.second_products_loop1
  refine span_loop _ (fun k (v : alloc.vec.Vec K × alloc.vec.Vec K × alloc.vec.Vec K) => Tab KIs v.1.val k (scaledAt P c.x) ∧
    Tab KIs v.2.1.val k (scaledAt P c.y) ∧ Tab KIs v.2.2.val (if k < 2 then k else k - 1) (fourthAt P c)) _ _ _ _ (by simp)
    ⟨Tab.nil _, Tab.nil _, Tab.nil _⟩ ?_ ?_
  · rintro j it it' ⟨u, v, w⟩ - hj e ⟨hu, hv, hw⟩
    dsimp only at hu hv hw
    have := hu.len; have := hv.len
    have lw : w.val.length ≤ j.val := by rw [hw.len]; split <;> omega
    simp only [fold.second_products_loop1.body, e, bind_tc_ok]
    step with tab_slice x j hx as ⟨a, ha⟩
    step with vec_get points j hp as ⟨q, hq⟩
    step with tab_array q 1#usize hq as ⟨f, hf⟩
    step with k_scale ha hf as ⟨a', ha'⟩
    step as ⟨u', eu⟩
    step with tab_slice y j hy as ⟨b, hb⟩
    step with vec_get points j hp as ⟨q', hq'⟩
    step with tab_array q' 1#usize hq' as ⟨f', hf'⟩
    step with k_scale hb hf' as ⟨b', hb'⟩
    step as ⟨v', ev⟩
    split
    · next ne =>
      have ne : j.val ≠ 1 := by simpa using ne
      step with tab_slice x j hx as ⟨a, ha⟩
      step with tab_slice y j hy as ⟨b, hb⟩
      step with k_mul ha hb as ⟨d, hd⟩
      step as ⟨w', ew⟩
      refine ⟨_, rfl, eu ▸ hu.push ha', ev ▸ hv.push hb', ?_⟩
      rw [ew, show (if j.val + 1 < 2 then j.val + 1 else j.val + 1 - 1) = (if j.val < 2 then j.val else j.val - 1) + 1 by
        split_ifs <;> omega]
      refine hw.push ?_
      unfold fourthAt
      rwa [show (if (if j.val < 2 then j.val else j.val - 1) < 1 then (if j.val < 2 then j.val else j.val - 1)
        else (if j.val < 2 then j.val else j.val - 1) + 1) = j.val by split_ifs <;> omega, fourth_low P c (by omega) (by omega)]
    · next eq =>
      have eq : j.val = 1 := by simpa using eq
      exact (spec_ok _).2 ⟨_, rfl, eu ▸ hu.push ha', ev ▸ hv.push hb', by rw [eq] at hw ⊢; exact hw⟩
  · rintro it it' ⟨u, v, w⟩ e ⟨hu, hv, hw⟩
    simp only [fold.second_products_loop1.body, e, bind_tc_ok]
    rw [en] at hu hv hw
    exact ⟨_, rfl, hu, hv, by rwa [if_neg (by omega)] at hw⟩
theorem past_spec (hP : Sized P) {zs : alloc.vec.Vec K} {z : ℕ → Kp} (hz : Tab KIs zs.val (P.k2 + 1) (scaledAt P z))
    {s : Slice field.Fp} {e : ℕ} (he : P.k2 < e) (he' : e ≤ 2 * P.k2) (hs : Tab IsP s.val (P.k2 + 1) fun l => invAt P (2 * P.k2 - e + l)) :
    fold.scaled_sum zs.deref s ⦃ r => KIs r (ofCoords fun u => ∑ l ∈ range (P.k2 + 1), MoulinMajority.Check.coords (z l) u * apart (P.k2 + 1) Nat.cast l *
      (((e - l - 1).factorial : Fp) * ((e - l).factorial : Fp)⁻¹)) ⦄ := by
  obtain ⟨-, h0, h24, -⟩ := bounds hP
  refine spec_mono (scaled_sum_spec hz.deref hs (by omega)) fun r hr => ?_
  convert hr using 1
  apply MoulinMajority.Check.coords.injective
  funext u
  rw [LinearEquiv.apply_symm_apply, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun l hl => ?_
  have := mem_range.1 hl
  rw [scaledAt, invAt, show 2 * P.k2 - (2 * P.k2 - e + l) = e - l by omega, map_smul, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring
theorem high_spec (hP : Sized P) {c : MClaim} {k2 i8 i10 : Usize} (ek : k2.val = P.k2) (e8 : i8.val = P.k2 + 1)
    (e10 : i10.val = 2 * P.k2 + 1) {up down : alloc.vec.Vec field.Fp}
    (hu : Tab IsP up.val (2 * P.k2 + 1) fun i => (i.factorial : Fp)) (hd : Tab IsP down.val (2 * P.k2 + 1) fun i => (i.factorial : Fp)⁻¹)
    {inverses : alloc.vec.Vec field.Fp} {xs ys : alloc.vec.Vec K} (hi : Tab IsP inverses.val (2 * P.k2) (invAt P))
    (hxs : Tab KIs xs.val (P.k2 + 1) (scaledAt P c.x)) (hys : Tab KIs ys.val (P.k2 + 1) (scaledAt P c.y))
    {p2 : alloc.vec.Vec K} (hp2 : Tab KIs p2.val P.k2 (fourthAt P c)) :
    fold.second_products_loop2 ⟨i8, i10⟩ k2 up down inverses xs ys p2 ⦃ v => Tab KIs v.val (2 * P.k2) (fourthAt P c) ⦄ := by
  obtain ⟨-, h0, h24, -⟩ := bounds hP
  have hPm : Moulin.P = 16476570255361 := rfl
  unfold fold.second_products_loop2
  refine span_loop _ (fun k (v : alloc.vec.Vec K) => Tab KIs v.val (k - 1) (fourthAt P c)) _ _ _ _ (by omega)
    ((show P.k2 = i8.val - 1 by omega) ▸ hp2) ?_ ?_
  · rintro j it it' v hj' hj e hv
    have := hv.len
    have := hi.len
    simp only [fold.second_products_loop2.body, e, secret_deref, bind_tc_ok]
    step with vec_get up j hu as ⟨a, ha⟩
    step as ⟨m, em⟩
    step as ⟨m1, em1⟩
    step with vec_get down m1 hd as ⟨b, hb⟩
    step with fp_mul ha hb as ⟨whole, hw⟩
    step as ⟨n2, en2⟩
    step as ⟨n3, en3⟩
    step as ⟨n4, en4⟩
    step as ⟨n5, en5⟩
    step as ⟨n6, en6⟩
    step as ⟨s, es, _⟩
    have hs := es ▸ hi.slice (a := n3.val) (b := n6.val) (by omega)
    rw [show n6.val - n3.val = P.k2 + 1 by omega, show n3.val = 2 * P.k2 - j.val by omega] at hs
    step with past_spec hP hxs (by omega) (by omega) hs as ⟨f2, h2⟩
    step with k_scale h2 hw as ⟨f3, h3⟩
    step with past_spec hP hys (by omega) (by omega) hs as ⟨f4, h4⟩
    step with k_scale h4 hw as ⟨f5, h5⟩
    step with k_mul h3 h5 as ⟨f6, h6⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, ?_⟩
    rw [ev, show j.val + 1 - 1 = j.val - 1 + 1 by omega]
    refine hv.push ?_
    unfold fourthAt
    rw [if_neg (by omega), show j.val - 1 + 1 = j.val by omega, fourth_H, fourth_past P (by omega) (by omega),
      fourth_past P (by omega) (by omega)]
    rwa [em1, em, ek] at h6
  · rintro it it' v e hv
    simp only [fold.second_products_loop2.body, e, bind_tc_ok]
    exact ⟨_, rfl, (show i10.val - 1 = 2 * P.k2 by omega) ▸ hv⟩
theorem second_products (hP : Sized P) {c : MClaim} {x y : Slice K} (hx : Tab KIs x.val (P.k2 + 1) c.x)
    (hy : Tab KIs y.val (P.k2 + 1) c.y) : fold.second_products x y ⦃ r => Tab KIs r.val (2 * P.k2) (fourthAt P c) ⦄ := by
  obtain ⟨-, h0, h24, -⟩ := bounds hP
  have hl : x.len.val = P.k2 + 1 := by simpa using hx.len
  unfold fold.second_products
  step as ⟨k2, ek⟩
  step as ⟨i2, e2⟩
  have ek : k2.val = P.k2 := by omega
  step with integers_as_points_spec i2 (by omega) as ⟨points, hp⟩
  rw [show i2.val = P.k2 by omega] at hp
  step as ⟨i3, e3⟩
  refine spec_bind (factorials_spec i3 (by omega)) ?_
  rintro ⟨up, down⟩ ⟨hu, hd⟩
  rw [e3, ek] at hu hd
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step with inverses_spec hP ek e5 hu hd as ⟨inverses, hi⟩
  simp only [secret_new, bind_tc_ok]
  step as ⟨i6, e6⟩
  refine spec_bind (low_spec hP hx hy hp (by omega)) ?_
  rintro ⟨xs, ys, h⟩ ⟨hxs, hys, hh⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  exact high_spec hP ek (by omega) (by omega) hu hd hi hxs hys hh
theorem second_fold (hP : Sized P) {r : K} {ρ : Kp} (hr : KIs r ρ) {x : Slice K} {f : ℕ → Kp} (hx : Tab KIs x.val (P.k2 + 1) f) :
    fold.second_fold r x ⦃ v => KIs v (P.fourth.ext f ρ 0) ⦄ := by
  obtain ⟨-, h0, h24, -⟩ := bounds hP
  have hl : x.len.val = P.k2 + 1 := by simpa using hx.len
  unfold fold.second_fold
  step as ⟨i, ei⟩
  step with integers_as_points_spec i (by omega) as ⟨points, hp⟩
  rw [show i.val = P.k2 by omega] at hp
  step with weights_at_spec hr (Tab.deref hp) as ⟨w, hw⟩
  rw [fourth_ext]
  exact inner_spec hw.deref hx le_rfl
theorem second_value (hP : Sized P) {r z : K} {ρ zv : Kp} (hr : KIs r ρ) (hz : KIs z zv) {h : Slice K} {f : ℕ → Kp}
    (hh : Tab KIs h.val (2 * P.k2) f) : fold.second_value r z h ⦃ v =>
      KIs v (MoulinMajority.Check.through (range (2 * P.k2 + 1)) (Nat.cast : ℕ → Fp) (openedOf P.fourth zv f) ρ) ⦄ := by
  obtain ⟨-, h0, h24, -⟩ := bounds hP
  have hl : h.len.val = 2 * P.k2 := by simpa using hh.len
  have := hh.len
  unfold fold.second_value
  step with integers_as_points_spec h.len (by omega) as ⟨points, hp⟩
  rw [hl] at hp
  step with weights_at_spec hr (Tab.deref hp) as ⟨w, hw⟩
  have := hw.len
  step with vec_get w 0#usize hw as ⟨w0, hw0⟩
  step with tab_slice h 0#usize hh as ⟨h0', hh0⟩
  step with k_mul hw0 hh0 as ⟨a, ha⟩
  step with vec_get w 1#usize hw as ⟨w1, hw1⟩
  step as ⟨i, ei⟩
  step as ⟨s1, e1, _⟩
  step with less_spec hz (e1 ▸ hh.slice (a := (1#usize).val) (b := i.val) (by omega)) as ⟨l, hl'⟩
  step with k_mul hw1 hl' as ⟨b, hb⟩
  step with k_add ha hb as ⟨c, hc⟩
  step as ⟨s2, e2, _⟩
  step as ⟨s3, e3, _⟩
  step with inner_spec (e2 ▸ hw.drop 2) (e3 ▸ hh.drop 1) (by omega) as ⟨d, hd⟩
  refine spec_mono (k_add hc hd) fun v hv => ?_
  convert hv using 1
  unfold MoulinMajority.Check.through
  generalize weightAt (K := Kp) (range (2 * P.k2 + 1)) Nat.cast = W
  rw [show 2 * P.k2 + 1 - 2 = 2 * P.k2 - 1 by omega, show i.val = P.k2 by omega,
    show 2 * P.k2 + 1 = 2 * P.k2 - 1 + 1 + 1 by omega, sum_range_succ', sum_range_succ']
  simp [openedOf, Plan.fourth, sum_Ico_eq_sum_range, add_comm 1, add_comm 2]
  ring
theorem first_value (hP : Sized P) (k1 : Usize) (hk : k1.val = P.k1) {r z : K} {ρ zv : Kp} (hr : KIs r ρ) (hz : KIs z zv) {h : Slice K}
    {f : ℕ → Kp} (hh : Tab KIs h.val (2 * P.k1 - 2) f) : fold.first_value k1 r z h ⦃ v =>
      KIs v (MoulinMajority.Check.through (range (2 * P.k1 - 1)) P.second.at (openedOf P.second zv f) ρ) ⦄ := by
  have h0 := P.k1_pos
  have := hh.len
  unfold fold.first_value
  refine spec_bind (roots_as_points_spec k1 hk) ?_
  rintro ⟨_, points⟩ ⟨-, hp⟩
  step with weights_at_spec hr (Tab.deref hp) as ⟨w, hw⟩
  have := hw.len
  step with vec_get w 0#usize hw as ⟨w0, hw0⟩
  step as ⟨i, ei⟩
  step as ⟨s1, e1, _⟩
  step with less_spec hz (e1 ▸ hh.slice (a := 0) (b := i.val) (by omega)) as ⟨l, hl'⟩
  step with k_mul hw0 hl' as ⟨b, hb⟩
  step as ⟨s2, e2, _⟩
  step with inner_spec (e2 ▸ hw.drop 1) hh (by omega) as ⟨d, hd⟩
  refine spec_mono (k_add hb hd) fun v hv => ?_
  convert hv using 1
  unfold MoulinMajority.Check.through
  generalize weightAt (K := Kp) (range (2 * P.k1 - 1)) P.second.at = W
  rw [show 2 * P.k1 - 1 - 1 = 2 * P.k1 - 2 by omega, show i.val = P.k1 - 1 by omega,
    show 2 * P.k1 - 1 = 2 * P.k1 - 2 + 1 by omega, sum_range_succ', add_comm]
  simp [openedOf, Plan.second, add_comm 1]
end Refine.Moulin.Fold
