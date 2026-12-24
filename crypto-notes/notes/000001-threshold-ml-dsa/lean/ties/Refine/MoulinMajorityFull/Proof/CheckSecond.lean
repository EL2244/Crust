import Refine.MoulinMajorityFull.Proof.CheckWeights
open Moulin MoulinMajority MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable {P : Plan}

theorem scaled_spec {x : Slice field.Kp} {points : Slice (Array field.Fp 2#usize)} {n : ℕ} {xs : ℕ → E4} {p : ℕ → Moulin.Fp}
    (hn : n ≤ 2 ^ 26) (hx : Tab Is4 x.val n xs) (hp : Pts points.val n p) : check.scaled x points ⦃ r =>
      Tab IsP r.val (8 * n) fun i => part (xs (i % n)) (i / n) * apart n p (i % n) ⦄ := by
  have hl : x.len.val = n := by simpa using hx.len
  have := hx.len
  unfold check.scaled
  step as ⟨i, ei⟩
  step as ⟨rows, er⟩
  unfold check.scaled_loop0
  refine span_loop _ (fun c (v : alloc.vec.Vec field.Fp) =>
    Tab IsP v.val (c * n) fun i => part (xs (i % n)) (i / n) * apart n p (i % n)) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [er, show (0#usize : Usize).val * n = 0 by simp]; exact Tab.nil _
  · rintro c it it' v - hc e hv
    have hc : c.val < 8 := by simpa using hc
    simp only [check.scaled_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun v : alloc.vec.Vec field.Fp =>
      Tab IsP v.val (c.val * n + n) fun i => part (xs (i % n)) (i / n) * apart n p (i % n)) ?_
      fun v' h => by rw [spec_ok]; exact ⟨_, rfl, by rwa [Nat.succ_mul]⟩
    unfold check.scaled_loop0_loop0
    refine span_loop _ (fun j (v : alloc.vec.Vec field.Fp) =>
      Tab IsP v.val (c.val * n + j) fun i => part (xs (i % n)) (i / n) * apart n p (i % n)) _ _ _ _ (by simp) hv ?_ ?_
    · rintro j it it' v - hj e hv
      have := hv.len
      have : c.val * n ≤ 7 * n := Nat.mul_le_mul_right _ (by omega)
      simp only [check.scaled_loop0_loop0.body, e, bind_tc_ok]
      step with tab_slice x j hx as ⟨f, hf⟩
      step with tab_array f c (is4_iff.1 hf) as ⟨a, ha⟩
      step with tab_slice points j hp as ⟨q, hq⟩
      step with tab_array q 1#usize hq as ⟨b, hb⟩
      step with fp_mul ha hb as ⟨d, hd⟩
      step as ⟨v', ev⟩
      refine ⟨_, rfl, ev ▸ hv.push ?_⟩
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega), show (c.val * n + j.val) / n = c.val by
        rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]]
      exact hd
    · rintro it it' v e hv
      simp only [check.scaled_loop0_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, hl ▸ hv⟩
  · rintro it it' v e hv
    simp only [check.scaled_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hv⟩
theorem dots_spec {rows w : Slice field.Fp} {count : Usize} {g v : ℕ → Moulin.Fp} (hn : count.val ≤ 2 ^ 26)
    (hr : Tab IsP rows.val (8 * count.val) g) (hw : Tab IsP w.val count.val v) :
    check.dots rows count w ⦃ r => Is4 r (ofCoords fun u => ∑ j ∈ range count.val, g (u * count.val + j) * v j) ⦄ := by
  have := hr.len
  have q (f : Fin 8 → Moulin.Fp) (c : Fin 8) : part (ofCoords f) c = f c := by rw [part_fin]; simp
  unfold check.dots check.dots_loop
  refine spec_bind (span_loop _ (fun n (r : Array U64 8#usize) => Upto IsP r.val 8 n fun u => ∑ j ∈ range count.val, g (u * count.val + j) * v j)
    (fun r => Tab IsP r.val 8 fun u => ∑ j ∈ range count.val, g (u * count.val + j) * v j)
    _ _ _ (by simp) (.zero (by simp)) ?_ ?_) fun r hr => (spec_ok _).2 (is4_iff.2 (hr.congr fun c hc => (q (fun u => ∑ j ∈ range count.val, g (u * count.val + j) * v j) ⟨c, hc⟩).symm))
  · intro c it it' r _ hc e h
    have hc : c.val < 8 := hc
    have hb : count.val * c.val + count.val ≤ 8 * count.val := by nlinarith
    simp only [check.dots_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩; step as ⟨a', ea'⟩; step as ⟨b, eb⟩; step as ⟨s, es, _⟩
    have hs : Tab IsP s.val count.val fun j => g (c.val * count.val + j) := by
      have := hr.slice (a := a.val) (b := b.val) (by omega)
      rwa [← es, show b.val - a.val = count.val by omega, ea, mul_comm count.val] at this
    refine spec_bind (fp_dot hs hw (by omega)) fun d hd => ?_
    step as ⟨w', hw'⟩
    exact ⟨_, rfl, by simpa [hw'] using h.set rfl hd⟩
  · intro it it' r e h
    simp only [check.dots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.tab⟩

def invAt (P : Plan) (b : ℕ) : Moulin.Fp := ((2 * P.k2 - b - 1).factorial : Moulin.Fp) * ((2 * P.k2 - b).factorial : Moulin.Fp)⁻¹
def fourthAt (P : Plan) (c : Pairs) (m : ℕ) : E4 := P.fourth.H c (algebraMap Moulin.Fp E4 ((if m < 1 then m else m + 1 : ℕ) : Moulin.Fp))
theorem inverses_spec (hP : Sized P) {k2 i4 i5 : Usize} (ek : k2.val = P.k2) (e5 : i5.val = 2 * k2.val) {up down : alloc.vec.Vec field.Fp}
    (hu : Tab IsP up.val (2 * P.k2 + 1) fun i => (i.factorial : Moulin.Fp)) (hd : Tab IsP down.val (2 * P.k2 + 1) fun i => (i.factorial : Moulin.Fp)⁻¹) :
    check.second_products_loop0 ⟨0#usize, i5⟩ k2 up down (alloc.vec.Vec.with_capacity field.Fp i4) ⦃ v =>
      Tab IsP v.val (2 * P.k2) (invAt P) ⦄ := by
  obtain ⟨-, -, h0, h24, -⟩ := hP.bounds
  have hPm : Moulin.P = 16476570255361 := rfl
  unfold check.second_products_loop0
  refine span_loop _ (fun k (v : alloc.vec.Vec field.Fp) => Tab IsP v.val k (invAt P)) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
  · rintro j it it' v - hj e hv
    have := hv.len
    simp only [check.second_products_loop0.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step as ⟨m1, em1⟩
    step as ⟨m2, em2⟩
    step with vec_get up m2 hu as ⟨a, ha⟩
    step with vec_get down m1 hd as ⟨b, hb⟩
    step with fp_mul ha hb as ⟨d, hd⟩
    step as ⟨v', ev⟩
    rw [em2, em1, em, ek] at hd
    exact ⟨_, rfl, ev ▸ hv.push hd⟩
  · rintro it it' v e hv
    simp only [check.second_products_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, (show i5.val = 2 * P.k2 by omega) ▸ hv⟩
theorem low_spec (hP : Sized P) {c : Pairs} {x y : Slice field.Kp} (hx : Tab Is4 x.val (P.k2 + 1) c.x)
    (hy : Tab Is4 y.val (P.k2 + 1) c.y) {i7 : Usize} (e7 : i7.val = P.k2 + 1) {p1 : alloc.vec.Vec field.Kp}
    (hp1 : Tab Is4 p1.val 1 (fourthAt P c)) :
    check.second_products_loop1 ⟨2#usize, i7⟩ x y p1 ⦃ v => Tab Is4 v.val P.k2 (fourthAt P c) ⦄ := by
  obtain ⟨-, -, h0, h24, -⟩ := hP.bounds
  have hPm : Moulin.P = 16476570255361 := rfl
  unfold check.second_products_loop1
  refine span_loop _ (fun k (v : alloc.vec.Vec field.Kp) => Tab Is4 v.val (k - 1) (fourthAt P c)) _ _ _ _ (by scalar_tac) hp1 ?_ ?_
  · rintro j it it' v hj' hj e hv
    have := hv.len
    have hj' : 2 ≤ j.val := hj'
    simp only [check.second_products_loop1.body, e, bind_tc_ok]
    step with tab_slice x j hx as ⟨a, ha⟩
    step with tab_slice y j hy as ⟨b, hb⟩
    step with kp_mul ha hb as ⟨d, hd⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, ?_⟩
    rw [ev, show j.val + 1 - 1 = j.val - 1 + 1 by omega]
    refine hv.push ?_
    unfold fourthAt
    rwa [if_neg (by omega), show j.val - 1 + 1 = j.val by omega, fourth_low P c (by omega) (by omega)]
  · rintro it it' v e hv
    simp only [check.second_products_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, (show i7.val - 1 = P.k2 by omega) ▸ hv⟩
def scaledAt (P : Plan) (z : ℕ → E4) (i : ℕ) : Moulin.Fp :=
  part (z (i % (P.k2 + 1))) (i / (P.k2 + 1)) * apart (P.k2 + 1) Nat.cast (i % (P.k2 + 1))
theorem past_spec (hP : Sized P) {zs : alloc.vec.Vec field.Fp} {z : ℕ → E4} (hz : Tab IsP zs.val (8 * (P.k2 + 1)) (scaledAt P z))
    (t : Usize) (ht : t.val = P.k2 + 1) {s : Slice field.Fp} {e : ℕ} (he : P.k2 < e) (he' : e ≤ 2 * P.k2)
    (hs : Tab IsP s.val t.val fun l => invAt P (2 * P.k2 - e + l)) :
    check.dots zs.deref t s ⦃ r => Is4 r (ofCoords fun u => ∑ l ∈ range (P.k2 + 1), Check.coords (z l) u * apart (P.k2 + 1) Nat.cast l *
      (((e - l - 1).factorial : Moulin.Fp) * ((e - l).factorial : Moulin.Fp)⁻¹)) ⦄ := by
  obtain ⟨-, -, h0, h24, -⟩ := hP.bounds
  refine spec_mono (dots_spec (by omega) (ht ▸ hz.deref) hs) fun r hr => ?_
  convert hr using 2
  funext u
  rw [ht]
  refine sum_congr rfl fun l hl => ?_
  have := mem_range.1 hl
  rw [scaledAt, Nat.mul_add_mod', Nat.mod_eq_of_lt this, show (u.val * (P.k2 + 1) + l) / (P.k2 + 1) = u.val by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this, zero_add], part_fin, invAt,
    show 2 * P.k2 - (2 * P.k2 - e + l) = e - l by omega]
theorem high_spec (hP : Sized P) {c : Pairs} {k2 i8 i10 : Usize} (ek : k2.val = P.k2) (e8 : i8.val = P.k2 + 1)
    (e10 : i10.val = 2 * P.k2 + 1) {up down : alloc.vec.Vec field.Fp}
    (hu : Tab IsP up.val (2 * P.k2 + 1) fun i => (i.factorial : Moulin.Fp)) (hd : Tab IsP down.val (2 * P.k2 + 1) fun i => (i.factorial : Moulin.Fp)⁻¹)
    {inverses xs ys : alloc.vec.Vec field.Fp} (hi : Tab IsP inverses.val (2 * P.k2) (invAt P))
    (hxs : Tab IsP xs.val (8 * (P.k2 + 1)) (scaledAt P c.x)) (hys : Tab IsP ys.val (8 * (P.k2 + 1)) (scaledAt P c.y))
    {p2 : alloc.vec.Vec field.Kp} (hp2 : Tab Is4 p2.val P.k2 (fourthAt P c)) :
    check.second_products_loop2 ⟨i8, i10⟩ k2 up down inverses xs ys p2 ⦃ v => Tab Is4 v.val (2 * P.k2) (fourthAt P c) ⦄ := by
  obtain ⟨-, -, h0, h24, -⟩ := hP.bounds
  have hPm : Moulin.P = 16476570255361 := rfl
  unfold check.second_products_loop2
  refine span_loop _ (fun k (v : alloc.vec.Vec field.Kp) => Tab Is4 v.val (k - 1) (fourthAt P c)) _ _ _ _ (by omega)
    ((show P.k2 = i8.val - 1 by omega) ▸ hp2) ?_ ?_
  · rintro j it it' v hj' hj e hv
    have := hv.len
    have := hi.len
    simp only [check.second_products_loop2.body, e, bind_tc_ok]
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
    step as ⟨u, eu⟩
    step as ⟨t, et⟩
    step with past_spec hP (eu ▸ hxs) t (by omega) (by omega) (by omega) ((show P.k2 + 1 = t.val by omega) ▸ hs) as ⟨f2, h2⟩
    step with kp_scale h2 hw as ⟨f3, h3⟩
    step as ⟨u', eu'⟩
    step as ⟨t', et'⟩
    step with past_spec hP (eu' ▸ hys) t' (by omega) (by omega) (by omega) ((show P.k2 + 1 = t'.val by omega) ▸ hs) as ⟨f4, h4⟩
    step with kp_scale h4 hw as ⟨f5, h5⟩
    step with kp_mul h3 h5 as ⟨f6, h6⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, ?_⟩
    rw [ev, show j.val + 1 - 1 = j.val - 1 + 1 by omega]
    refine hv.push ?_
    unfold fourthAt
    rw [if_neg (by omega), show j.val - 1 + 1 = j.val by omega, fourth_H, fourth_past P (by omega) (by omega),
      fourth_past P (by omega) (by omega)]
    rwa [em1, em, ek] at h6
  · rintro it it' v e hv
    simp only [check.second_products_loop2.body, e, bind_tc_ok]
    exact ⟨_, rfl, (show i10.val - 1 = 2 * P.k2 by omega) ▸ hv⟩
theorem second_products_spec (hP : Sized P) {c : Pairs} {x y : Slice field.Kp} (hx : Tab Is4 x.val (P.k2 + 1) c.x)
    (hy : Tab Is4 y.val (P.k2 + 1) c.y) : check.second_products x y ⦃ r => Tab Is4 r.val (2 * P.k2) fun m =>
      P.fourth.H c (algebraMap Moulin.Fp E4 (P.fourth.at (if m < P.fourth.first then m else m + 1))) ⦄ := by
  obtain ⟨-, -, h0, h24, -⟩ := hP.bounds
  have hl : x.len.val = P.k2 + 1 := by simpa using hx.len
  have hPm : Moulin.P = 16476570255361 := rfl
  show _ ⦃ r => Tab Is4 (alloc.vec.Vec.val r) (2 * P.k2) (fourthAt P c) ⦄
  unfold check.second_products
  step as ⟨k2, ek⟩
  step as ⟨i2, e2⟩
  have ek : k2.val = P.k2 := by omega
  step with integers_as_points_spec i2 (by omega) as ⟨points, hp⟩
  rw [show i2.val = P.k2 by omega] at hp
  step as ⟨i3, e3⟩
  step with factorials_spec i3 (by omega) as ⟨up, down, hu, hd⟩
  rw [e3, ek] at hu hd
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step with inverses_spec hP ek e5 hu hd as ⟨inverses, hi⟩
  step with scaled_spec (by omega) hx (Tab.deref hp) as ⟨xs, hxs⟩
  step with scaled_spec (by omega) hy (Tab.deref hp) as ⟨ys, hys⟩
  step as ⟨i6, e6⟩
  step as ⟨p0, ep0⟩
  step with tab_slice x 0#usize hx as ⟨x0, hx0⟩
  step with tab_slice y 0#usize hy as ⟨y0, hy0⟩
  step with kp_mul hx0 hy0 as ⟨f, hf⟩
  have hp0 : Tab Is4 p0.val 0 (fourthAt P c) := by rw [ep0]; exact Tab.nil _
  have := hp0.len
  step as ⟨p1, ep1⟩
  have hp1 : Tab Is4 p1.val 1 (fourthAt P c) := ep1 ▸ hp0.push (by rw [show (fourthAt P c) 0 = _ from fourth_low P c (by omega) (Nat.zero_le _)]; exact hf)
  step as ⟨i7, e7⟩
  step with low_spec hP hx hy (show i7.val = _ by omega) hp1 as ⟨p2, hp2⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  exact high_spec hP ek (by omega) (by omega) hu hd hi hxs hys hp2
end Refine.MoulinMajorityFull.Check
