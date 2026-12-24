import Refine.MoulinMajorityFull.Proof.CheckField
import Refine.MoulinMajorityFull.Proof.PortFft
import Rust.MoulinMajorityFull.Funs.EngineCheck
open Moulin MoulinMajority moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable {P : Plan}
theorem isPoint_make {a b : U64} {u v : Moulin.Fp} (ha : IsP a u) (hb : IsP b v) :
    IsPoint (Array.make 2#usize [a, b] : Array U64 2#usize) (u, v) := ((Tab.nil _).push ha).push hb
theorem vec_get {α β : Type} {R : α → β → Prop} {n : ℕ} {f : ℕ → β} (s : alloc.vec.Vec α) (i : Usize) (h : Tab R s.val n f)
    (hi : i.val < n) : s.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem vec_mut {α : Type} (s : alloc.vec.Vec α) (i : Usize) (hi : i.val < s.val.length) :
    s.index_mut_usize i ⦃ _ back => ∀ y, (back y).val = s.val.set i.val y ⦄ := by
  step as ⟨x, back, e, e'⟩; simp [e']
theorem elem_spec (x : field.Fp) (n : Usize) :
    alloc.vec.from_elem field.Fp.Insts.CoreCloneClone x n ⦃ v => v.val = List.replicate n.val x ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ x n rfl) fun _ h => h.1
theorem hcast_spec (i : Usize) (h : i.val ≤ 2 ^ 40) : lift (UScalar.hcast .I64 i) ⦃ r => r.val = i.val ⦄ := by
  exact UScalar.hcast_inBounds_spec _ _ (by scalar_tac)

theorem roots_spec (k1 : Usize) (h0 : 0 < k1.val) (h : k1.val ≤ 2 ^ 16) :
    check.roots k1 ⦃ r => Tab IsP r.val (2 * k1.val) fun i => root k1.val ^ i ⦄ := by
  unfold check.roots
  step as ⟨f, hf⟩
  step as ⟨p, hp⟩
  have : Moulin.P = 16476570255361 := rfl
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have e2' : i2.val = k1.val := by rw [e2]; scalar_tac
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨w, hw⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  have hw : IsP w (root k1.val) := by
    convert hw using 1; rw [root, e4, e1, e3, e2', hp]; simp
  unfold check.roots_loop
  refine span_loop _ (fun k (s : field.Fp × alloc.vec.Vec field.Fp) => IsP s.1 (root k1.val ^ k) ∧ Tab IsP s.2.val k fun i => root k1.val ^ i)
    _ _ _ _ (by simp) ⟨by simpa using isP_one, Tab.nil _⟩ ?_ ?_
  · rintro i it it' ⟨a, v⟩ - hi e ⟨ha, hv⟩
    dsimp only at ha hv
    have := hv.len
    simp only [check.roots_loop.body, e, bind_tc_ok]
    step as ⟨v', ev⟩
    step with fp_mul ha hw as ⟨a', ha'⟩
    exact ⟨_, rfl, by rwa [pow_succ], ev ▸ hv.push ha⟩
  · rintro it it' ⟨a, v⟩ e ⟨ha, hv⟩
    simp only [check.roots_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, e6 ▸ hv⟩

theorem factorials_spec (n : Usize) (h : n.val ≤ 2 ^ 26) : check.factorials n ⦃ r =>
    Tab IsP r.1.val (n.val + 1) (fun i => (i.factorial : Moulin.Fp)) ∧ Tab IsP r.2.val (n.val + 1) fun i => (i.factorial : Moulin.Fp)⁻¹ ⦄ := by
  unfold check.factorials
  step as ⟨i, ei⟩
  step with elem_spec as ⟨up, hup⟩
  have l0 : check.factorials_loop0 ⟨0#usize, n⟩ up ⦃ r => Tab IsP r.val (n.val + 1) fun i => (i.factorial : Moulin.Fp) ⦄ := by
    unfold check.factorials_loop0
    refine span_loop _ (fun k (v : alloc.vec.Vec field.Fp) => Tab IsP v.val (n.val + 1) fun i => if i ≤ k then (i.factorial : Moulin.Fp) else 1)
      _ _ _ _ (by simp) ?_ ?_ ?_
    · rw [hup, ei]; exact Tab.replicate fun j _ => by split_ifs with c; exacts [by simpa [Nat.le_zero.1 c] using isP_one, isP_one]
    · rintro j it it' v - hj e hv
      have := hv.len
      simp only [check.factorials_loop0.body, e, bind_tc_ok]
      step with vec_get v j hv as ⟨f, hf⟩
      step with hcast_spec as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨f1, h1⟩
      step with fp_mul hf h1 as ⟨f2, h2⟩
      step as ⟨i3, e3⟩
      step with vec_mut as ⟨_, back, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [hb, e3]
      refine hv.set ?_ fun k _ hk => by split_ifs <;> first | rfl | omega
      convert h2 using 1
      simp [e2, e1, Nat.factorial_succ, mul_comm]
    · rintro it it' v e hv
      simp only [check.factorials_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, hv.congr fun j hj => if_pos (by omega)⟩
  step with l0 as ⟨up1, h1⟩
  step with vec_get up1 n h1 as ⟨f, hf⟩
  step with fp_inv hf as ⟨f1, hf1⟩
  step as ⟨i1, e1⟩
  step with elem_spec as ⟨down, hdown⟩
  have l1 : check.factorials_loop1 ⟨0#usize, n⟩ n down ⦃ r => Tab IsP r.val (n.val + 1) fun i => (i.factorial : Moulin.Fp)⁻¹ ⦄ := by
    unfold check.factorials_loop1
    refine span_loop _ (fun k (v : alloc.vec.Vec field.Fp) => Tab IsP v.val (n.val + 1) fun i =>
      if n.val ≤ i + k then (i.factorial : Moulin.Fp)⁻¹ else (n.val.factorial : Moulin.Fp)⁻¹) _ _ _ _ (by simp) ?_ ?_ ?_
    · rw [hdown, e1]
      exact Tab.replicate fun j _ => by split_ifs with c; exacts [(show n.val = j by simp at c; omega) ▸ hf1, hf1]
    · rintro j it it' v - hj e hv
      have := hv.len
      simp only [check.factorials_loop1.body, e, bind_tc_ok]
      step as ⟨m, em⟩
      step with vec_get v m hv as ⟨f, hf⟩
      step with hcast_spec as ⟨i1, e1⟩
      step as ⟨f1, h1⟩
      step with fp_mul hf h1 as ⟨f2, h2⟩
      step as ⟨i3, e3⟩
      step with vec_mut as ⟨_, back, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [hb]
      refine hv.set ?_ fun k _ hk => by split_ifs <;> first | rfl | omega
      convert h2 using 1
      have hm : m.val = i3.val + 1 := by omega
      have : Moulin.P = 16476570255361 := rfl
      have := cast_ne (n := i3.val + 1) (by omega) (by omega)
      rw [if_pos (by omega), if_pos (by omega), e1, hm, Nat.factorial_succ]
      push_cast at this ⊢
      field_simp
    · rintro it it' v e hv
      simp only [check.factorials_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, hv.congr fun j hj => if_pos (by omega)⟩
  step with l1 as ⟨down1, h2⟩
  exact ⟨h1, h2⟩
theorem integers_as_points_spec (n : Usize) (h : n.val ≤ 2 ^ 26) :
    check.integers_as_points n ⦃ r => Pts r.val (n.val + 1) Nat.cast ⦄ := by
  unfold check.integers_as_points
  step with factorials_spec n h as ⟨p, _, hd⟩
  obtain ⟨up, down⟩ := p
  dsimp only at hd
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  unfold check.integers_as_points_loop
  refine span_loop _ (fun k (v : alloc.vec.Vec (Array field.Fp 2#usize)) =>
    Tab IsPoint v.val k fun a => ((a : Moulin.Fp), apart (n.val + 1) Nat.cast a)) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
  · rintro j it it' v - hj e hv
    have := hv.len
    simp only [check.integers_as_points_loop.body, e, bind_tc_ok]
    step with vec_get down j hd as ⟨f, hf⟩
    step as ⟨m, em⟩
    step with vec_get down m hd as ⟨g, hg⟩
    step with fp_mul hf hg as ⟨both, hb⟩
    step with hcast_spec as ⟨c, ec⟩
    step as ⟨a, ha⟩
    step as ⟨m', em'⟩
    step as ⟨o, eo⟩
    have ha : IsP a (j.val : Moulin.Fp) := by simpa [ec] using ha
    have hj := apart_cast (n := n.val) (a := j.val) (by omega)
    split
    · step with fp_neg hb as ⟨nb, hn⟩
      step as ⟨v', ev⟩
      rw [if_neg (by scalar_tac), ← em, neg_one_mul] at hj
      exact ⟨_, rfl, ev ▸ hv.push (isPoint_make ha (hj ▸ hn))⟩
    · step as ⟨v', ev⟩
      rw [if_pos (by scalar_tac), ← em, one_mul] at hj
      exact ⟨_, rfl, ev ▸ hv.push (isPoint_make ha (hj ▸ hb))⟩
  · rintro it it' v e hv
    simp only [check.integers_as_points_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, e1 ▸ hv⟩

theorem weights_at_spec {r : Kp} {ρ : E4} {points : Slice (Array field.Fp 2#usize)} {n : ℕ} {x : ℕ → Moulin.Fp} (hr : Is4 r ρ)
    (hp : Pts points.val n x) : check.weights_at r points ⦃ w => Tab Is4 w.val n fun a => weightAt (range n) x a ρ ⦄ := by
  have hn : points.len.val = n := by simpa using hp.len
  have hl := hp.len
  let t (b : ℕ) : E4 := ρ - algebraMap Moulin.Fp E4 (x b)
  unfold check.weights_at
  refine spec_bind (kp_of isP_one) fun one h1 => ?_
  rw [map_one] at h1
  have l0 : check.weights_at_loop0 ⟨0#usize, points.len⟩ r points one (alloc.vec.Vec.with_capacity Kp points.len) ⦃ w =>
      Tab Is4 w.val n fun a => ∏ b ∈ range a, t b ⦄ := by
    unfold check.weights_at_loop0
    refine span_loop _ (fun k (s : Kp × alloc.vec.Vec Kp) =>
      Is4 s.1 (∏ b ∈ range k, t b) ∧ Tab Is4 s.2.val k fun a => ∏ b ∈ range a, t b) _ _ _ _ (by simp) ⟨by simpa using h1, Tab.nil _⟩ ?_ ?_
    · rintro i it it' ⟨a, v⟩ - hi e ⟨ha, hv⟩
      dsimp only at ha hv
      have := hv.len
      simp only [check.weights_at_loop0.body, e, bind_tc_ok]
      step as ⟨v', ev⟩
      step with tab_slice points i hp as ⟨q, hq⟩
      step with tab_array q 0#usize hq as ⟨f, hf⟩
      step with kp_of hf as ⟨g, hg⟩
      step with kp_sub hr hg as ⟨d, hd⟩
      step with kp_mul ha hd as ⟨a', ha'⟩
      exact ⟨_, rfl, by rw [prod_range_succ]; exact ha', ev ▸ hv.push ha⟩
    · rintro it it' ⟨a, v⟩ e ⟨ha, hv⟩
      simp only [check.weights_at_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, hn ▸ hv⟩
  step with l0 as ⟨w, hw⟩
  refine spec_bind (kp_of isP_one) fun one' h1' => ?_
  rw [map_one] at h1'
  unfold check.weights_at_loop1
  refine span_loop _ (fun k (s : Kp × alloc.vec.Vec Kp) => Is4 s.1 (∏ b ∈ Ico (n - k) n, t b) ∧
    Tab Is4 s.2.val n fun a => if n ≤ a + k then weightAt (range n) x a ρ else ∏ b ∈ range a, t b) _ _ _ _ (by simp)
    ⟨by simpa using h1', hw.congr fun a ha => (if_neg (by simp; omega)).symm⟩ ?_ ?_
  · rintro k it it' ⟨a, v⟩ - hk e ⟨ha, hv⟩
    dsimp only at ha hv
    have := hv.len
    simp only [check.weights_at_loop1.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step as ⟨i, ei⟩
    have hi : n - k.val = i.val + 1 := by scalar_tac
    step with vec_get v i hv as ⟨u, hu⟩
    step with kp_mul hu ha as ⟨u1, hu1⟩
    step with tab_slice points i hp as ⟨q, hq⟩
    step with tab_array q 1#usize hq as ⟨f, hf⟩
    step with kp_scale hu1 hf as ⟨u2, hu2⟩
    step with vec_mut as ⟨_, back, hb⟩
    step with tab_slice points i hp as ⟨q', hq'⟩
    step with tab_array q' 0#usize hq' as ⟨f', hf'⟩
    step with kp_of hf' as ⟨g, hg⟩
    step with kp_sub hr hg as ⟨d, hd⟩
    step with kp_mul ha hd as ⟨a', ha'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [show n - (k.val + 1) = i.val by omega, prod_eq_prod_Ico_succ_bot (by omega), mul_comm, ← hi]; exact ha'
    · dsimp only
      rw [hb]
      refine hv.set ?_ fun j _ hj => by split_ifs <;> first | rfl | omega
      rw [if_neg (show ¬ n ≤ i.val + k.val by omega), hi] at hu2
      rw [if_pos (by omega), weightAt_split (by omega)]; exact hu2
  · rintro it it' ⟨a, v⟩ e ⟨ha, hv⟩
    simp only [check.weights_at_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, hv.congr fun j hj => if_pos (by omega)⟩

theorem roots_as_points_spec (k1 : Usize) (hk : k1.val = P.k1) :
    check.roots_as_points k1 ⦃ r => Pts r.1.val P.k1 P.second.at ∧ Pts r.2.val (2 * P.k1 - 1) P.second.at ⦄ := by
  have h0 := P.k1_pos
  have h16 : P.k1 ≤ 2 ^ 16 := (best_le P.products 16).2
  have hP : Moulin.P = 16476570255361 := rfl
  have hw : IsPrimitiveRoot (root P.k1) (2 * P.k1) := by
    obtain ⟨j, hj, e⟩ := P.k1_pow; rw [e]; exact second_root hj
  have hx (n : ℕ) : P.second.at n = if n < P.k1 then root P.k1 ^ (2 * n) else root P.k1 ^ (2 * (n - P.k1) + 1) := rfl
  unfold check.roots_as_points
  step with roots_spec k1 (by omega) (by omega) as ⟨roots, hr⟩
  rw [hk] at hr
  step with hcast_spec as ⟨i, ei⟩
  step as ⟨f, hf⟩
  step with fp_inv hf as ⟨once, ho⟩
  step with hcast_spec as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨f1, hf1⟩
  step with fp_inv hf1 as ⟨twice, ht⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step with vec_get roots i6 hr as ⟨last, hlast⟩
  have l0 : check.roots_as_points_loop0 ⟨0#usize, k1⟩ roots once (alloc.vec.Vec.with_capacity (Array field.Fp 2#usize) k1) ⦃ v =>
      Pts v.val P.k1 P.second.at ⦄ := by
    unfold check.roots_as_points_loop0
    refine span_loop _ (fun k (v : alloc.vec.Vec (Array field.Fp 2#usize)) =>
      Tab IsPoint v.val k fun a => (P.second.at a, apart P.k1 P.second.at a)) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
    · rintro j it it' v - hj e hv
      have := hv.len
      simp only [check.roots_as_points_loop0.body, e, bind_tc_ok]
      step as ⟨m, em⟩
      step with vec_get roots m hr as ⟨a, ha⟩
      step as ⟨m', em'⟩
      step with vec_get roots m' hr as ⟨a', ha'⟩
      step with fp_mul ha' ho as ⟨b, hb⟩
      step as ⟨v', ev⟩
      have ex : P.second.at j.val = root P.k1 ^ (2 * j.val) := if_pos (by omega)
      refine ⟨_, rfl, ev ▸ hv.push (isPoint_make (by rw [ex, ← em]; exact ha) ?_)⟩
      rw [apart_even (x := P.second.at) h0 (cast_ne h0 (by omega)) hw (fun n hn => if_pos hn) (by omega), ex, ← em']
      simpa [ei, hk] using hb
    · rintro it it' v e hv
      simp only [check.roots_as_points_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, hk ▸ hv⟩
  step with l0 as ⟨pieces, hp⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  have l1 : check.roots_as_points_loop1 ⟨0#usize, i8⟩ k1 roots twice (alloc.vec.Vec.with_capacity (Array field.Fp 2#usize) i4) last
      ⦃ v => Pts v.val (2 * P.k1 - 1) P.second.at ⦄ := by
    unfold check.roots_as_points_loop1
    refine span_loop _ (fun k (v : alloc.vec.Vec (Array field.Fp 2#usize)) =>
      Tab IsPoint v.val k fun a => (P.second.at a, apart (2 * P.k1 - 1) P.second.at a)) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
    · rintro j it it' v - hj e hv
      have := hv.len
      simp only [check.roots_as_points_loop1.body, e, bind_tc_ok]
      refine spec_bind (Pₘ := fun a => IsP a (P.second.at j.val)) ?_ fun a ha => ?_
      · split
        · step as ⟨m, em⟩
          step with vec_get roots m hr as ⟨a, ha⟩
          rw [hx, if_pos (by scalar_tac), ← em]; exact ha
        · step as ⟨m, em⟩
          step as ⟨m1, em1⟩
          step as ⟨m2, em2⟩
          step with vec_get roots m2 hr as ⟨a, ha⟩
          rw [hx, if_neg (by scalar_tac), ← hk, ← em, ← em1, ← em2, hk]; exact ha
      step with fp_sub ha hlast as ⟨d, hd⟩
      step with fp_mul ha hd as ⟨c, hc⟩
      step with fp_mul hc ht as ⟨b, hb⟩
      step as ⟨v', ev⟩
      refine ⟨_, rfl, ev ▸ hv.push (isPoint_make ha ?_)⟩
      rw [apart_all h0 (cast_ne (by omega) (by omega)) hw (fun n _ => hx n) (by omega)]
      simpa [e2, e1, e6, e5, hk] using hb
    · rintro it it' v e hv
      simp only [check.roots_as_points_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, (show i8.val = 2 * P.k1 - 1 by omega) ▸ hv⟩
  step with l1 as ⟨all, ha⟩
  exact ⟨hp, ha⟩
end Refine.MoulinMajorityFull.Check
