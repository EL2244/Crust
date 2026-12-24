import Refine.MoulinMajority.Proof.Fold.Base
open Moulin MoulinMajority.Check
/-! # Points, weights and the short loops of the folds -/
noncomputable section
namespace Refine.Moulin.Fold
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Refine.Moulin.Check Refine.Moulin.Eng
variable {P : MoulinMajority.Plan}
theorem isPoint_make {a b : U64} {u v : Fp} (ha : IsP a u) (hb : IsP b v) :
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
    fold.roots k1 ⦃ r => Tab IsP r.val (2 * k1.val) fun i => root k1.val ^ i ⦄ := by
  unfold fold.roots
  step as ⟨f, hf⟩
  step as ⟨p, hp⟩
  have : Moulin.P = 16476570255361 := rfl
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have e2' : i2.val = k1.val := by rw [e2]; scalar_tac
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨w, hw⟩
  step as ⟨i6, e6⟩
  have hw : IsP w (root k1.val) := by
    convert hw using 1; rw [root, e4, e1, e3, e2', hp]; simp
  unfold fold.roots_loop
  refine span_loop _ (fun k (s : field.Fp × alloc.vec.Vec field.Fp) => IsP s.1 (root k1.val ^ k) ∧ Tab IsP s.2.val k fun i => root k1.val ^ i)
    _ _ _ _ (by simp) ⟨by simpa using isP_one, Tab.nil _⟩ ?_ ?_
  · rintro i it it' ⟨a, v⟩ - hi e ⟨ha, hv⟩
    dsimp only at ha hv
    have := hv.len
    simp only [fold.roots_loop.body, e, bind_tc_ok]
    step as ⟨v', ev⟩
    step with fp_mul ha hw as ⟨a', ha'⟩
    exact ⟨_, rfl, by rwa [pow_succ], ev ▸ hv.push ha⟩
  · rintro it it' ⟨a, v⟩ e ⟨ha, hv⟩
    simp only [fold.roots_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, e6 ▸ hv⟩

theorem factorials_spec (n : Usize) (h : n.val ≤ 2 ^ 26) : fold.factorials n ⦃ r =>
    Tab IsP r.1.val (n.val + 1) (fun i => (i.factorial : Fp)) ∧ Tab IsP r.2.val (n.val + 1) fun i => (i.factorial : Fp)⁻¹ ⦄ := by
  unfold fold.factorials
  step as ⟨i, ei⟩
  step with elem_spec as ⟨up, hup⟩
  have l0 : fold.factorials_loop0 ⟨0#usize, n⟩ up ⦃ r => Tab IsP r.val (n.val + 1) fun i => (i.factorial : Fp) ⦄ := by
    unfold fold.factorials_loop0
    refine span_loop _ (fun k (v : alloc.vec.Vec field.Fp) => Tab IsP v.val (n.val + 1) fun i => if i ≤ k then (i.factorial : Fp) else 1)
      _ _ _ _ (by simp) ?_ ?_ ?_
    · rw [hup, ei]; exact Tab.replicate fun j _ => by split_ifs with c; exacts [by simpa [Nat.le_zero.1 c] using isP_one, isP_one]
    · rintro j it it' v - hj e hv
      have := hv.len
      simp only [fold.factorials_loop0.body, e, bind_tc_ok]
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
      simp only [fold.factorials_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, hv.congr fun j hj => if_pos (by omega)⟩
  step with l0 as ⟨up1, h1⟩
  step with vec_get up1 n h1 as ⟨f, hf⟩
  step with fp_inv hf as ⟨f1, hf1⟩
  step as ⟨i1, e1⟩
  step with elem_spec as ⟨down, hdown⟩
  have l1 : fold.factorials_loop1 ⟨0#usize, n⟩ n down ⦃ r => Tab IsP r.val (n.val + 1) fun i => (i.factorial : Fp)⁻¹ ⦄ := by
    unfold fold.factorials_loop1
    refine span_loop _ (fun k (v : alloc.vec.Vec field.Fp) => Tab IsP v.val (n.val + 1) fun i =>
      if n.val ≤ i + k then (i.factorial : Fp)⁻¹ else (n.val.factorial : Fp)⁻¹) _ _ _ _ (by simp) ?_ ?_ ?_
    · rw [hdown, e1]
      exact Tab.replicate fun j _ => by split_ifs with c; exacts [(show n.val = j by simp at c; omega) ▸ hf1, hf1]
    · rintro j it it' v - hj e hv
      have := hv.len
      simp only [fold.factorials_loop1.body, e, bind_tc_ok]
      step as ⟨m, em⟩
      step with vec_get v m hv as ⟨f, hf⟩
      step as ⟨m', em'⟩
      obtain rfl : m' = m := UScalar.eq_of_val_eq (by omega)
      step with hcast_spec as ⟨i1, e1⟩
      step as ⟨f1, h1⟩
      step with fp_mul hf h1 as ⟨f2, h2⟩
      step as ⟨m, em2⟩
      obtain rfl : m = m' := UScalar.eq_of_val_eq (by omega)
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
      simp only [fold.factorials_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, hv.congr fun j hj => if_pos (by omega)⟩
  step with l1 as ⟨down1, h2⟩
  exact ⟨h1, h2⟩
theorem integers_as_points_spec (n : Usize) (h : n.val ≤ 2 ^ 26) :
    fold.integers_as_points n ⦃ r => Pts r.val (n.val + 1) Nat.cast ⦄ := by
  unfold fold.integers_as_points
  step with factorials_spec n h as ⟨p, _, hd⟩
  obtain ⟨up, down⟩ := p
  dsimp only at hd
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  unfold fold.integers_as_points_loop
  refine span_loop _ (fun k (v : alloc.vec.Vec (Array field.Fp 2#usize)) =>
    Tab IsPoint v.val k fun a => ((a : Fp), apart (n.val + 1) Nat.cast a)) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
  · rintro j it it' v - hj e hv
    have := hv.len
    simp only [fold.integers_as_points_loop.body, e, bind_tc_ok]
    step with vec_get down j hd as ⟨f, hf⟩
    step as ⟨m, em⟩
    step with vec_get down m hd as ⟨g, hg⟩
    step with fp_mul hf hg as ⟨both, hb⟩
    step with hcast_spec as ⟨c, ec⟩
    step as ⟨a, ha⟩
    step as ⟨m', em'⟩
    step as ⟨o, eo⟩
    have ha : IsP a (j.val : Fp) := by simpa [ec] using ha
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
    simp only [fold.integers_as_points_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, e1 ▸ hv⟩

theorem weights_at_spec {r : K} {ρ : Kp} {points : Slice (Array field.Fp 2#usize)} {n : ℕ} {x : ℕ → Fp} (hr : KIs r ρ)
    (hp : Pts points.val n x) : fold.weights_at r points ⦃ w => Tab KIs w.val n fun a => weightAt (range n) x a ρ ⦄ := by
  have hn : points.len.val = n := by simpa using hp.len
  have hl := hp.len
  let t (b : ℕ) : Kp := ρ - algebraMap Fp Kp (x b)
  unfold fold.weights_at
  step as ⟨one, h1⟩
  have l0 : fold.weights_at_loop0 ⟨0#usize, points.len⟩ r points one (alloc.vec.Vec.with_capacity K points.len) ⦃ w =>
      Tab KIs w.val n fun a => ∏ b ∈ range a, t b ⦄ := by
    unfold fold.weights_at_loop0
    refine span_loop _ (fun k (s : K × alloc.vec.Vec K) =>
      KIs s.1 (∏ b ∈ range k, t b) ∧ Tab KIs s.2.val k fun a => ∏ b ∈ range a, t b) _ _ _ _ (by simp) ⟨by simpa using h1, Tab.nil _⟩ ?_ ?_
    · rintro i it it' ⟨a, v⟩ - hi e ⟨ha, hv⟩
      dsimp only at ha hv
      have := hv.len
      simp only [fold.weights_at_loop0.body, e, bind_tc_ok]
      step as ⟨v', ev⟩
      step with tab_slice points i hp as ⟨q, hq⟩
      step with tab_array q 0#usize hq as ⟨f, hf⟩
      step with k_of hf as ⟨g, hg⟩
      step with k_sub hr hg as ⟨d, hd⟩
      step with k_mul ha hd as ⟨a', ha'⟩
      exact ⟨_, rfl, by rw [prod_range_succ]; exact ha', ev ▸ hv.push ha⟩
    · rintro it it' ⟨a, v⟩ e ⟨ha, hv⟩
      simp only [fold.weights_at_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, hn ▸ hv⟩
  step with l0 as ⟨w, hw⟩
  step as ⟨one', h1'⟩
  unfold fold.weights_at_loop1
  refine span_loop _ (fun k (s : K × alloc.vec.Vec K) => KIs s.1 (∏ b ∈ Ico (n - k) n, t b) ∧
    Tab KIs s.2.val n fun a => if n ≤ a + k then weightAt (range n) x a ρ else ∏ b ∈ range a, t b) _ _ _ _ (by simp)
    ⟨by simpa using h1', hw.congr fun a ha => (if_neg (by simp; omega)).symm⟩ ?_ ?_
  · rintro k it it' ⟨a, v⟩ - hk e ⟨ha, hv⟩
    dsimp only at ha hv
    have := hv.len
    simp only [fold.weights_at_loop1.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step as ⟨i, ei⟩
    have hi : n - k.val = i.val + 1 := by scalar_tac
    step with vec_get v i hv as ⟨u, hu⟩
    step with k_mul hu ha as ⟨u1, hu1⟩
    step with tab_slice points i hp as ⟨q, hq⟩
    step with tab_array q 1#usize hq as ⟨f, hf⟩
    step with k_scale hu1 hf as ⟨u2, hu2⟩
    step with vec_mut as ⟨_, back, hb⟩
    step with tab_slice points i hp as ⟨q', hq'⟩
    step with tab_array q' 0#usize hq' as ⟨f', hf'⟩
    step with k_of hf' as ⟨g, hg⟩
    step with k_sub hr hg as ⟨d, hd⟩
    step with k_mul ha hd as ⟨a', ha'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [show n - (k.val + 1) = i.val by omega, prod_eq_prod_Ico_succ_bot (by omega), mul_comm, ← hi]; exact ha'
    · dsimp only
      rw [hb]
      refine hv.set ?_ fun j _ hj => by split_ifs <;> first | rfl | omega
      rw [if_neg (show ¬ n ≤ i.val + k.val by omega), hi] at hu2
      rw [if_pos (by omega), weightAt_split (by omega)]; exact hu2
  · rintro it it' ⟨a, v⟩ e ⟨ha, hv⟩
    simp only [fold.weights_at_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, hv.congr fun j hj => if_pos (by omega)⟩

theorem roots_as_points_spec (k1 : Usize) (hk : k1.val = P.k1) :
    fold.roots_as_points k1 ⦃ r => Pts r.1.val P.k1 P.second.at ∧ Pts r.2.val (2 * P.k1 - 1) P.second.at ⦄ := by
  have h0 := P.k1_pos
  have h16 : P.k1 ≤ 2 ^ 16 := (best_le P.products 16).2
  have hP : Moulin.P = 16476570255361 := rfl
  have hw : IsPrimitiveRoot (root P.k1) (2 * P.k1) := by
    obtain ⟨j, hj, e⟩ := P.k1_pow; rw [e]; exact second_root hj
  have hx (n : ℕ) : P.second.at n = if n < P.k1 then root P.k1 ^ (2 * n) else root P.k1 ^ (2 * (n - P.k1) + 1) := rfl
  unfold fold.roots_as_points
  step with roots_spec k1 (by omega) (by omega) as ⟨roots, hr⟩
  rw [hk] at hr
  step with hcast_spec as ⟨i, ei⟩
  step as ⟨f, hf⟩
  step with fp_inv hf as ⟨once, ho⟩
  step with hcast_spec as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨f1, hf1⟩
  step with fp_inv hf1 as ⟨twice, ht⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step with vec_get roots i6 hr as ⟨last, hlast⟩
  have l0 : fold.roots_as_points_loop0 ⟨0#usize, k1⟩ roots once (alloc.vec.Vec.new (Array field.Fp 2#usize)) ⦃ v =>
      Pts v.val P.k1 P.second.at ⦄ := by
    unfold fold.roots_as_points_loop0
    refine span_loop _ (fun k (v : alloc.vec.Vec (Array field.Fp 2#usize)) =>
      Tab IsPoint v.val k fun a => (P.second.at a, apart P.k1 P.second.at a)) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
    · rintro j it it' v - hj e hv
      have := hv.len
      simp only [fold.roots_as_points_loop0.body, e, bind_tc_ok]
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
      simp only [fold.roots_as_points_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, hk ▸ hv⟩
  step with l0 as ⟨pieces, hp⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  have l1 : fold.roots_as_points_loop1 ⟨0#usize, i8⟩ k1 roots twice (alloc.vec.Vec.new (Array field.Fp 2#usize)) last
      ⦃ v => Pts v.val (2 * P.k1 - 1) P.second.at ⦄ := by
    unfold fold.roots_as_points_loop1
    refine span_loop _ (fun k (v : alloc.vec.Vec (Array field.Fp 2#usize)) =>
      Tab IsPoint v.val k fun a => (P.second.at a, apart (2 * P.k1 - 1) P.second.at a)) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
    · rintro j it it' v - hj e hv
      have := hv.len
      simp only [fold.roots_as_points_loop1.body, e, bind_tc_ok]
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
      simp only [fold.roots_as_points_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, (show i8.val = 2 * P.k1 - 1 by omega) ▸ hv⟩
  step with l1 as ⟨all, ha⟩
  exact ⟨hp, ha⟩
theorem pieces_spec (p : Usize) (hp : p.val = P.products) (hP : Sized P) :
    fold.pieces p ⦃ r => ∃ a b, r.val = [a, b] ∧ a.val = P.k1 ∧ b.val = P.k2 ⦄ := by
  have hb := hP.2
  have per_le (k : ℕ) (hk : 0 < k) : ceilDiv p.val k ≤ 2 ^ 24 := Nat.div_le_of_le_mul (by
    have := hP.1; nlinarith [Nat.sub_add_cancel (show 1 ≤ p.val + k by omega)])
  unfold fold.pieces fold.pieces_loop
  refine spec_bind (span_loop _ (fun n k => k.val = best p.val n) (fun k => k.val = best p.val 17) _ _ _ (by decide) rfl ?_ ?_) ?_
  · intro i it it' k h1 h2 e hk
    have h1 : 1 ≤ i.val := h1
    have h2 : i.val < 17 := h2
    have b1 := best_le p.val (i.val - 1)
    rw [Nat.sub_add_cancel h1, ← hk] at b1
    have b2 : 2 ^ (i.val - 1) ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos (by omega)
    have b3 : 2 ^ i.val ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos (by omega)
    have b4 := Nat.two_pow_pos i.val
    have b5 : i.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
    simp only [fold.pieces_loop.body, e, bind_tc_ok]
    step as ⟨next, hn⟩
    have hn : next.val = 2 ^ i.val := by
      rw [hn, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have := per_le next.val (by omega); have := per_le k.val b1.1
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩
    rw [best_succ _ h1, ← hk, ← hn]
    split <;> rename_i c <;> simp only [spec_ok] <;> refine ⟨_, rfl, ?_⟩
    · rw [if_pos (by scalar_tac)]
    · rw [if_neg (by scalar_tac)]
  · intro it it' k e hk
    simp only [fold.pieces_loop.body, e, bind_tc_ok]; exact ⟨_, rfl, hk⟩
  · intro k hk
    rw [hp, best_k1] at hk
    have := P.k1_pos
    step as ⟨b, hb⟩
    exact ⟨k, b, rfl, hk, by rw [hb, hp, hk]; rfl⟩
theorem misses_spec {r : K} {ρ : Kp} (hr : KIs r ρ) (k : Usize) (hk : k.val < 2 ^ 31) :
    fold.misses r k ⦃ b => (b = true ↔ ∀ e ∈ Icc 1 k.val, ρ ≠ algebraMap Fp Kp (e : ℕ)) ⦄ := by
  unfold fold.misses fold.misses_loop
  step as ⟨n, hn⟩
  refine span_loop _ (fun n (b : Bool) => b = true ↔ ∀ e ∈ Ico 1 n, ρ ≠ algebraMap Fp Kp (e : ℕ)) _ _ _ _ (by scalar_tac) (by simp) ?_ ?_
  · intro i it it' b h1 h2 e hb
    simp only [fold.misses_loop.body, e, bind_tc_ok]
    step with hcast_spec as ⟨j, hj⟩
    step as ⟨f, hf⟩; step with k_of hf as ⟨g, hg⟩; step with k_ne hr hg as ⟨t, ht⟩
    have h1 : 1 ≤ i.val := h1
    refine ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hb, ht, hj, ← Finset.insert_Ico_right_eq_Ico_add_one h1]
    simp [and_comm]
  · intro it it' b e hb
    simp only [fold.misses_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hb, hn]; rfl⟩
theorem inner_spec {a b : Slice K} {n m : ℕ} {f g : ℕ → Kp} (ha : Tab KIs a.val n f) (hb : Tab KIs b.val m g) (h : n ≤ m) :
    fold.inner a b ⦃ r => KIs r (∑ i ∈ range n, f i * g i) ⦄ := by
  have := ha.1
  unfold fold.inner fold.inner_loop
  step as ⟨z0, h0⟩
  refine span_loop _ (fun k s => KIs s (∑ i ∈ range k, f i * g i)) _ _ _ _ (by scalar_tac) (by simpa using h0) ?_ ?_
  · intro i it it' s h1 h2 e hs
    simp only [fold.inner_loop.body, e, bind_tc_ok]
    step with tab_slice a i ha as ⟨x, hx⟩; step with tab_slice b i hb as ⟨y, hy⟩
    step with k_mul hx hy as ⟨z, hz⟩; step with k_add hs hz as ⟨w, hw⟩
    exact ⟨_, rfl, by rwa [sum_range_succ]⟩
  · intro it it' s e hs
    simp only [fold.inner_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [this] using hs⟩
theorem less_spec {z : K} {v : Kp} {a : Slice K} {n : ℕ} {f : ℕ → Kp} (hz : KIs z v) (ha : Tab KIs a.val n f) :
    fold.less z a ⦃ r => KIs r (v - ∑ i ∈ range n, f i) ⦄ := by
  have := ha.1
  unfold fold.less fold.less_loop
  refine span_loop _ (fun k s => KIs s (v - ∑ i ∈ range k, f i)) _ _ _ _ (by scalar_tac) (by simpa using hz) ?_ ?_
  · intro i it it' s h1 h2 e hs
    simp only [fold.less_loop.body, e, bind_tc_ok]
    step with tab_slice a i ha as ⟨x, hx⟩
    step with k_sub hs hx as ⟨w, hw⟩
    exact ⟨_, rfl, by rwa [sum_range_succ, ← sub_sub]⟩
  · intro it it' s e hs
    simp only [fold.less_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [this] using hs⟩
end Refine.Moulin.Fold
