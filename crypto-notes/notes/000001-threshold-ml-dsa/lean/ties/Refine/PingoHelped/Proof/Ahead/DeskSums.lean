import Refine.PingoHelped.Proof.Ahead.DeskAdd
/-! # Helpers ahead: the coordinator takes tags and deposits -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open glaze_helped.ahead.coordinator (Coordinator Committed Session)
variable {Γ : Family}

variable {H : Holder Γ} {co : Coordinator} {D : Desk H.τ}

/-- The three sums of the code. -/
def SumsIs (τ : Tower) (u : coordinator.Sums) (v : List F × List F × List τ.E) : Prop := Holds u.pool.val v.1 ∧ Holds u.prime.val v.2.1 ∧ HoldsL τ u.binary.val v.2.2
def tagged (p : ℕ) (s : Bytes) (out : List Bytes) : List Bytes :=
  out.mapIdx fun a o => if a = p then o else o ++ (s.drop (32 * if a < p then a else a - 1)).take 32

section
variable (hw : Words64) {d : params.Derived} (hd : OnRow d Γ.row) {z : Sizes} (hz : IsSizes z Γ H.Z)
include hw hd hz
theorem echo_spec (p : Usize) (x : Slice U8) (out : Slice (alloc.vec.Vec U8)) (ln : out.val.length = Γ.row.active) {L : ℕ} (hL : L < 2 ^ 40)
    (ho : ∀ o ∈ owned out.val, o.length ≤ L) (hs : 32 * (if p.val < Γ.row.active then Γ.row.active - 1 else Γ.row.active) ≤ x.val.length) (u : coordinator.Sums) {v}
    (hu : SumsIs H.τ u v) (l1 : v.1.length = 1 + 128 * Γ.row.active) (l2 : v.2.1.length = H.Z.series * H.Z.ofSeries Γ)
    (l3 : v.2.2.length = 1 + H.Z.series * (1 + Γ.row.active) + H.Z.count) : coordinator.echo z p x out u ⦃ y out' u' =>
      owned out'.val = tagged p.val (bytes x.val) (owned out.val) ∧ if p.val < Γ.row.active then y = .Ok () ∧ u' = u else
        Res (fun _ w => SumsIs H.τ u' (plus v.1 w.1, plus v.2.1 w.2.1, plus v.2.2 w.2.2)) y (front (bytes x.val) H.deposit) ⦄ := by
  have := hw.max; have f := row_facts hd
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := id hz
  obtain ⟨A, P, C⟩ := v
  obtain ⟨u1, u2, u3⟩ := hu
  dsimp only at u1 u2 u3 l1 l2 l3
  have m4 : H.Z.series * (1 + Γ.row.active) ≤ 2 ^ 16 * 18 := Nat.mul_le_mul z7.1.le (by omega)
  have cnt : H.Z.count ≤ 2 ^ 16 := z7.2.2.2.2.2
  unfold coordinator.echo
  step with reader_new_spec as ⟨r, _, hr⟩
  refine spec_bind (tags_spec hw p hr out ln (by simpa using hs) hL ho) ?_
  rintro ⟨y, r1, out'⟩ ⟨rfl, h1, h2⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  split
  · have c : p.val < Γ.row.active := by scalar_tac
    exact (spec_ok _).2 ⟨h2, by rw [if_pos c]; exact ⟨rfl, rfl⟩⟩
  have c : ¬ p.val < Γ.row.active := by scalar_tac
  rw [if_neg c] at h1 hs
  simp only [if_neg c, front, Holder.deposit, run_bind, run_take, if_pos (show 32 * Γ.row.active ≤ (bytes x.val).length by simpa using hs),
    Option.bind_eq_bind, Option.bind_some, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair, alloc.vec.Vec.index_mut, bind_assoc]
  have lb : u.binary.val.length = C.length := u3.length
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨1#usize⟩ u.binary.slice (by show 1 ≤ u.binary.val.length; omega)) ?_
  rintro ⟨s1, b1⟩ ⟨c1, -, c3⟩
  simp only [uncurry_apply_pair, pure, bind_tc_ok]
  have c1 : s1.val = List.slice 0 1 u.binary.val := c1
  have n1 : (List.slice 0 1 (plus C [])).length = 1 := by simp [List.slice, plus_length]; omega
  refine spec_bind (add_spec hw H.τ h1 u.pool.slice s1 (A := A) (C := List.slice 0 1 (plus C [])) u1 (by rw [HoldsL, c1, map_slice, u3, plus_nil])
    (by omega) (by omega)) ?_
  rintro ⟨y, r2, a1, a2⟩ ⟨w, g1, g2⟩
  rw [n1, l1] at g1 g2
  rw [g1]
  rcases y with _ | er <;> rcases w with ez | w <;> try exact g2.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨h2, g2⟩
  obtain ⟨g2, g3, g4, g5, g6⟩ := g2
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Option.bind_some]
  have k1 : HoldsL H.τ (b1 a2).val (plus C w.1.2) := by
    rw [HoldsL, c3, map_splice, g6, show List.map _ u.binary.slice.val = plus C [] from u3.trans (plus_nil C).symm]
    exact splice (W := []) (by simp [g4]) (by omega)
  refine spec_bind (add_series_spec hw hd hz H.τ g2 u.prime.slice (b1 a2) (A := P) u2 k1 l2 (by omega) g4) ?_
  rintro ⟨y, r3, a3, a4⟩ ⟨q, j1, j2⟩
  rw [j1]
  rcases y with _ | er <;> rcases q with ez | q <;> try exact j2.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨h2, j2⟩
  obtain ⟨j2, j3, j4, j5⟩ := j2
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Option.bind_some, Array.to_slice_mut]
  step as ⟨i, ei⟩
  rw [z6] at ei
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [z2, ei] at e1
  have l4 : a4.val.length = C.length := by rw [j5.length, plus_length]
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨i2⟩ a4 (by show i2.val ≤ a4.val.length; omega)) ?_
  rintro ⟨s2, b2⟩ ⟨d1, -, d3⟩
  simp only [uncurry_apply_pair, bind_tc_ok]
  dsimp only at d1 d3
  have p2 : i2.val = (w.1.2 ++ q.1.flatMap (·.2)).length := by rw [List.length_append, g4, j3]; omega
  have n2 : (List.slice i2.val C.length (plus C (w.1.2 ++ q.1.flatMap (·.2)))).length = H.Z.count := by simp [List.slice, plus_length]; omega
  refine spec_bind (add_spec hw H.τ j2 _ s2 (A := []) (C := List.slice i2.val C.length (plus C (w.1.2 ++ q.1.flatMap (·.2)))) ⟨by simp [Std.Array.empty], by simp [Std.Array.empty]⟩
    (by rw [HoldsL, d1, List.map_drop, j5, List.slice, List.take_of_length_le (by simp [plus_length])]) (by simp) (by omega)) ?_
  rintro ⟨y, r4, a5, a6⟩ ⟨o, t1, t2⟩
  rw [n2, List.length_nil] at t1 t2
  rw [t1]
  refine (spec_ok _).2 ⟨h2, ?_⟩
  rcases y with _ | er <;> rcases o with ez | o <;> try exact t2
  obtain ⟨-, -, t4, -, t6⟩ := t2
  refine ⟨?_, j4, ?_⟩
  · show Holds a1.val (plus A w.1.1)
    rw [← zip_plus (g3.trans l1.symm)]; exact g5
  · show HoldsL H.τ (b2 a6).val (plus C (w.1.2 ++ q.1.flatMap (·.2) ++ o.1.2))
    rw [HoldsL, d3, map_splice, j5, t6, p2]; exact splice (by omega) le_rfl
theorem echoes_spec (x : Slice (alloc.vec.Vec U8)) (lx : x.val.length = Γ.row.T)
    (hx : ∀ p (h : p < x.val.length), 32 * (if p < Γ.row.active then Γ.row.active - 1 else Γ.row.active) ≤ x.val[p].val.length)
    (out : Slice (alloc.vec.Vec U8)) (ho : owned out.val = .replicate Γ.row.active []) (u : coordinator.Sums)
    (hu : SumsIs H.τ u (sums (1 + 128 * Γ.row.active) [], sums (H.Z.series * H.Z.ofSeries Γ) [], sums (1 + H.Z.series * (1 + Γ.row.active) + H.Z.count) [])) :
    coordinator.echoes z x out u ⦃ y out' u' => Res (fun _ w => owned out'.val = (range Γ.row.active).map (fun a => ((range Γ.row.T).filter (· ≠ a)).flatMap fun p =>
        ((owned x.val)[p]!.drop (32 * if a < p then a else a - 1)).take 32) ∧ SumsIs H.τ u' (sums (1 + 128 * Γ.row.active) (w.map (·.1)),
        sums (H.Z.series * H.Z.ofSeries Γ) (w.map (·.2.1)), sums (1 + H.Z.series * (1 + Γ.row.active) + H.Z.count) (w.map (·.2.2)))) y
      (((owned x.val).drop Γ.row.active).mapM (front · H.deposit)) ⦄ := by
  have f := row_facts hd
  unfold coordinator.echoes coordinator.echoes_loop
  refine span_loop stepsSize _ (fun k (q : Slice (alloc.vec.Vec U8) × coordinator.Sums) => ∃ w,
    (((owned x.val).drop Γ.row.active).take (k - Γ.row.active)).mapM (front · H.deposit) = .ok w ∧
    owned q.1.val = (range Γ.row.active).map (fun a => ((range k).filter (· ≠ a)).flatMap fun p => ((owned x.val)[p]!.drop (32 * if a < p then a else a - 1)).take 32) ∧
    (∀ o ∈ owned q.1.val, o.length ≤ 32 * k) ∧ SumsIs H.τ q.2 (sums (1 + 128 * Γ.row.active) (w.map (·.1)),
      sums (H.Z.series * H.Z.ofSeries Γ) (w.map (·.2.1)), sums (1 + H.Z.series * (1 + Γ.row.active) + H.Z.count) (w.map (·.2.2)))) _ _ _ _
    ⟨[], by simp; rfl, by simp [ho], by simp [ho], hu⟩ ?_ ?_
  · rintro p it it' ⟨o, u⟩ - hp e ⟨w, h1, h2, h3, h4⟩
    have hp : p.val < x.val.length := by simpa using hp
    dsimp only at h2 h3 h4
    simp only [coordinator.echoes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    have ev : bytes v.deref.val = (owned x.val)[p.val]! := by rw [owned_get _ _ hp, hv, deref_val]
    refine spec_bind (echo_spec hw hd hz p v.deref o (by simpa using congrArg List.length h2) (by omega) h3 (by rw [deref_val, hv]; exact hx _ hp) u h4
      (sums_length ..) (sums_length ..) (sums_length ..)) ?_
    rintro ⟨y, o', u'⟩ ⟨g1, g2⟩
    dsimp only at g1 g2
    have k2 : owned o'.val = (range Γ.row.active).map fun a => ((range (p.val + 1)).filter (· ≠ a)).flatMap fun p =>
        ((owned x.val)[p]!.drop (32 * if a < p then a else a - 1)).take 32 := by
      rw [g1, h2, ev, tagged]
      refine List.ext_getElem (by simp) fun a a1 a2 => ?_
      simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, List.range_succ, List.filter_append, List.flatMap_append]
      split
      · subst a; simp
      · rw [List.filter_cons_of_pos (by simpa using Ne.symm ‹_›)]; simp
    have k3 : ∀ q ∈ owned o'.val, q.length ≤ 32 * (p.val + 1) := fun q hq => by
      rw [g1, tagged] at hq
      obtain ⟨a, ha, rfl⟩ := List.mem_mapIdx.1 hq
      have := h3 _ (List.getElem_mem ha)
      split
      · omega
      · rw [List.length_append, List.length_take]; omega
    split at g2
    · obtain ⟨rfl, rfl⟩ := g2
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
      exact .inl ⟨_, rfl, w, by rwa [show p.val + 1 - Γ.row.active = p.val - Γ.row.active by omega], k2, k3, h4⟩
    have hj : p.val - Γ.row.active < ((owned x.val).drop Γ.row.active).length := by simp; omega
    have ej : ((owned x.val).drop Γ.row.active)[p.val - Γ.row.active] = bytes v.deref.val := by
      rw [ev, List.getElem_drop, getElem!_pos _ _ (by simpa using hp)]; congr 1; omega
    rcases y with _ | er <;> rcases ey : front (bytes v.deref.val) H.deposit with ez | q <;> rw [ey] at g2 <;> try exact g2.elim
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
      refine .inl ⟨_, rfl, w ++ [q], ?_, k2, k3, by simp only [List.map_append, List.map_singleton, ← sums_snoc]; exact g2⟩
      rw [show p.val + 1 - Γ.row.active = p.val - Γ.row.active + 1 by omega]
      exact each_snoc hj h1 (ej ▸ ey)
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact .inr ⟨_, rfl, by rw [each_stop hj h1 (ej ▸ ey)]; exact g2⟩
  · rintro it it' ⟨o, u⟩ e ⟨w, h1, h2, -, h4⟩
    simp only [coordinator.echoes_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have m : max (0#usize).val x.len.val = Γ.row.T := by simp [lx]
    rw [m] at h1 h2
    rw [List.take_of_length_le (by simp [lx])] at h1
    exact ⟨_, rfl, by rw [h1]; exact ⟨h2, h4⟩⟩
end

theorem echoed_did (hw : Words64) {B} (h : IsDesk B co H D) (x : Slice (alloc.vec.Vec U8)) :
    Coordinator.echoed co x ⦃ Did AllSame (fun c D => IsDesk B c H D ∧ c.group = co.group) (H.echoed (owned x.val)) D ⦄ := by
  have := hw.max; have f := h.facts; have hz := h.sizes.1; have hd := h.row
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := id hz
  obtain ⟨-, -, -, os, -, lay, -, -, dep⟩ := sizes_spec hw hd hz
  have lr : co.roots.val.length = D.roots.length := h.sums.1.length_eq
  have ob : H.Z.ofSeries Γ ≤ 17 * 344 := by
    unfold Form.ofSeries Form.places; exact Nat.mul_le_mul (by omega) (by split <;> omega)
  have m3 : H.Z.series * H.Z.ofSeries Γ ≤ 2 ^ 16 * (17 * 344) := Nat.mul_le_mul z7.1.le ob
  have m4 : H.Z.series * (1 + Γ.row.active) ≤ 2 ^ 16 * 18 := Nat.mul_le_mul z7.1.le (by omega)
  have cnt : H.Z.count ≤ 2 ^ 16 := z7.2.2.2.2.2
  unfold Coordinator.echoed Holder.echoed Did
  rw [Q.get_bind, Q.must_bind]
  by_cases lx : x.val.length = Γ.row.T
  swap
  · rw [if_neg (c := _ ∧ _) fun q => lx (by simpa using q.1), if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, h, rfl⟩
  by_cases ln : D.roots.length = Γ.row.active
  swap
  · rw [if_neg (c := _ ∧ _) fun q => ln q.2, if_neg (by scalar_tac)]
    dsimp only
    rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, h, rfl⟩
  rw [if_pos (c := _ ∧ _) ⟨by simpa using lx, ln⟩, Q.must_bind, if_neg (c := (_ != _) = true) (by scalar_tac)]
  dsimp only
  rw [if_neg (c := (_ != _) = true) (by scalar_tac)]
  step as ⟨s, hs, _⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step with lengths_spec as ⟨r, hr⟩
  have es : owned s.val = (owned x.val).take Γ.row.active := by rw [hs, z6]; simp [owned, List.slice]
  rw [es, z6, e3, e2, z6] at hr
  by_cases c1 : Counted ((owned x.val).take Γ.row.active) Γ.row.active (32 * (Γ.row.active - 1))
  swap
  · rw [hr, if_neg c1, if_neg (c := _ ∧ _) fun q => c1 q.1]
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨rfl, h, trivial⟩
  rw [hr, if_pos c1]
  simp only [branch_ok, bind_tc_ok]
  step as ⟨s1, hs1, _⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step with dep as ⟨i6, e6, b6⟩
  step as ⟨i7, e7⟩
  step with lengths_spec as ⟨r, hr⟩
  have es1 : owned s1.val = (owned x.val).drop Γ.row.active := by rw [hs1, z6]; simp [owned]
  rw [es1, e4, e7, e5, e6, z5, z6] at hr
  by_cases c2 : Counted ((owned x.val).drop Γ.row.active) (Γ.row.T - Γ.row.active) (32 * Γ.row.active + H.Z.deposits Γ)
  swap
  · rw [hr, if_neg c2, if_neg (c := _ ∧ _) fun q => c2 q.2]
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨rfl, h, trivial⟩
  rw [hr, if_pos c2, if_pos (c := _ ∧ _) ⟨c1, c2⟩, Q.lift_bind]
  simp only [branch_ok, bind_tc_ok]
  have kap : params.KAPPA.val = 128 := by simp [params.KAPPA]
  step as ⟨i8, e8⟩
  rw [kap, z6] at e8
  step as ⟨i9, e9⟩
  step with alloc.vec.from_elem_spec field.Fe.Insts.CoreCloneClone field.Fe.ZERO i9 rfl as ⟨pool, hp, _⟩
  step with os as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  rw [z2, e10] at e11
  step with alloc.vec.from_elem_spec field.Fe.Insts.CoreCloneClone field.Fe.ZERO i11 rfl as ⟨prime, hq, _⟩
  step as ⟨i12, e12⟩
  rw [z6] at e12
  step as ⟨i13, e13⟩
  rw [z2, e12] at e13
  step as ⟨i14, e14⟩
  step with lay as ⟨l, l1, l2⟩
  have lc : engine.Layout.count l ⦃ n => n.val = H.Z.count ⦄ := by
    have : l.blocks.val * l.attempts.val = H.Z.count := by rw [l1, l2]; rfl
    unfold engine.Layout.count
    step as ⟨n, hn⟩
    omega
  step with lc as ⟨i15, e15⟩
  step as ⟨i16, e16⟩
  step with alloc.vec.from_elem_spec binary.Big.Insts.CoreCloneClone binary.Big.ZERO i16 rfl as ⟨bin, hb, _⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) co.z.signers (vec_clone _) as ⟨out, ho, _⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have zeros (n : ℕ) : Holds (.replicate n field.Fe.ZERO) (sums n []) := by
    rw [sums_nil]; exact ⟨fun _ h => List.eq_of_mem_replicate h ▸ zero_is.1, by rw [List.map_replicate, zero_is.2]⟩
  refine spec_bind (echoes_spec hw hd hz x lx (fun p hp => ?_) out.slice (by rw [show out.slice.val = out.val from rfl, ho, z6]; simp [owned]) ⟨pool, prime, bin⟩
    ⟨by rw [hp, show i9.val = 1 + 128 * Γ.row.active by omega]; exact zeros _, by rw [hq, e11]; exact zeros _,
      by rw [HoldsL, hb, List.map_replicate, big_zero, e16, e14, e13, e15]; exact (sums_nil _).symm⟩) ?_
  · rw [← bytes_length, ← owned_get _ _ hp, getElem!_pos _ _ (by simpa using hp)]
    split
    · exact (c1.2 _ (List.mem_take_iff_getElem.2 ⟨p, by simp; omega, rfl⟩)).ge
    · rw [c2.2 _ (List.mem_drop_iff_getElem.2 ⟨p - Γ.row.active, by simp; omega, by congr 1; omega⟩)]; omega
  rintro ⟨y, o, u⟩ g
  generalize List.mapM (front · H.deposit) _ = w at g ⊢
  rcases y with _ | er <;> rcases w with ez | w <;> try exact g.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨g, h, trivial⟩
  obtain ⟨g1, g2, g3, g4⟩ := g
  dsimp only at g1 g2 g3 g4
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have lp : u.pool.val.length = 1 + 128 * Γ.row.active := by rw [g2.length, sums_length]
  step as ⟨a, ha⟩
  step with kappas_spec hw co.roots.deref (by rw [deref_val]; exact h.sums.1) (by omega) u.pool.deref (by rw [deref_val]; exact g2) (by rw [sums_length, ln]) as ⟨k, hk⟩
  rw [Q.set_bind]
  refine ⟨g1, h.group, h.sizes, h.names, h.engines, ⟨h.sums.1, ha ▸ g2.get 0 (by omega), hk, g3, g4⟩, h.kept.1, h.kept.2.1, h.kept.2.2.1, fun _ => ⟨?_, ?_, sums_length .., sums_length ..⟩⟩
  · exact h.kept.1.resolve_left (h.kept.2.2.1 (List.ne_nil_of_length_pos (by omega)))
  · show (kappas _ _).length = _
    rw [kappas, List.length_flatten, List.sum_eq_card_nsmul _ 128 fun y hy => by
      obtain ⟨_, hv, rfl⟩ := List.mem_map.1 hy
      obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 hv
      simp]
    simp [ln, Nat.mul_comm]

end Refine.PingoHelped.Ahead
