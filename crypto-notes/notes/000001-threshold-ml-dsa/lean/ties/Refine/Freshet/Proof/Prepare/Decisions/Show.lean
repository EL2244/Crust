import Refine.Freshet.Proof.Prepare.Decisions.Base
/-! # Showings on request -/
noncomputable section
namespace Refine.Freshet.Prepare.Decide
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (Within modQ Words)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings vget sget vempty zref zmut znew vext aext dext
  vto vfrom vrange srange vpush vfill vmut flatMap_range_get nats_get fq_get fq_length fq_cut fq_drop fq_take q_val)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen lagrange points numbers blend addVals)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}

variable [X : Ext]
theorem put_showing_spec (U : On X O grp g) (x : party.Spared) (hx : SparedGood g x) (i : Usize) {l : ℕ} (hi : i.val = l - 1)
    (hl : l ∈ (sparedOf x).earlier.counted) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 40) : x.put_showing grp i out ⦃ r =>
      bytes r.val = bytes out.val ++ (let e := (sparedOf x).earlier; let k := e.held.sieves[l - 1]!; let high := e.held.high[l - 1]!
        leaves O g e.session.shape k high ++ (sparedOf x).sorted[l - 1]!.spare.flatMap (salted O g k high)) ∧
      r.val.length ≤ out.val.length + 2 ^ 28 ⦄ := by
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨⟨⟨g1, g2, g3, -, g4⟩, g5, -⟩, -, r2, -⟩ := hx
  obtain ⟨-, l2, -, -, l5, -⟩ := held_lengths g2
  obtain ⟨m1, m2⟩ := g3.2 l hl
  obtain ⟨-, lh⟩ := held_at g2 (g4 l hl)
  have l6 : x.sorted.val.length = g.s.n := by simpa [sparedOf] using g5.1
  have ht := g5.2 l hl
  have et : (sparedOf x).sorted[l - 1]! = sortedOf x.sorted.val[l - 1]! := sorted_get _ (by omega)
  rw [et] at ht ⊢
  obtain ⟨-, -, -, -, -, -, -, -, -, -, z1, z2, -⟩ := g1.2.sizes U.group.setting.ok
  have z3 : g.s.shareLen ≤ 736 * 3 := by have := U.group.setting.ok.sizes; unfold Setting.shareLen; omega
  dsimp only
  rw [show (sparedOf x).earlier.held.sieves = arrays x.earlier.held.sieves.val.val from rfl, Refine.RangeKeys.arrays_get _ _ (by omega),
    show (sparedOf x).earlier.held.high = rowsOf x.earlier.held.high.val.val from rfl, rows_get]
  unfold party.Spared.put_showing party.Spared.put_showing_loop
  simp only [bind_tc_ok, zref, vget x.sorted hi (by omega), vget x.earlier.held.sieves.val hi (by omega),
    vget x.earlier.held.high.val hi (by omega)]
  have rh := red_get r2 (l - 1)
  generalize hk : x.earlier.held.sieves.val.val[l - 1]! = k
  generalize hh : x.earlier.held.high.val.val[l - 1]! = high at *
  generalize x.sorted.val[l - 1]! = t at *
  step with leaves_spec U.at (x := x.earlier.session.shape) g1.2 k high.deref (by rwa [deref_val]) (by rwa [deref_val]) as ⟨v, v1, v2⟩
  have v3 : v.val.length < 48 * 2 ^ 15 := by rw [v2]; exact Nat.mul_lt_mul_of_pos_left z1 (by norm_num)
  step with dext as ⟨o, o1, o2⟩
  rw [deref_val] at v1
  have ls : t.spare.val.length < 2 ^ 15 := by rw [← nats_length]; exact ht.2.1.trans_lt z2
  refine index_loop _ (fun j (y : alloc.vec.Vec U8) => bytes y.val = bytes o.val ++ ((List.range j).flatMap fun j =>
    salted O g (bytes k.val) (fq high.val) (t.spare.val[j]!).val) ∧ y.val.length ≤ o.val.length + 4096 * j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' y hj e ⟨d1, d2⟩
    have hj' : j.val < t.spare.val.length := by simpa using hj
    have ha := spare_lt ht (nats_mem _ hj')
    unfold party.Spared.put_showing_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, zref, vget x.earlier.held.sieves.val hi (by omega), vget x.earlier.held.high.val hi (by omega), hk, hh,
      vget t.spare rfl hj']
    step with salted_spec U.at k high.deref _ (by rwa [deref_val]) (by
      rw [deref_val, lh]; exact (Nat.mul_le_mul_left _ ha).trans (Nat.le_add_right _ _)) as ⟨z, z4, z5⟩
    step with dext as ⟨y', y1, y2⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [flat_succ, y1, d1, z4, deref_val, List.append_assoc]
  · rintro it it' y e ⟨d1, d2⟩
    unfold party.Spared.put_showing_loop.body
    simp only [e, bind_tc_ok]
    rw [vec_len_val] at d1 d2
    refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
    rw [d1, o1, v1, flat_nats, List.append_assoc]; rfl

theorem show_spec (U : On X O grp g) (req : Slice U8) (x : party.Spared) (hx : Own g x.earlier.session.group (SparedGood g x)) :
    party.Spared.«show» x grp req ⦃ r => Replies id r ((sparedOf x).show O g (bytes req.val)) ⦄ := by
  unfold party.Spared.«show» Spared.show party.Spared.show_loop
  step with session_on U.group U.fit as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (sparedOf x).earlier.session.on g = _ from hr]; rfl)
  have hg := hx hr.2
  rw [show (sparedOf x).earlier.session.on g = _ from hr.1]
  simp only [branch_ok, bind_tc_ok, except_ok, numbers_bytes]
  step with rising_spec U.group as ⟨b, hb⟩
  split
  swap
  · exact (spec_ok _).2 (if_pos (.inl fun c => ‹¬ b = true› (hb.2 c)))
  have hR := hb.1 ‹_›
  step with inside_spec as ⟨b1, hb1⟩
  rw [deref_val] at hb1
  split
  swap
  · exact (spec_ok _).2 (if_pos (.inr fun c => ‹¬ b1 = true› (hb1.2 c)))
  have hS := hb1.1 ‹_›
  rw [if_neg (by rintro (c | c); exacts [c hR, c hS])]
  have l4 : req.val.length ≤ 128 := by simpa using (rising_length hR).trans U.group.setting.ok.2
  have room : x.shown_len grp req.len ⦃ _ => True ⦄ := by
    have w : 2 ^ 62 ≤ Usize.max := U.wide
    have hf : (shapeOf x.earlier.session.shape).Fits g := hg.1.1.1.2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, a, b, -⟩ := hf.sizes U.group.setting.ok
    have c : 32 + g.s.shareLen ≤ 2240 := by
      have := U.group.setting.ok.sizes.2.2.2.2.2.2.2.2.2.2.2.1; unfold Setting.shareLen; omega
    have d := Nat.mul_le_mul c b.le
    have e : (shapeOf x.earlier.session.shape).showingLen g ≤ 2 ^ 27 := by unfold Shape.showingLen; omega
    have := Nat.mul_le_mul e l4
    unfold party.Spared.shown_len
    apply spec_bind (showing_len_spec U.wide U.group hf)
    intro n hn
    exact spec_mono (Refine.RangeKeys.umul n _ (by simp only [Slice.len_val, Slice.length, hn]; omega)) fun _ _ => trivial
  apply spec_bind room
  intro _ _
  let F (l : ℕ) := let e := (sparedOf x).earlier; let k := e.held.sieves[l - 1]!; let high := e.held.high[l - 1]!
    leaves O g e.session.shape k high ++ (sparedOf x).sorted[l - 1]!.spare.flatMap (salted O g k high)
  apply spec_bind (index_loop _ (fun j (y : alloc.vec.Vec U8) => bytes y.val = ((List.range j).flatMap fun j => F (req.val[j]!).val) ∧
    y.val.length ≤ 2 ^ 28 * j) (fun y : alloc.vec.Vec U8 => bytes y.val = (nats req.val).flatMap F) _ _ _ (by simp) (by simp) ?_ ?_)
  · intro y hy
    apply spec_bind (ct.open_slice_spec _ _)
    intro _ _
    exact (spec_ok _).2 ⟨congrArg Except.ok hy.symm, trivial⟩
  · rintro j it it' y hj e ⟨d1, d2⟩
    have hj' : j.val < req.val.length := by simpa using hj
    have hm := nats_mem req.val hj'
    obtain ⟨i, ei, hi⟩ := less8 _ (hR.2 _ hm).1
    unfold party.Spared.show_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget req rfl hj', lift, ei]
    step with put_showing_spec U x hg i hi (hS hm) y (by omega) as ⟨y', y1, y2⟩
    exact ⟨_, rfl, by rw [flat_succ, y1, d1], by omega⟩
  · rintro it it' y e ⟨d1, d2⟩
    unfold party.Spared.show_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [d1, ← flat_nats]; simp⟩

end Refine.Freshet.Prepare.Decide
