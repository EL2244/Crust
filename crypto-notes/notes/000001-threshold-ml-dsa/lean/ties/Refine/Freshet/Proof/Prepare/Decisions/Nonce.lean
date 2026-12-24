import Refine.Freshet.Proof.Prepare.Decisions.Spares
import Refine.Nilas.Proof.Vector.Turns
/-! # Shares of nonces -/
noncomputable section
namespace Refine.Freshet.Prepare.Decide
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (Within modQ Words)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings vget sget vempty zref zmut znew vext aext dext
  vto vfrom vrange srange vpush vfill vmut flatMap_range_get nats_get fq_get fq_length fq_cut fq_drop fq_take q_val)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen lagrange points numbers blend addVals)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}

/-- A write to the n places of a slice from place a on. -/
theorem part_mut {T : Type} (s : Slice T) (a b : Usize) (n : ℕ) (h1 : b.val = a.val + n) (h2 : b.val ≤ s.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r back =>
      r.val = cut s.val a.val n ∧ ∀ t : Slice T, t.val.length = n → (back t).val = s.val.take a.val ++ t.val ++ s.val.drop (a.val + n) ⦄ := by
  step as ⟨r, back, e1, _, e3⟩
  refine ⟨by rw [e1, Refine.RangeKeys.slice_eq_cut, h1, Nat.add_sub_cancel_left], fun t ht => ?_⟩
  rw [e3, Slice.setSlice!_val, List.setSlice!, ht, min_eq_left (by omega), List.take_of_length_le ht.le]
theorem part_mut' {T : Type} (s : alloc.vec.Vec T) (a b : Usize) (n : ℕ) (h1 : b.val = a.val + n) (h2 : b.val ≤ s.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r back =>
      r.val = cut s.val a.val n ∧ ∀ t : Slice T, t.val.length = n → (back t).val = s.val.take a.val ++ t.val ++ s.val.drop (a.val + n) ⦄ := by
  unfold alloc.vec.Vec.index_mut
  apply spec_bind (part_mut s.slice a b n h1 h2)
  rintro ⟨r, back⟩ h
  exact (spec_ok _).2 h
/-- The values after b is added to the n places of s from place a on. -/
theorem added {s t b : List U32} {a n : ℕ} (hs : Red s) (ht : Red t) (hl : a + n ≤ s.length) (hb : n ≤ b.length)
    (e : fq t = addVals (fq (cut s a n)) (fq b)) (lt : t.length = n) :
    Red (s.take a ++ t ++ s.drop (a + n)) ∧ (s.take a ++ t ++ s.drop (a + n)).length = s.length ∧
      ∀ m, (fq (s.take a ++ t ++ s.drop (a + n)))[m]! = (fq s)[m]! + if a ≤ m ∧ m < a + n then (fq b)[m - a]! else 0 := by
  refine ⟨((hs.take _).append ht).append (hs.drop _), by simp; omega, fun m => ?_⟩
  have la : (s.take a).length = a := by simp; omega
  simp only [fq_get]
  by_cases c : m < a
  · rw [if_neg (by omega), add_zero, List.append_assoc]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (la.symm ▸ c), c]
  by_cases c' : m < a + n
  · have e' := congrArg (·[m - a]!) e
    simp only [addVals, fq_get] at e'
    rw [getElem!_pos (List.zipWith ..) _ (by simp; omega), List.getElem_zipWith, ← getElem!_pos (fq _), ← getElem!_pos (fq _), fq_get,
      fq_get, Refine.RangeKeys.cut_get _ _ _ _ (by omega), show a + (m - a) = m by omega] at e'
    rw [if_pos ⟨by omega, c'⟩, ← e']
    simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), la]
  · rw [if_neg (by omega), add_zero]
    simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop, List.length_append, la, lt, show a + n + (m - (a + n)) = m by omega]
theorem vecAt_drop (v : Vals) (a G : ℕ) : vecAt (v.drop a) 0 G = vecAt v a G := by
  funext k
  simp [vecAt, List.getElem!_eq_getElem?_getD]
theorem ofFn_vecAt {v : Vals} {G : ℕ} (h : v.length = 256 * G) : List.ofFn (vecAt v 0 G) = v :=
  List.ext_getElem (by simp; omega) fun i h1 h2 => by simp [vecAt, h2]

theorem add_turned_spec (sum share : Slice U32) (r : U16) {G : ℕ} (hG : G ≤ 3) (hs : Red sum.val) (hh : Red share.val)
    (ls : sum.val.length = 256 * G) (lh : 256 * G ≤ share.val.length) (hr : r.val < 512) : party.add_turned sum share r ⦃ y =>
      Red y.val ∧ y.val.length = 256 * G ∧
        vecAt (fq y.val) 0 G = vecAt (fq sum.val) 0 G + rot (r.val : ZMod 512) (vecAt (fq share.val) 0 G) ⦄ := by
  have big := usize_big
  unfold party.add_turned party.add_turned_loop
  step as ⟨n, hn⟩
  have en : n.val = G := by rw [hn]; simp [ls]
  let V := rot (r.val : ZMod 512) (vecAt (fq share.val) 0 G)
  let I (k : ℕ) (y : Slice U32 × Words) := Red y.1.val ∧ y.1.val.length = 256 * G ∧
    ∀ m : Fin (G * 256), (fq y.1.val)[m.val]! = (fq sum.val)[m.val]! + if m.val < 256 * k then V m else 0
  apply spec_bind (index_loop _ I (I G) _ _ _ (by simp) ⟨hs, ls, by simp⟩ ?_ ?_)
  · rintro ⟨y, p⟩ ⟨y1, y2, y3⟩
    simp only [uncurry_apply_pair]
    apply spec_bind (Refine.Nilas.array_zeroize_spec _ (h := ⟨fun _ => .ret trivial⟩) p)
    intro _ _
    refine (spec_ok _).2 ⟨y1, y2, funext fun m => ?_⟩
    have := y3 m
    rw [if_pos (by have := m.isLt; omega)] at this
    simpa [vecAt] using this
  · rintro k it it' ⟨y, p⟩ hk e ⟨y1, y2, y3⟩
    dsimp only at y1 y2 y3
    unfold party.add_turned_loop.body
    obtain ⟨i, ei, hi⟩ := Refine.RangeKeys.times 256#usize 256 k (by omega)
    obtain ⟨i1, ei1, hi1⟩ := Refine.RangeKeys.more k (by omega)
    obtain ⟨i2, ei2, hi2⟩ := Refine.RangeKeys.times 256#usize 256 i1 (by omega)
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, Array.to_slice_mut, ei, ei1, ei2]
    apply spec_bind (srange share i i2 256 (by omega) (by omega))
    rintro s1 ⟨e1, l1⟩
    apply spec_bind (copy_whole _ p s1 l1)
    intro s2 e2
    generalize p.from_slice s2 = p1 at *
    have w1 : Within q 1 [p1] := Refine.Flurry.within_one.2 fun j _ => by rw [e2, e1]; exact (hh.cut _ _).get j
    apply spec_bind (Refine.Nilas.rotate_spec p1 r w1 hr)
    rintro p2 ⟨w2, e3⟩
    have l2 : p2.val.length = 256 := p2.property
    have r2 : Red p2.val := Refine.RangeKeys.red_of_get fun j hj => Refine.Flurry.within_one.1 w2 j (by omega)
    apply spec_bind (part_mut y i i2 256 (by omega) (by omega))
    rintro ⟨s3, back⟩ ⟨e4, e5⟩
    simp only [uncurry_apply_pair] at e4 e5 ⊢
    step with Refine.RangeKeys.add_values_spec s3 p2.to_slice (e4 ▸ y1.cut _ _) (by rwa [to_slice_val]) (by
      rw [to_slice_val, e4]; simp) as ⟨s5, t1, t2, t3⟩
    have t4 : s5.val.length = 256 := by rw [t2, e4]; simp; omega
    rw [to_slice_val, e4] at t3
    obtain ⟨a1, a2, a3⟩ := added y1 t1 (by omega) l2.ge t3 t4
    refine ⟨_, rfl, ?_⟩
    simp only [I, e5 s5 t4]
    refine ⟨a1, a2.trans y2, fun m => ?_⟩
    rw [a3, y3, add_assoc]
    congr 1
    by_cases c : m.val < 256 * k.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), add_zero]
    rw [if_neg c, zero_add]
    by_cases c' : m.val < 256 * (k.val + 1)
    swap
    · rw [if_neg c', if_neg (by omega)]
    rw [if_pos c', if_pos (by omega)]
    have e6 : modQ 1 [p1] = Refine.Flurry.polyOf (vecAt (fq share.val) 0 G) ⟨k.val, by omega⟩ := by
      funext j
      have := j.isLt
      rw [Refine.Flurry.modQ_one, e2, e1, Refine.RangeKeys.cut_get _ _ _ _ (by omega), Refine.Flurry.polyOf, vecAt, fq_get]
      simp only [finProdFinEquiv_apply_val, Fin.coe_modNat]
      congr 3
      omega
    have e7 := congrFun e3 ⟨m.val - i.val, by omega⟩
    rw [e6, ← Refine.Flurry.polyOf_rot, Refine.Flurry.modQ_one, Refine.Flurry.polyOf] at e7
    rw [fq_get, e7]
    congr 1
    ext
    simp only [finProdFinEquiv_apply_val, Fin.coe_modNat]
    omega
  · rintro it it' ⟨y, p⟩ e hI
    unfold party.add_turned_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, en ▸ hI⟩

theorem zero_words (n : Usize) : alloc.vec.from_elem core.clone.CloneU32 0#u32 n ⦃ r =>
    Red r.val ∧ r.val.length = n.val ∧ ∀ m : ℕ, (fq r.val)[m]! = 0 ⦄ := by
  refine spec_mono (vfill _ _ n rfl) fun r hr => ⟨fun x hx => ?_, by simp [hr], fun m => ?_⟩
  · rw [hr] at hx; rw [List.eq_of_mem_replicate hx]; decide
  · rw [fq_get, hr]
    by_cases c : m < n.val <;> simp [c]

variable [X : Ext]
theorem nonce_share_spec (U : On X O grp g) (x : party.PlanEchoed) (hx : PlannedGood g x) (v : Usize)
    (hv : v.val < (shapeOf x.earlier.earlier.session.shape).nonces g x.plan.passing.val.length) : x.nonce grp v ⦃ r =>
      Red r.val ∧ r.val.length = g.s.width ∧ fq r.val = (plannedOf x).nonce O g v.val ⦄ := by
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨⟨⟨⟨g1, g2, g3, -, g4⟩, g5, -⟩, -, r2, -⟩, ⟨-, -, -, -, p1, -⟩, -⟩ := hx
  obtain ⟨-, s1, -, -, -, -, -, -, -, -, -, s2, -⟩ := U.group.setting.ok.sizes
  have hf := U.group.setting.f
  have hw : g.s.width = 256 * g.s.groups := rfl
  have fits : (shapeOf x.earlier.earlier.session.shape).Fits g := g1.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, z1, -⟩ := fits.sizes U.group.setting.ok
  obtain ⟨-, l2, -⟩ := held_lengths g2
  unfold party.PlanEchoed.nonce party.PlanEchoed.nonce_loop
  step as ⟨d, hd⟩
  step with width_spec U.group as ⟨wd, hwd⟩
  step with label_spins_spec U.runs U.wide x.digest v d (by omega) as ⟨sp, sp1, sp2⟩
  step with zero_words as ⟨z, z2, z3, z4⟩
  let F (j : ℕ) : Vec g.s.groups Fq := let e := place g (plannedOf x).earlier.sorted (plannedOf x).plan.passing v.val j
    rot (spin O (plannedOf x).digest v.val j) (vecAt (plannedOf x).earlier.earlier.held.high[e.1 - 1]! (g.s.width * e.2) g.s.groups)
  refine index_loop _ (fun k (y : alloc.vec.Vec U32) => Red y.val ∧ y.val.length = 256 * g.s.groups ∧
    vecAt (fq y.val) 0 g.s.groups = ∑ j ∈ Finset.range k, F j) _ _ _ _ (by simp) ⟨z2, by omega, funext fun m => by simp [vecAt, z4]⟩ ?_ ?_
  · rintro j it it' y hj e ⟨y1, y2, y3⟩
    unfold party.PlanEchoed.nonce_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, zref, alloc.vec.Vec.deref_mut, vget sp rfl (show j.val < _ by omega)]
    apply spec_bind (place_spec U.wide U.group fits x.earlier.sorted.deref x.plan.passing.deref v j
      (by rw [deref_val, deref_val]; exact ⟨g5.1, fun i hi => g5.2 i (p1 hi)⟩)
      (by rw [deref_val]; exact fun i hi => rising_sub g3 (p1 hi)) (by rwa [deref_val]) (by omega))
    rintro ⟨i, a⟩ ⟨e1, e2, -, e3⟩
    rw [deref_val] at e1 e2
    rw [deref_val] at e1
    obtain ⟨m1, m2⟩ := g3.2 _ (p1 e2)
    obtain ⟨i', ei, hi⟩ := less8 _ m1
    obtain ⟨-, lh⟩ := held_at g2 (g4 _ (p1 e2))
    have rh := red_get r2 (i.val - 1)
    have eF : F j.val = rot (((sp.val[j.val]!).val : ℕ) : ZMod 512)
        (vecAt (fq (x.earlier.earlier.held.high.val.val[i.val - 1]!).val) (g.s.width * a.val) g.s.groups) := by
      rw [(sp2 j.val (by omega)).2, ← rows_get]
      have : place g (plannedOf x).earlier.sorted (plannedOf x).plan.passing v.val j.val = (i.val, a.val) := e1.symm
      simp only [F, this]; rfl
    simp only [uncurry_apply_pair, ei, bind_tc_ok, vget x.earlier.earlier.held.high.val hi (by omega)]
    generalize x.earlier.earlier.held.high.val.val[i.val - 1]! = high at *
    have b1 : g.s.width * a.val + g.s.width ≤ high.val.length := by
      rw [lh, ← Nat.mul_succ]; exact (Nat.mul_le_mul_left _ e3).trans (Nat.le_add_right _ _)
    have b2 : high.val.length ≤ Usize.max := high.property
    step with Refine.RangeKeys.umul wd a (by rw [hwd]; omega) as ⟨o, ho⟩
    rw [hwd] at ho
    step with vfrom as ⟨s4, e4, l4⟩
    step with add_turned_spec y.slice s4 _ s2 y1 (e4 ▸ rh.drop _) y2 (by omega) (sp2 j.val (by omega)).1 as ⟨t, t1, t2, t3⟩
    refine ⟨_, rfl, t1, t2, ?_⟩
    rw [Finset.sum_range_succ, ← y3, eF, vec_mk_val, t3, e4, fq_drop, vecAt_drop, ho]; rfl
  · rintro it it' y e ⟨y1, y2, y3⟩
    unfold party.PlanEchoed.nonce_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, y1, y2, ?_⟩
    rw [← ofFn_vecAt (v := fq y.val) (by rw [fq_length, y2]), y3, hd, hf]; rfl

end Refine.Freshet.Prepare.Decide
