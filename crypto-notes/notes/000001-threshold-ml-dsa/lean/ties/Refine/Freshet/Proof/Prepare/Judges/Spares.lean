import Refine.Freshet.Proof.Prepare.Judges.Settle
/-! # The spares of one dealer, formed again -/
noncomputable section
namespace Refine.Freshet.Prepare.Judges
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ Words WordsK bodyBytes byteList branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Moves A64 Strings vget sget vpush vfill vrange srange vfrom vto vmut umul uadd
  less more times nats_get rowsOf_get fq_get fq_cut fq_drop bytes_cut take_succ! get_mem set_get! small_cast8 yes no one_yes one_no
  upto_succ upto_get upto_ext owned_get list_ext! range_map_get aext dext cut_length)
open Refine.RangeKeys.Spec (Vals cut seedBytes shuffled robust bodyOf)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}

/-- Rows whose first k pieces of width w are written, out of n. -/
def filled (P : ℕ → ℕ → Vals) (w n s k : ℕ) : List Vals :=
  (List.range s).map fun u => (List.range k).flatMap (P · u) ++ List.replicate (w * (n - k)) 0
theorem pieces_length {P : ℕ → Vals} {w : ℕ} (h : ∀ y, (P y).length = w) (k : ℕ) : ((List.range k).flatMap P).length = w * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, h, Nat.mul_succ]
theorem filled_step {P : ℕ → ℕ → Vals} {w n s k : ℕ} (h : ∀ y u, (P y u).length = w) (hk : k < n) :
    (∀ r ∈ filled P w n s k, cut r (w * k) w = .replicate w 0) ∧
      (filled P w n s k).mapIdx (fun u r => r.take (w * k) ++ P k u ++ r.drop (w * k + w)) = filled P w n s (k + 1) := by
  have e : w * (n - k) = w + w * (n - (k + 1)) := by rw [show n - k = n - (k + 1) + 1 by omega, Nat.mul_succ, Nat.add_comm]
  refine ⟨fun r hr => ?_, List.ext_getElem (by simp [filled]) fun u _ _ => ?_⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hr
    rw [cut, List.drop_left' (pieces_length (h · u) k), e, List.take_replicate, min_eq_left (Nat.le_add_right ..)]
  · simp only [filled, List.getElem_mapIdx, List.getElem_map, List.getElem_range]
    rw [List.take_left' (pieces_length (h · u) k), ← List.drop_drop, List.drop_left' (pieces_length (h · u) k), e, List.drop_replicate,
      Nat.add_sub_cancel_left, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem filled_ends (P : ℕ → ℕ → Vals) (w n s : ℕ) : filled P w n s 0 = .replicate s (.replicate (w * n) 0) ∧
    filled P w n s n = (List.range s).map fun u => (List.range n).flatMap (P · u) := by simp [filled]
/-- A spare key lot stands before the spare nonce lots. -/
theorem key_place {t : Sorted} (h : t.Ok g sh) {y : ℕ} (hy : y < t.spare.length) (c : t.spare[y]! < sh.keyLots) :
    y < sh.keys * sh.spareKeys := not_le.1 fun c' => by
  have m := get_mem (l := t.spare.drop (sh.keys * sh.spareKeys)) (j := y - sh.keys * sh.spareKeys) (by rw [List.length_drop]; omega)
  rw [Refine.RangeKeys.drop_get!, Nat.add_sub_cancel' c'] at m
  exact absurd (h.2.2.2.2.2 _ (List.mem_append_left _ m)).1 (not_le.2 c)

variable (O g) in
/-- Spare y of the dealer at place j, from its opened seed. -/
def lotAt (x : Judging) (j y : ℕ) : Lot :=
  let c := x.counted; let i := c.dealers[j]!
  form O g c.dealt.shape c.dealt.sid i c.sorted[i - 1]!.spare[y]! (seedBytes (cut x.seeds (c.dealt.shape.opened * j + 17 * y) 17))
variable (O g) in
/-- The dealer showed what the seed of spare y gives. -/
def Same (x : Judging) (j y : ℕ) : Prop :=
  let c := x.counted; let i := c.dealers[j]!; let spare := c.sorted[i - 1]!.spare
  (lotAt O g x j y).body = c.body g i spare[y]! ∧ (spare[y]! < c.dealt.shape.keyLots →
    cut (c.digests g i) (64 * spare[y]!) 64 = (lotAt O g x j y).digest ∧
      (lotAt O g x j y).vals = cut x.seeds (c.dealt.shape.opened * j + 17 * (spare.length + y)) 17)

theorem formed_spec [X : Ext] (U : At X O grp g) (x : coordinator.Judging) (hx : JudgingGood g x) (j : Usize) (i : U8)
    (spare : alloc.vec.Vec Usize) (rows : alloc.vec.Vec (alloc.vec.Vec U32)) (hj : j.val < x.counted.dealers.val.length)
    (hi : (judgingOf x).counted.dealers[j.val]! = i.val) (hs : (judgingOf x).counted.sorted[i.val - 1]!.spare = nats spare.val)
    (r1 : AllRed rows.val) (r2 : rowsOf rows.val = .replicate g.s.slots (.replicate (g.s.width * spare.val.length) 0)) :
    coordinator.Judging.examine_loop0 ⟨0#usize, spare.len⟩ x.seeds grp.setting.n grp.setting.f grp.setting.t grp.setting.slots
      grp.setting.degree grp.setting.groups grp.setting.bits grp.setting.span grp.setting.nonce_second grp.setting.inverses grp.members
      grp.basis j x.counted.dealt.shape x.counted.dealt.sid x.counted.dealt.lives x.counted.dealt.keys x.counted.dealt.fronts
      x.counted.dealt.backs x.counted.dealt.out x.counted.dealt.named x.counted.dealers x.counted.deal x.counted.sorted i x.counted.dealt.shape spare rows
      true (alloc.vec.Vec.new U8) ⦃ rows' b ops => AllRed rows'.val ∧
        rowsOf rows'.val = (List.range g.s.slots).map (fun u => (List.range spare.val.length).flatMap fun y =>
          (lotAt O g (judgingOf x) j.val y).atSlot g.s u) ∧ (b = true ↔ ∀ y < spare.val.length, Same O g (judgingOf x) j.val y) ∧
        bytes ops.val = (List.range spare.val.length).flatMap fun y =>
          if (nats spare.val)[y]! < (shapeOf x.counted.dealt.shape).keyLots then [] else (lotAt O g (judgingOf x) j.val y).op ⦄ := by
  have ok := U.group.setting.ok
  have n2 := ok.2
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨⟨hc, ls, -⟩, rs, -⟩ := hx
  replace hc : (countedOf x.counted).Ok g := hc
  have hf : (shapeOf x.counted.dealt.shape).Fits g := hc.1.1
  have ld := (rising_sizes (show g.s.Rising (nats x.counted.dealers.val) from hc.2.1)).2
  rw [nats_length] at ld
  replace ls : x.seeds.val.length = (shapeOf x.counted.dealt.shape).opened * x.counted.dealers.val.length := by
    simpa [judgingOf, countedOf, checkingOf] using ls
  have mi : i.val ∈ nats x.counted.dealers.val := hi ▸ get_mem (l := nats x.counted.dealers.val) (by rwa [nats_length])
  have ot : (judgingOf x).counted.sorted[i.val - 1]!.Ok g (shapeOf x.counted.dealt.shape) := hc.2.2.2.2.2 _ mi
  have sl := spare_lt ot
  have o2 := ot.2.1
  have o6 := fun y => key_place ot (y := y)
  rw [hs] at o2 o6 sl
  rw [nats_length] at o2 o6
  obtain ⟨p1, p2⟩ := opened_le hf ok
  have b0 := Nat.mul_le_mul p2 (ld.trans n2)
  have b1 := Nat.mul_le_mul_left (shapeOf x.counted.dealt.shape).opened (show j.val + 1 ≤ _ from hj)
  rw [Nat.mul_succ] at b1
  obtain ⟨-, -, -, -, -, -, -, k1, -, -, -, k2, -⟩ := hf.sizes ok
  have wd := (Group.sizes ok).2.2.2.2
  let P (y u : ℕ) := (lotAt O g (judgingOf x) j.val y).atSlot g.s u
  have lP : ∀ y u, (P y u).length = g.s.width := fun y u => (List.length_map _).trans List.length_range
  let I (k : ℕ) (s : alloc.vec.Vec (alloc.vec.Vec U32) × Bool × alloc.vec.Vec U8) : Prop :=
    AllRed s.1.val ∧ rowsOf s.1.val = filled P g.s.width spare.val.length g.s.slots k ∧
      (s.2.1 = true ↔ ∀ y < k, Same O g (judgingOf x) j.val y) ∧ bytes s.2.2.val = ((List.range k).flatMap fun y =>
        if (nats spare.val)[y]! < (shapeOf x.counted.dealt.shape).keyLots then [] else (lotAt O g (judgingOf x) j.val y).op) ∧
      s.2.2.val.length ≤ 48 * k
  unfold coordinator.Judging.examine_loop0
  refine index_loop _ I _ 0#usize spare.len _ (by simp) ⟨r1, r2.trans (filled_ends ..).1.symm, by simp, rfl, by simp⟩ ?_ ?_
  · rintro y it it' ⟨rw, b, ops⟩ hy e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have hy' : y.val < spare.val.length := by simpa using hy
    have ea := nats_get spare.val y.val
    have la := sl _ (get_mem (by rwa [nats_length] : y.val < (nats spare.val).length))
    obtain ⟨f1, f2⟩ := filled_step (s := g.s.slots) lP hy'
    obtain ⟨i11, e11, h11⟩ := times shape.SEED 17 y (by omega) seed_val
    have b2 := Nat.mul_le_mul wd (show y.val ≤ 2 ^ 15 by omega)
    unfold coordinator.Judging.examine_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, vget spare rfl hy', alloc.vec.Vec.deref_mut, e11]
    generalize spare.val[y.val]! = a at ea
    rw [ea] at la
    apply spec_bind (opened_spec U.wide U.group hf)
    intro i9 h9
    apply spec_bind (umul i9 j (by rw [h9]; omega))
    intro i10 h10
    rw [h9] at h10
    apply spec_bind (uadd i10 i11 (by omega))
    intro i12 h12
    apply spec_bind (Refine.RangeKeys.seed_bytes_spec _ i12 (by rwa [deref_val]) (by rw [deref_val]; omega))
    intro sd hsd
    rw [deref_val, h12, h10, h11] at hsd
    apply spec_bind (width_spec U.group)
    intro i13 h13
    apply spec_bind (umul i13 y (by rw [h13]; omega))
    intro i14 h14
    rw [h13] at h14
    apply spec_bind (form_spec U hf _ i a _ rw.slice i14 (by rw [Short, Refine.RangeKeys.alen]; decide) h1
      (show rw.val.length = _ by simpa [filled] using congrArg List.length h2) (by rw [h14]; exact h2 ▸ f1))
    rintro ⟨fm, s3⟩ hfm
    have el : form O g (shapeOf x.counted.dealt.shape) (bytes x.counted.dealt.sid.val) i.val a.val (bytes sd.to_slice.val) =
        lotAt O g (judgingOf x) j.val y.val := by
      rw [to_slice_val, hsd, lotAt, hi, hs, ea]; rfl
    rw [el] at hfm
    obtain ⟨g1, g2, g3, g4, g5, g6, -, g8, g9⟩ := hfm
    replace g9 : rowsOf s3.val = filled P g.s.width spare.val.length g.s.slots (y.val + 1) := by
      rw [g9, h14, ← f2, ← h2]; rfl
    simp only [uncurry_apply_pair]
    refine spec_bind (Pₘ := fun z : alloc.vec.Vec (alloc.vec.Vec U32) × lot.Formed × Bool => z.1 = ⟨s3⟩ ∧ z.2.1 = fm ∧
      (z.2.2 = true ↔ b = true ∧ (lotAt O g (judgingOf x) j.val y.val).body = (countedOf x.counted).body g i.val a.val)) ?_ ?_
    · split
      · apply spec_bind (body_spec U.wide U.group hc i a mi la)
        rintro bd ⟨hb, -⟩
        apply spec_bind (Refine.RangeKeys.equal_spec U.runs.range _ bd)
        intro z hz
        exact (spec_ok _).2 ⟨rfl, rfl, by rw [hz, deref_val, g1, hb, and_iff_right ‹_›]⟩
      · exact (spec_ok _).2 ⟨rfl, rfl, nofun, fun c => absurd c.1 ‹_›⟩
    rintro ⟨_, _, z⟩ ⟨rfl, rfl, hz⟩
    dsimp only at hz
    have all : (∀ u < y.val + 1, Same O g (judgingOf x) j.val u) ↔ b = true ∧ Same O g (judgingOf x) j.val y.val := by
      rw [Nat.forall_lt_succ_right, h3]
    have sm : Same O g (judgingOf x) j.val y.val ↔ (lotAt O g (judgingOf x) j.val y.val).body = (countedOf x.counted).body g i.val a.val ∧
        (a.val < (shapeOf x.counted.dealt.shape).keyLots →
          cut ((countedOf x.counted).digests g i.val) (64 * a.val) 64 = (lotAt O g (judgingOf x) j.val y.val).digest ∧
          (lotAt O g (judgingOf x) j.val y.val).vals =
            cut (fq x.seeds.val) ((shapeOf x.counted.dealt.shape).opened * j.val + 17 * (spare.val.length + y.val)) 17) := by
      rw [Same, hi, hs, ea, nats_length]; rfl
    rw [sm, ← and_assoc, ← hz] at all
    have fin (t : Bool) (o : alloc.vec.Vec U8) (ht : t = true ↔ ∀ u < y.val + 1, Same O g (judgingOf x) j.val u)
        (h : bytes o.val = bytes ops.val ++ if a.val < (shapeOf x.counted.dealt.shape).keyLots then [] else
          (lotAt O g (judgingOf x) j.val y.val).op) (l : o.val.length ≤ 48 * (y.val + 1)) : I (y.val + 1) (⟨s3⟩, t, o) :=
      ⟨g8, g9, ht, by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ea, ← h4, h], l⟩
    simp only [uncurry_apply_pair]
    apply spec_bind (key_lots_spec U.wide U.group hf)
    intro i15 h15
    split
    swap
    · have c : ¬ a.val < (shapeOf x.counted.dealt.shape).keyLots := by scalar_tac
      apply spec_bind (aext 48 ops _ (by omega))
      rintro o1 ⟨c1, n1⟩
      exact (spec_ok _).2 ⟨_, rfl, fin _ _ (by rw [all]; simp [c]) (by rw [if_neg c, c1, g3]) (by omega)⟩
    have c : a.val < (shapeOf x.counted.dealt.shape).keyLots := by scalar_tac
    have low := o6 _ hy' (ea ▸ c)
    have eo : (shapeOf x.counted.dealt.shape).opened = 17 * (spare.val.length +
        (shapeOf x.counted.dealt.shape).keys * (shapeOf x.counted.dealt.shape).spareKeys) := by rw [o2]; rfl
    apply spec_bind (opened_spec U.wide U.group hf)
    intro i16 h16
    apply spec_bind (umul i16 j (by rw [h16]; omega))
    intro i17 h17
    rw [h16] at h17
    apply spec_bind (uadd _ y (by rw [vec_len_val]; omega))
    intro i19 h19
    rw [vec_len_val] at h19
    obtain ⟨i20, e20, h20⟩ := times shape.SEED 17 i19 (by omega) seed_val
    rw [e20, bind_tc_ok]
    apply spec_bind (uadd i17 i20 (by omega))
    intro i21 h21
    apply spec_bind (vfrom x.seeds i21 (by omega))
    rintro dl ⟨d1, d2⟩
    rw [imp_iff_right c] at all
    have done (t : Bool) (ht : t = true ↔ ∀ u < y.val + 1, Same O g (judgingOf x) j.val u) :=
      fin t ops ht (by rw [if_pos c, List.append_nil]) (by omega)
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, done false ⟨nofun, fun c => absurd (all.1 c).1 ‹_›⟩⟩
    apply spec_bind (digests_spec U.wide U.group hc i mi)
    rintro ds ⟨hd, ld'⟩
    replace ld' : ds.val.length = 64 * (shapeOf x.counted.dealt.shape).keyLots := ld'
    obtain ⟨i22, e22, h22⟩ := times 64#usize 64 a (by omega)
    rw [e22, bind_tc_ok]
    apply spec_bind (Refine.RangeKeys.digest_at_spec ds i22 _ (by omega))
    intro t ht
    rw [hd, h22, g2] at ht
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, done false ⟨nofun, fun c => absurd (ht.2 (all.1 c).2.1) ‹_›⟩⟩
    apply spec_bind (same_spec _ dl (by rwa [deref_val]) (d1 ▸ rs.drop _) (by rw [deref_val, g5]; omega))
    intro u hu
    rw [deref_val, g5, g6, d1, fq_drop, h21, h17, h20, h19] at hu
    exact (spec_ok _).2 ⟨_, rfl, done u (hu.trans ⟨fun c => all.2 ⟨‹_›, ht.1 ‹_›, c⟩, fun c => (all.1 c).2.2⟩)⟩
  · rintro it it' ⟨rw, b, ops⟩ e ⟨h1, h2, h3, h4, -⟩
    unfold coordinator.Judging.examine_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2.trans (filled_ends ..).2, h3, h4⟩

end Refine.Freshet.Prepare.Judges
