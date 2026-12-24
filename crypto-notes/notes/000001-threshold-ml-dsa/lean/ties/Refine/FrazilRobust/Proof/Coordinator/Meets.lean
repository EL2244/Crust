import Refine.FrazilRobust.Proof.Coordinator.Decoded
import Refine.SeedEngine.Proof.Fq.Ring
/-! # The test of points against true sums -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

open Refine.SeedEngineFirm (ArePoints)
variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem sum_mapIdx {α R : Type} [Inhabited α] [AddCommMonoid R] (l : List α) (f : ℕ → α → R) :
    (l.mapIdx f).sum = ∑ i ∈ Finset.range l.length, f i l[i]! := by
  rw [Finset.sum_range_list]
  congr 1
  exact List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]
theorem gap_spec (G : Ground g t) (j : Usize) (hj : j.val < 32) (s w : Slice seed_engine.fq.F) (b : Slice U32) (hs : RedF s.val) (hw : RedF w.val)
    (ls : s.val.length = lanes g.profile) (lb : b.val.length ≤ w.val.length) (hb : Red b.val) :
    coordinator.after.gap g.profile j s (w, b) ⦃ x => IsF x (((elsF s.val).mapIdx fun k x => x * inF (laneWeight g.profile k j.val)).sum -
      dot (elsF w.val) ((nats b.val).map fun (x : ℕ) => (x : F))) ⦄ := by
  unfold coordinator.after.gap coordinator.after.gap_loop0 coordinator.after.gap_loop1
  simp only [uncurry_apply_pair]
  step with Frazil.Proof.lanes_on G.served.toTabled as ⟨κ, hκ⟩
  rw [sum_mapIdx, SeedEngine.Proof.Residue.dot_eq (n := b.val.length) _ _ (by simp [elsF]; omega), show (elsF s.val).length = κ.val by simp [elsF]; omega]
  refine spec_bind (index_loop _ (fun k x => IsF x (∑ i ∈ Finset.range k, (elsF s.val)[i]! * inF (laneWeight g.profile i j.val)))
    (fun x => IsF x (∑ i ∈ Finset.range κ.val, (elsF s.val)[i]! * inF (laneWeight g.profile i j.val))) _ _ _ (by simp)
    (by simpa using SeedEngine.Proof.isF_zero) ?_ fun it it' x e h => ?_) fun x hx => ?_
  · rintro i it it' x hi e h
    simp only [coordinator.after.gap_loop0.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    step with Frazil.Proof.lane_weight_on _ i j G.served (by omega) hj as ⟨u, u1⟩
    step with SeedEngine.Proof.scaleF_spec f u (hf ▸ hs _ (List.getElem_mem _)) u1.1 as ⟨y, y1⟩
    step with SeedEngine.Proof.plusF_spec x y h.1 y1.1 as ⟨z, z1⟩
    exact ⟨_, rfl, z1.1, by rw [z1.2, h.2, y1.2, u1.2, Finset.sum_range_succ, hf, map_at! (f := elF) rfl]; rfl⟩
  · simp only [coordinator.after.gap_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
  generalize (∑ i ∈ Finset.range κ.val, _ : F) = A at hx ⊢
  refine index_loop _ (fun k x => IsF x (A - ∑ i ∈ Finset.range k, (elsF w.val)[i]! * ((nats b.val).map fun (x : ℕ) => (x : F))[i]!)) _ _ _ _ (by simp)
    (by simpa using hx) ?_ fun it it' x e h => ?_
  · rintro i it it' x hi e h
    have hi' : i.val < b.val.length := by simpa using hi
    simp only [coordinator.after.gap_loop1.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    step as ⟨u, hu⟩
    step with SeedEngine.Proof.scaleF_spec f u (hf ▸ hw _ (List.getElem_mem _)) (hu ▸ hb _ (List.getElem_mem _)) as ⟨y, y1⟩
    step with SeedEngine.Proof.minusF_spec x y h.1 y1.1 as ⟨z, z1⟩
    refine ⟨_, rfl, z1.1, ?_⟩
    rw [z1.2, h.2, y1.2, Finset.sum_range_succ, hf, map_at! (f := elF) rfl, sub_sub, hu]
    simp [nats, hi', res, inF, elsF]
  · simp only [coordinator.after.gap_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩
omit X in
theorem sums_eq (a b : alloc.vec.Vec seed_engine.fq.F) (ha : RedF a.val) (hb : RedF b.val) :
    alloc.vec.partial_eq.PartialEqVec.eq seed_engine.fq.F.Insts.CoreCmpPartialEqF a b ⦃ r => (r = true ↔ elsF a.val = elsF b.val) ⦄ := by
  have one (x y) : seed_engine.fq.F.Insts.CoreCmpPartialEqF.eq x y = ok (decide (x = y)) := by
    obtain ⟨r, e, k⟩ := spec_imp_exists (SeedEngine.Proof.Residue.eqF_spec x y)
    rw [e, Bool.eq_iff_iff.2 (k.trans decide_eq_true_iff.symm)]
  have key : ∀ u v : List seed_engine.fq.F, u.length = v.length → (u.zip v).allM (m := Result)
      (fun x => match x with | (x0, x1) => seed_engine.fq.F.Insts.CoreCmpPartialEqF.eq x0 x1) = ok (decide (u = v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [List.allM, pure]
    | cons x u ih =>
      rintro (_ | ⟨y, v⟩) h
      · simp at h
      · have := ih v (by simpa using h)
        by_cases c : x = y <;> simp_all [List.allM, pure]
  have inj : elsF a.val = elsF b.val ↔ a.val = b.val := ⟨fun e => by rw [← map_asF ha, e, map_asF hb], fun e => by rw [e]⟩
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · rename_i h; rw [key _ _ h, spec_ok, inj]; simp
  · rename_i h; rw [spec_ok, inj]; exact ⟨nofun, fun c => absurd (congrArg List.length c) h⟩
omit X in
/-- What holder j has sent meets its sums. -/
def Meeting (p : Profile) (c : Course) (z : Summing) (χ : List F) (j : ℕ) : Prop :=
  if z.places = [] then (z.sums[j]!.mapIdx fun s x => x * inF (laneWeight p s j)).sum =
    dot χ (c.voices[rankIn c.tale.signers j]!.bundles.map fun (x : ℕ) => (x : F)) else laneSums p χ z.places[j]! = z.sums[j]!
omit X in
theorem summing_fields {z : coordinator.after.Sums} {y} (h : IsSumming z y) : bytes z.late.val = y.v ∧ z.sums.val.map (elsF ·.val) = y.sums ∧
    z.places.val.map (nats ·.val) = y.places ∧ blamed z.blame = y.blame := by rw [h.2]; exact ⟨rfl, rfl, rfl, rfl⟩
omit X in
theorem summing_blame {z : coordinator.after.Sums} {y} (h : IsSumming z y) (b : Blame) : IsSumming { z with blame := b } { y with blame := blamed b } :=
  ⟨h.1, by rw [h.2]⟩
theorem meets_spec (G : Ground g t) (hr : IsCourse r c) (hc : HasPassed g c) (z : coordinator.after.Sums) {y} (hz : IsSumming z y) {U} (hy : FitSumming g y U)
    (hU : U &&& c.tale.signers = U) (w : Slice seed_engine.fq.F) (hw : RedF w.val) (lw : w.val.length = bundles g.profile) (j : Usize)
    (m : j.val ∈ rising U) (hs : y.sums[j.val]!.length = lanes g.profile) :
    coordinator.after.Sums.meets z g r w j ⦃ b => (b = true ↔ Meeting g.profile c y (elsF w.val) j.val) ⦄ := by
  unfold coordinator.after.Sums.meets Meeting
  obtain ⟨-, e2, e3, -⟩ := summing_fields hz
  have Q := hr.reads
  have ms := signer_of hU m
  have jn := rising_lt (lt_of_sub hU hc.1.1.signers_lt) m
  have l2 : z.sums.val.length = g.profile.n.val := by rw [← hy.2.1, ← e2, List.length_map]
  have a2 := map_at! e2 j.val (by omega)
  have r2 := hz.1 _ (List.getElem_mem (show j.val < z.sums.val.length by omega))
  step as ⟨b, hb⟩
  have em : b = true ↔ y.places = [] := by simp [hb, ← e3]
  split
  · rw [if_pos (em.1 ‹_›)]
    step with rank_spec r.story.signers j (Q.signers ▸ ms) as ⟨i, hi⟩
    rw [Q.signers] at hi
    have lt := hc.1.rank_lt ms
    have lv := Q.voices.length_eq
    step as ⟨s, hs'⟩
    have a := voice_bundles (rel_at Q.voices i.val (by omega))
    rw [← hs', hi] at a
    have k := (hc.2.2.2 _ (mem_getElem! lt)).2
    rw [← a] at k
    step as ⟨v, hv⟩
    rw [← hv] at a2 r2
    step with gap_spec G j (mem_rising.1 m).1 v.deref w s.bundles.deref (by rwa [deref_val]) hw (by rw [deref_val, ← hs, ← a2]; simp [elsF])
      (by rw [deref_val, lw, ← nats_length]; exact k.elim (fun c => by simp [c]) fun c => c.1.le)
      (fun x hx => k.elim (fun c => by simp_all [nats, deref_val]) fun c => c.2 _ (List.mem_map_of_mem (deref_val s.bundles ▸ hx))) as ⟨f, f1⟩
    refine spec_mono (SeedEngine.Proof.Residue.eqF_spec _ _) fun x hx => ?_
    rw [hx, ← a, ← a2, ← deref_val v, ← deref_val s.bundles]
    refine .trans ?_ sub_eq_zero
    rw [← f1.2, ← SeedEngine.Proof.isF_zero.2]
    exact ⟨congrArg _, SeedEngine.Proof.Rings.elF_inj f1.1 SeedEngine.Proof.isF_zero.1⟩
  · have ne := mt em.2 ‹_›
    rw [if_neg ne]
    obtain ⟨l3, k3⟩ := hy.2.2.2.resolve_left ne
    have l3' : z.places.val.length = g.profile.n.val := by rw [← l3, ← e3, List.length_map]
    have a3 := map_at! e3 j.val (by omega)
    step as ⟨v, hv⟩
    rw [← hv] at a3
    have k := k3 _ m
    rw [← a3] at k
    step with ((opens_holds G.words).2.2.2.2 g G.robust).2 w v.deref hw lw
      (by rw [deref_val]; exact ⟨by simpa using k.1, fun x hx => k.2 _ (List.mem_map_of_mem hx)⟩) as ⟨u, u1, u2⟩
    step as ⟨v2, hv2⟩
    refine spec_mono (sums_eq u v2 u2 (hv2 ▸ r2)) fun x hx => ?_
    rw [hx, u1, deref_val, a3, hv2, a2]
/-- Those that miss are named, and the points of the others are kept. -/
theorem test_spec (G : Ground g t) (hr : IsCourse r c) (hc : HasPassed g c) (z : coordinator.after.Sums) {y} (hz : IsSumming z y) {U} (hy : FitSumming g y U)
    (hU : U &&& c.tale.signers = U) (w : Slice seed_engine.fq.F) (hw : RedF w.val) (lw : w.val.length = bundles g.profile) (all : Slice Usize)
    (hall : nats all.val = rising U) (hs : ∀ j ∈ rising U, y.sums[j]!.length = lanes g.profile) :
    coordinator.after.Sums.test z g r w all ⦃ d z' => let b : Blamed := ⟨y.blame.named ||| those (rising U) (¬ Meeting g.profile c y (elsF w.val) ·), y.blame.late⟩
      blamed z'.blame = b ∧ (y.places ≠ [] → ArePoints t .Residue 1280 (U.ldiff b.any) d.val (residuesBy (y.places[·]!))) ⦄ := by
  unfold coordinator.after.Sums.test coordinator.after.Sums.test_loop
  have M := G.max
  obtain ⟨-, -, e3, e4⟩ := summing_fields hz
  have Un := lt_of_sub hU hc.1.1.signers_lt
  have l32 := rising_le U
  generalize hb : (fun j => ¬ Meeting g.profile c y (elsF w.val) j) = bad
  refine over_loop (rising U) _ (fun k (x : coordinator.after.Sums × alloc.vec.Vec seed_engine.store.Data) => x.1 = { z with blame := x.1.blame } ∧
    blamed x.1.blame = ⟨y.blame.named ||| those k bad, y.blame.late⟩ ∧ x.2.val.length ≤ k.length ∧ (y.places ≠ [] →
      List.Forall₂ (fun a l => SeedEngine.Batch.IsVec (degreeOf t) (degreeOf t) .Residue 1280 a (residuesBy (y.places[·]!) l) ∧
        (residuesBy (y.places[·]!) l).There) x.2.val (k.filter fun j => ¬ y.blame.any.testBit j ∧ ¬ bad j)))
    _ _ _ (by simp [← hall]) ⟨rfl, by simp [e4], by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, d⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have li : i.val < all.val.length := by rwa [← hall, nats_length] at hi
    have lk := List.length_take_le' i.val (rising U)
    simp only [coordinator.after.Sums.test_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    obtain ⟨_, e1, jn, j32, m⟩ := member_at hall Un i.val li
    rw [← hj] at e1 jn j32 m
    rw [← e1]
    have hx : IsSumming x { y with blame := blamed x.blame } := h1 ▸ summing_blame hz _
    step with meets_spec G hr hc x hx (U := U) ⟨hy.1, hy.2.1, by
      rw [h2]; exact any_lt.2 ⟨or_lt_iff.2 ⟨(any_lt.1 hy.2.2.1).1, those_lt fun j m => rising_lt Un (List.mem_of_mem_take m)⟩, (any_lt.1 hy.2.2.1).2⟩,
      hy.2.2.2⟩ hU w hw lw j m (hs _ m) as ⟨good, hgood⟩
    replace hgood : good = true ↔ ¬ bad j.val := by rw [hgood, ← hb, not_not]; rfl
    simp only [Std.lift, bind_tc_ok]
    step with flag_spec _ j j32 as ⟨f, hf⟩
    step with any_spec as ⟨n, hn⟩
    have new : j.val ∉ (rising U).take i.val := fun c => by
      have := (take_step _ hi ▸ (rising_nodup U).sublist (List.take_sublist (i.val + 1) _))
      rw [← e1] at this
      exact List.disjoint_of_nodup_append this c (by simp)
    have b2 : blamed { x.blame with named := x.blame.named ||| f } = ⟨y.blame.named ||| those ((rising U).take i.val ++ [j.val]) bad, y.blame.late⟩ := by
      simp only [blamed, Blamed.mk.injEq] at h2 ⊢
      rw [UScalar.val_or, h2.1, hf, those_concat, Nat.lor_assoc, h2.2]
      by_cases c : bad j.val
      · rw [if_pos c, if_pos (by simpa [hgood] using c)]; exact ⟨rfl, rfl⟩
      · rw [if_neg c, if_neg (by simpa [hgood] using c)]; exact ⟨rfl, rfl⟩
    step with has_spec n j j32 as ⟨n1, _, hn1⟩
    have bit : (n1 &&& 1#u32) = 0#u32 ↔ ¬ y.blame.any.testBit j.val ∧ ¬ bad j.val := by
      rw [hn1, hn, b2]
      simp only [Blamed.any, Nat.testBit_or, Bool.or_eq_true]
      rw [testBit_those]; simp; tauto
    have pl : x.places = z.places := by rw [h1]
    split
    · have k := bit.1 ‹_›
      step as ⟨b, hb'⟩
      have em : b = true ↔ y.places = [] := by simp [hb', ← e3, pl]
      split
      · exact (spec_ok _).2 ⟨_, rfl, by rw [h1], b2, by simp at h3 ⊢; omega, fun c => absurd (em.1 ‹_›) c⟩
      obtain ⟨l3, k3⟩ := hy.2.2.2.resolve_left (mt em.2 ‹_›)
      have l3' : x.places.val.length = g.profile.n.val := by rw [pl, ← l3, ← e3, List.length_map]
      step as ⟨v, hv⟩
      rw [clone_vec _ (fun _ => rfl), bind_tc_ok]
      step as ⟨d1, hd1⟩
      refine ⟨_, rfl, by rw [h1], b2, by simp [hd1] at h3 ⊢; omega, fun c => ?_⟩
      rw [List.filter_append, List.filter_singleton, decide_eq_true k, hd1]
      exact List.rel_append (h4 c) (.cons (point_of (hv ▸ map_at! (pl ▸ e3) j.val (by omega)) (k3 _ m)) .nil)
    · refine (spec_ok _).2 ⟨_, rfl, by rw [h1], b2, by simp at h3 ⊢; omega, fun c => ?_⟩
      rw [List.filter_append, List.filter_singleton, decide_eq_false (mt bit.2 ‹_›)]
      simpa using h4 c
  · rintro it it' ⟨x, d⟩ e ⟨h1, h2, h3, h4⟩
    simp only [coordinator.after.Sums.test_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, h2, fun c => ?_⟩
    refine (congrArg (List.Forall₂ _ d.val) (show rising _ = _ from ?_)).mpr (h4 c)
    refine sorted_ext (rising_sorted _) ((rising_sorted U).filter _) fun j => ?_
    simp only [mem_rising, Nat.testBit_ldiff, Blamed.any, Nat.testBit_or, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_true_eq, Bool.or_eq_true, ← Bool.not_eq_true]
    rw [testBit_those, mem_rising]; tauto

end Refine.FrazilRobust.Proof.Bureau
