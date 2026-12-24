import Refine.FrazilRobust.Proof.Coordinator.Course
import Refine.Frazil.Proof.Coordinator.Sums
/-! # The values from the points of a pass -/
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

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

theorem add_point_spec (G : Ground g t) (j h : Usize) (hj : j.val < r.signers.val.length) (hh : h.val < 32) {u : List ℕ}
    (e : nats r.signers.val[j.val].bundles.val = u) (hu : Bounded (bundles g.profile) q u) (z : Slice U32) (hz : z.val.length = 1280)
    (hq : ∀ x ∈ z.val, x.val < q) : Run.add_point r g.profile (j, h) z ⦃ z' => z'.val.length = 1280 ∧ (∀ x ∈ z'.val, x.val < q) ∧ ∀ i < 1280,
      ((z'.val[i]!).val : Fq) = (z.val[i]!).val + Desk.Proof.laneWeightAt g.profile r.story.signers.val h.val i * (u[i / lanes g.profile]! : ℕ) ⦄ := by
  have hl := G.served.lanes_le; have hb := G.served.bundles_le; have M := G.max
  have lanes' := Frazil.Proof.lanes_on G.served.toTabled
  have vl : r.signers.val[j.val].bundles.val.length = bundles g.profile := by rw [← hu.1, ← e, nats_length]
  have getv (k : ℕ) : (u[k]! : ℕ) = (r.signers.val[j.val].bundles.val[k]!).val := by
    rw [← e]
    by_cases c : k < r.signers.val[j.val].bundles.val.length
    · rw [getElem!_pos r.signers.val[j.val].bundles.val k c]; exact (map_at! (f := fun x : U32 => x.val) rfl k c).symm
    · rw [getElem!_neg _ _ (by simpa using c), getElem!_neg _ k c]; rfl
  unfold Run.add_point Run.add_point_loop
  dsimp only
  step with lanes' as ⟨L, hL⟩
  refine index_loop _ (fun k (y : Slice U32) => y.val.length = 1280 ∧ (∀ x ∈ y.val, x.val < q) ∧ ∀ i < 1280, ((y.val[i]!).val : Fq) = (z.val[i]!).val +
    if i % lanes g.profile < k then Desk.Proof.laneWeightAt g.profile r.story.signers.val h.val i * (u[i / lanes g.profile]! : ℕ) else 0)
    _ _ _ _ (by simp) ⟨hz, hq, fun i _ => by simp⟩ ?_ ?_
  · rintro s it it' y hs e' ⟨h1, h2, h3⟩
    simp only [Run.add_point_loop.body, e', bind_tc_ok]
    have : s.val + (1#usize).val ≤ Usize.max := by simp; omega
    step as ⟨s1, hs1⟩
    step with SeedEngine.Proof.lagrange_atQ_spec r.story.signers h s1 hh (by omega) as ⟨w, hw⟩
    step with lanes' as ⟨L2, hL2⟩
    step as ⟨v, hv⟩
    step with (show coordinator.run.add_lane y L2 s w v.bundles.deref ⦃ _ ⦄ from @Desk.Proof.add_lane_spec X.toFrazil y L2 s w v.bundles.deref h1
      (by omega) (by omega) (by omega)
      (by rw [deref_val, hv, vl, hL2]; have := hb.2.2.1; exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm]; omega))
      h2 hw.1 fun x m => hu.2 _ (by rw [← e, ← hv]; exact List.mem_map_of_mem (deref_val v.bundles ▸ m))) as ⟨y1, hy1, hy2, hy3⟩
    refine ⟨y1, rfl, hy1, hy2, fun i hi => ?_⟩
    rw [hy3 i hi, Desk.Proof.laneAdd, h3 i hi, hL2, add_assoc]
    congr 1
    by_cases c1 : i % lanes g.profile < s.val
    · rw [if_pos c1, if_neg (by omega), add_zero, if_pos (by omega)]
    · by_cases c2 : i % lanes g.profile = s.val
      · rw [if_neg c1, if_pos c2, zero_add, if_pos (by omega), Desk.Proof.laneWeightAt, deref_val, hv, ← getv, c2]
        have := hw.2
        rw [res] at this
        rw [this, hs1]
      · rw [if_neg c1, if_neg c2, if_neg (by omega), add_zero]
  · rintro it it' y e' ⟨h1, h2, h3⟩
    simp only [Run.add_point_loop.body, e', bind_tc_ok, spec_ok]
    refine ⟨y, rfl, h1, h2, fun i hi => ?_⟩
    rw [h3 i hi, if_pos (by rw [hL]; exact Nat.mod_lt _ (by omega))]
omit X in
theorem torn_zero : c.torn = 0 ↔ ∀ x ∈ c.all.zip c.voices, x.2.bundles ≠ [] := by
  refine ⟨fun h x m e => ?_, fun h => by rw [Course.torn, List.filter_eq_nil_iff.2 fun x m => by simpa using h x m]; rfl⟩
  have := testBit_setOf (((c.all.zip c.voices).filter (·.2.bundles = [])).map (·.1)) x.1
  rw [← Course.torn, h, decide_eq_true (List.mem_map_of_mem (List.mem_filter.2 ⟨m, by simpa using e⟩))] at this
  simp at this
theorem values_spec (G : Ground g t) (hr : IsCourse r c) (hc : HasPassed g c) :
    Run.values r g.profile ⦃ o => Option.Rel (fun v z => Below q v.val z) o (c.values g) ⦄ := by
  unfold Run.values Run.values_loop Course.values
  have sz := hc.1.1.sizes; have lv := hr.2.1.length_eq
  dsimp only
  step with members_spec as ⟨all, ha⟩
  rw [hr.reads.signers] at ha
  have la : all.val.length = c.all.length := by simpa [Course.all] using congrArg List.length ha
  step with Frazil.Proof.places_spec 0#usize (by simp) as ⟨n, hn⟩
  have hn : n.val = 1280 := hn
  step as ⟨z, hz, _⟩
  let I (l : List (ℕ × Voice)) (y : alloc.vec.Vec U32 × Bool) : Prop := (y.2 = true ↔ ∀ x ∈ l, x.2.bundles ≠ []) ∧ y.1.val.length = 1280 ∧
    (∀ x ∈ y.1.val, x.val < q) ∧ (y.2 = true → ∀ i < 1280, ((y.1.val[i]!).val : Fq) =
      (l.map fun x => Desk.Proof.laneWeightAt g.profile c.tale.signers x.1 i * (x.2.bundles[i / lanes g.profile]! : ℕ)).sum)
  refine spec_bind (over_loop (c.all.zip c.voices) _ I (I (c.all.zip c.voices)) _ _ (by simp; omega)
    ⟨by simp, by rw [hz, List.length_replicate, hn], fun x m => by rw [hz] at m; rw [List.eq_of_mem_replicate m]; decide, fun _ i hi => by
      rw [hz, getElem!_pos _ i (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl⟩ ?_ ?_) ?_
  · rintro j it it' ⟨y, whole⟩ hj e ⟨h1, h2, h3, h4⟩
    simp only [Run.values_loop.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    have hj' : j.val < all.val.length := by simp at hj; omega
    have jr : j.val < r.signers.val.length := by omega
    obtain ⟨_, e1, -, e2, -⟩ := member_at ha hc.1.1.signers_lt _ hj'
    step as ⟨s, hs⟩
    step as ⟨b, hb⟩
    have k := (rel_at hr.2.1 j.val jr).says.bundles
    rw [getElem!_pos c.voices _ (by omega)] at k
    have eb : b = true ↔ c.voices[j.val].bundles = [] := by rw [hb, ← k, hs]; simp [nats]
    dsimp only at h1 h2 h3 h4
    split
    · rename_i c'
      obtain ⟨w1, w2⟩ : whole = true ∧ ¬ b = true := by simpa using c'
      step as ⟨i3, hi3⟩
      step with add_point_spec (r := r) G j i3 jr (hi3 ▸ e2) k ((hc.2.2.2 _ (List.getElem_mem _)).2.resolve_left (mt eb.2 w2)) y.slice h2 h3 as ⟨y1, a1, a2, a3⟩
      refine ⟨_, rfl, ?_, a1, a2, fun _ i hi => ?_⟩
      · simpa [or_imp, forall_and] using ⟨by simpa using h1.1 w1, mt eb.2 w2⟩
      · rw [List.map_append, List.sum_append, ← h4 w1 i hi, List.map_singleton, List.sum_singleton, List.getElem_zip]
        exact (a3 i hi).trans (by rw [hr.reads.signers, hi3, e1]; rfl)
    · rename_i c'
      refine (spec_ok _).2 ⟨_, rfl, ⟨nofun, fun k' => (c' ?_).elim⟩, h2, h3, nofun⟩
      rw [h1.2 fun x m => k' x (List.mem_append_left _ m),
        Bool.eq_false_iff.2 (mt eb.1 (by simpa using k' _ (List.mem_append_right _ (List.mem_singleton_self _))))]
      rfl
  · rintro it it' ⟨y, whole⟩ e h
    simp only [Run.values_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
  · rintro ⟨y, whole⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    rw [← torn_zero] at h1
    show (if whole = true then _ else _ : Result _) ⦃ _ ⦄
    by_cases w : whole = true
    · rw [if_pos w, if_pos (h1.1 w), spec_ok]
      refine .some (List.ext_getElem (by rw [nats_length, List.length_ofFn, h2]) fun i k1 k2 => ?_)
      have hi : i < y.val.length := nats_length y.val ▸ k1
      have := h4 w i (by omega)
      rw [getElem!_pos y.val i hi] at this
      simp only [nats, List.getElem_map, List.getElem_ofFn]
      rw [← ZMod.val_cast_of_lt (h3 _ (List.getElem_mem hi)), this]
      simp only [Desk.Proof.laneWeightAt, Nat.cast_add, Nat.cast_one]
    · rw [if_neg w, if_neg (mt h1.2 w), spec_ok]; exact .none
theorem signed_by_spec (G : Ground g t) (h : IsOffice g t B C O) (hr : IsCourse r c) (hc : HasPassed g c) :
    coordinator.run.Coordinator.signed_by C r ⦃ σ => σ.map (bytes ·.val) = (c.values g).bind (c.signature g) ⦄ := by
  unfold coordinator.run.Coordinator.signed_by
  rw [h.fixed.1]
  step with values_spec G hr hc as ⟨o, ho⟩
  generalize c.values g = x at ho
  cases ho with
  | none => simp [try_none]
  | some k => exact try_some <| signature_spec G h hr hc _ (by rwa [deref_val])

end Refine.FrazilRobust.Proof.Bureau
