import MoulinHelped.Adaptive.Proof.LinkHandAlg
/-! # The draws at the first commit of a resharing, moved by a gap -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First MoulinHelped.Adaptive.Hand
open MoulinHelped.Adaptive.Tags (Elt Barred gained cutA pairGap)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {w : World G} {s : State G} {a : PrepRun G} {κ : PrepResult G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {C C' : Crowd G}

theorem handed_mean (F : OutputShares → ℝ≥0∞) : avg (w.handed a κ) F = avg (unif (Fin 5976 → Twin)) fun u =>
    F (Pi.single .keyMask (if w.Doomed a.transcript then w.secrets a κ .keyMask else cutA 5976 (5976, 2736) u)) := by
  rw [World.handed, Up.mean_map]
  exact Up.mean_congr _ fun u _ => congrArg F (funext fun x => by cases x <;> simp; rfl)
theorem mid_hand (ht : a.transcript.task = .reshare S key ρ) (F : (Party G → OutputShares) → ℝ≥0∞) :
    midMean w a κ F = avg (w.handed a κ) fun y => avg (unif (Table G)) fun π => F (w.added a κ y π) := by
  have : w.idealOn Task.blurred a κ = w.handed a κ := by unfold World.idealOn; rw [ht]
  simp only [midMean, Aim.unguarded, this, Up.mean_map, Up.own_hand ht, add_zero, Up.mean_const]
  simp only [ht, Task.unguarded]
theorem hand_seats (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) : (G.members ρ).Nonempty ∧ Disjoint S (G.members ρ) := by
  have := disjoint_old_new ok
  rw [ht] at this ok
  exact ⟨ok.2.2.2.2.2, this⟩
theorem doomed_barred (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) (hr : (w.due a κ s).base.sid = a.transcript.sid)
    (h : w.Doomed a.transcript) : (∃ j ∈ G.members ρ \ G.corrupt, Barred (w.due a κ s).base w j) ∧ ∃ i ∈ S \ G.corrupt, Barred (w.due a κ s).base w i := by
  obtain ⟨ne, dj⟩ := hand_seats ok ht
  have old : a.transcript.task.parties = S := by rw [ht]; rfl
  have new : a.transcript.task.receivers = G.members ρ := by rw [ht]; rfl
  obtain ⟨i, hi, j, hj, b, hb, ap⟩ := h
  have ij : i ≠ j := fun e => disjoint_left.1 dj (old ▸ (mem_sdiff.1 hi).1) (e ▸ new ▸ (mem_sdiff.1 hj).1)
  have p : w.Parted (w.due a κ s).base i j := ⟨b, (mate_congr hr).trans hb, ap⟩
  have n0 : (w.due a κ s).base.task.receivers ≠ ∅ := by rw [due_t, new]; exact ne.ne_empty
  exact ⟨⟨j, new ▸ hj, n0, i, mem_erase.2 ⟨ij, sdiff_subset_sdiff subset_union_left subset_rfl hi⟩, .inr p⟩,
    i, old ▸ hi, n0, j, mem_erase.2 ⟨ij.symm, sdiff_subset_sdiff subset_union_right subset_rfl hj⟩, .inl p⟩
theorem pads_new (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) (hr : (w.due a κ s).base.sid = a.transcript.sid) {j : Party G}
    (hj : j ∈ G.members ρ \ G.corrupt) (nb : ¬ Barred (w.due a κ s).base w j) : w.pads a.transcript j = G.members ρ \ G.corrupt := by
  have new : a.transcript.task.receivers = G.members ρ := by rw [ht]; rfl
  rw [World.pads, Task.side_new (new ▸ (mem_sdiff.1 hj).1), new]
  refine filter_true_of_mem fun i hi _ => or_iff_not_imp_left.2 fun e b hb => not_not.1 fun nm => nb ⟨?_, i,
    mem_erase.2 ⟨e, ?_⟩, .inl ⟨b, (mate_congr hr).trans hb, .inl nm⟩⟩
  · rw [due_t, new]; exact (hand_seats ok ht).1.ne_empty
  · rw [due_t, new]; exact sdiff_subset_sdiff subset_union_right subset_rfl hi
theorem fill_gained (ht : a.transcript.task = .reshare S key ρ) (M k : Vals) (c : Table G) (j : Party G) :
    let φ := fill a.transcript.task j k (gained w a.transcript (Pi.single .keyMask M) c j)
    (j ∉ S → φ .keyMask = vanishing ρ j • cut (5912, 2608) M ∧ φ .tagTest = vanishing ρ j • skip (5912, 2608) M ∧ φ .pad = padOn (w.pads a.transcript j) c j) ∧
    (j ∈ S → φ = Pi.single .key k + Pi.single .pad (cut (5912, 2608) (padOn (w.pads a.transcript j) c j - if a.transcript.task.IsLeader j then M else 0))) := by
  refine ⟨fun hj => ?_, fun hj => funext fun x => ?_⟩
  · simp only [gained, ht, fill, hj, decide_false, shiftTo, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, add_zero, sub_zero, Pi.zero_apply, smul_zero, zero_add, and_true]
    exact ⟨map_smul (cutL _) .., map_smul (skipL _) ..⟩
  · cases x <;> simp only [gained, ht, fill, hj, decide_true, shiftTo, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, add_zero, sub_zero, Pi.zero_apply, smul_zero, zero_add]
theorem testers_hand (ok : C.t.Ok) (ht : C.t = .reshare S key ρ) : C.t.testers = G.members ρ ∧ C.t.degree true = G.f ρ ∧ C.t.receivers = G.members ρ ∧
    (G.members ρ).Nonempty ∧ C.r = Crowd.test C 7 := by
  refine ⟨by rw [Task.testers_new (new_of_hand ok ht), ht]; rfl, by rw [ht]; rfl, by rw [ht]; rfl, by rw [ht] at ok; exact ok.2.2.2.2.2, ?_⟩
  rw [Crowd.r, entryCoin, wide_narrow, Crowd.coinAt, ht]; rfl
/-- The secrets of points that fit. -/
theorem test_fit (hG : G.Ok) (ok : C.t.Ok) (ht : C.t = .reshare S key ρ) {c : ℕ → Vals}
    (fit : ∀ j ∈ G.members ρ \ G.corrupt, cut (48, 96) (C.E j .tagTest) = curve (G.f ρ) c (G.point j)) {k : ℕ} (hk : k < 6) :
    Crowd.test C k = element (c 0) k := by
  obtain ⟨te, dg, -, ne, -⟩ := testers_hand ok ht
  have c0 : cut (48, 96) (C.totT .tagTest) = c 0 := by
    rw [Crowd.totT, te, dg, ← cutL_apply, ← Tags.total_map (cutL (48, 96)) (E := fun j _ => cut (48, 96) (C.E j .tagTest)) (x := .tagTest) fun _ _ => rfl]
    exact Tags.total_on hG ne (E := fun j _ => cut (48, 96) (C.E j .tagTest)) (x := .tagTest) fit
  rw [← c0, element_cut (by dsimp only; omega)]; rfl
/-- Two crowds whose test points differ by the vanishing polynomial times σ. -/
theorem test_shift (hG : G.Ok) (ok : C.t.Ok) (ht : C.t = .reshare S key ρ) (e : C'.t = C.t) {σ : Vals}
    (h : ∀ j ∈ G.members ρ \ G.corrupt, C'.E j .tagTest = C.E j .tagTest + vanishing ρ j • σ) :
    (∀ k, Crowd.test C' k = Crowd.test C k + element σ k) ∧ (Fit C' → Fit C) := by
  obtain ⟨te, dg, -, ne, -⟩ := testers_hand ok ht
  refine ⟨fun k => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [Crowd.test, Crowd.test, ← element_add, Crowd.totT, Crowd.totT, e, te, dg,
      total_congr (v' := C.E + fun j => vanishing ρ j • (Pi.single .tagTest σ : OutputShares)) (x' := .tagTest) (by simpa using h), total_add, Pi.add_apply,
      total_Z hG subset_rfl (honest_on hG ne), Pi.single_eq_same]
  · obtain ⟨z, hz⟩ := zAt_deg hG ρ
    rw [e, te, dg] at hc
    refine ⟨fun k => c k - z k • cut (48, 96) σ, ?_⟩
    rw [te, dg]
    intro j hj
    have := hc j hj
    rw [h j hj, cut_plus, ← eq_sub_iff_add_eq, ← cutL_apply _ (_ • σ), map_smul, cutL_apply, Z_eq, hz] at this
    rw [this]
    simp only [curve, smul_sub, sum_sub_distrib, sum_smul, smul_eq_mul, mul_smul]
/-- The change φ moves the record by X and the test values by σ, and keeps the messages before round 4. -/
structure Moves (C : Crowd G) (ρ : ℕ) (X : Vals) (B : Elt → Elt) (δ : Elt × Elt) (φ : Party G → OutputShares) (σ : Vals) : Prop where
  test : ∀ j ∈ G.members ρ \ G.corrupt, φ j .tagTest = vanishing ρ j • σ ∧ φ j .keyMask = vanishing ρ j • X
  first : ∀ j ∈ G.members ρ \ G.corrupt, handSum C.t j ρ (C.E j + φ j) = handSum C.t j ρ (C.E j)
  parts : element σ 0 = 0 ∧ element σ 1 = B C.r ∧ element σ 3 = δ.1 ∧ element σ 4 = δ.2 ∧ element σ 7 = 0
  row : fitSum (5960, 2704) C.r (cat (5912, 2608) X σ) = 0
  calm : element σ 1 = 0 → element σ 2 = 0
  prod : Fit C → element σ 2 = Crowd.test C 0 * element σ 1 ∧
    element σ 5 = (Crowd.test C 3 + δ.1) * (Crowd.test C 4 + δ.2) - Crowd.test C 3 * Crowd.test C 4
theorem shear (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .reshare S key ρ) (hr : (w.due a κ s).base.sid = a.transcript.sid)
    (ns : ¬ ∃ j ∈ G.members ρ \ G.corrupt, Barred (w.due a κ s).base w j) {X : Vals} (hX : cut (5912, 2608) X = X) (B : Elt → Elt) (δ : Elt × Elt)
    {co : Table G} (co0 : ∀ i j, ¬ (i ∈ S \ G.corrupt ∧ j ∈ S \ G.corrupt) → co i j = 0) : ∃ (σ : OutputShares → Vals) (c : OutputShares → Table G),
    (∀ F : OutputShares → Table G → ℝ≥0∞, avg (w.handed a κ) (fun y => avg (unif (Table G)) (F y)) =
      avg (w.handed a κ) fun y => avg (unif (Table G)) fun π => F (y + Pi.single .keyMask (cat (5912, 2608) X (σ y))) (π + c y)) ∧
    ∀ y, (∀ j, padOn (S \ G.corrupt) (c y) j = padOn (S \ G.corrupt) co j) ∧ ∀ π no of (k : Party G → Vals),
      Moves ((w.due a κ s).plain no of (w.added a κ y π)) ρ X B δ
        (fun j => fill a.transcript.task j (k j) (gained w a.transcript (Pi.single .keyMask (cat (5912, 2608) X (σ y))) (c y) j)) (σ y) := by
  obtain ⟨ne, dj⟩ := hand_seats ok ht
  have old : a.transcript.task.parties = S := by rw [ht]; rfl
  have new : a.transcript.task.receivers = G.members ρ := by rw [ht]; rfl
  have nd : ¬ w.Doomed a.transcript := fun c => ns (doomed_barred ok ht hr c).1
  let α (e : ℕ → Elt) (j : Party G) (k : ℕ) : Elt := element (skip (5912, 2608) ((w.due a κ s).raw j .keyMask)) k +
    up (vanishing ρ j) * (e k - element (skip (5912, 2608) (w.secrets a κ .keyMask)) k)
  let σ (y : OutputShares) := testGapOf ρ α X B δ (element (skip (5912, 2608) (y .keyMask)))
  choose cn cn0 hcn using fun y : OutputShares => Tags.table_of (S := G.members ρ \ G.corrupt) sdiff_disjoint
    (card_pos.1 (Nat.zero_lt_of_lt (honest_on hG ne))) (fun _ => False) _ (.inr (testGapOf_sum α X B δ hG ne (element (skip (5912, 2608) (y .keyMask)))))
  refine ⟨σ, fun y => co + cn y, fun F => ?_, fun y => ⟨fun j => (Tags.padOn_apart (dj.mono sdiff_subset sdiff_subset) (cn0 y) j).1, fun π no of k => ?_⟩⟩
  · simp only [fun y y' => Up.mean_unif_add (co + cn y) (F y'), handed_mean, if_neg nd]
    let M (u : Fin 5976 → Twin) := cat (5912, 2608) X (σ (Pi.single .keyMask (cutA 5976 (5976, 2736) u)))
    have hM (u u') : cutA 5976 (5976, 2736) (u + upTo 5976 (M u')) = cutA 5976 (5976, 2736) u + M u' := by
      rw [map_add]
      exact congrArg _ ((cut_upTo le_rfl (by decide) _).trans (Tags.cut_tail _ _ (Tags.cut_row _)))
    refine (mean_shear (fun u => upTo 5976 (M u)) (fun u u' e => ?_) _).symm.trans (by simp only [hM, Pi.single_add, M])
    replace e := congrArg (fun u => skip (5912, 2608) (cutA 5976 (5976, 2736) u)) e
    simp only [hM] at e
    simp only [skip_plus, M, skip_cat, σ, Pi.single_eq_same] at e
    simp only [M, σ, Pi.single_eq_same]
    exact congrArg (fun x => upTo 5976 (cat (5912, 2608) X x))
      (testGapOf_read α X B δ (fun e e' j k h => by simp only [α, h]) fun k _ => by rw [← element_add, ← element_add, e])
  set C := (w.due a κ s).plain no of (w.added a κ y π)
  have ct : C.t = a.transcript.task := rfl
  have out {j} (hj : j ∈ G.members ρ \ G.corrupt) : j ∉ S := fun c => disjoint_left.1 dj c (mem_sdiff.1 hj).1
  have ce (j) (hj : j ∈ G.members ρ \ G.corrupt) : C.E j .tagTest =
      skip (5912, 2608) ((w.due a κ s).raw j .keyMask + vanishing ρ j • (y .keyMask - w.secrets a κ .keyMask)) := by
    show fill a.transcript.task j _ _ .tagTest = _
    rw [ht]
    simp only [fill, out hj, decide_false, World.added, ht, shiftTo, Pi.add_apply, Pi.single_eq_of_ne (show Output.keyMask ≠ .pad from nofun), add_zero]
  obtain ⟨te, dg, -, -, hr7⟩ := testers_hand (C := C) ok ht
  have tt : C.totT .tagTest = skip (5912, 2608) (y .keyMask) := by
    have h1 : w.secrets a κ .keyMask = secretOf (G.members ρ) (G.f ρ) (w.due a κ s).raw .keyMask := by
      rw [total_raw (x := .keyMask) nofun]; exact (if_pos ⟨rfl, new ▸ ne.ne_empty⟩).trans (by rw [ht]; rfl)
    rw [Crowd.totT, te, dg, Tags.total_map (skipL (5912, 2608)) (E' := (w.due a κ s).raw + fun j => vanishing ρ j • (y - w.secrets a κ)) (x' := .keyMask) ce,
      total_add, Pi.add_apply, total_Z hG subset_rfl (honest_on hG ne), Pi.sub_apply, h1, add_sub_cancel, skipL_apply]
  have hα (j) (hj : j ∈ G.members ρ \ G.corrupt) (k) : element (C.E j .tagTest) k = α (element (skip (5912, 2608) (y .keyMask))) j k := by
    simp only [ce j hj, α, ← skipL_apply, map_add, map_smul, map_sub]
    simp only [skipL_apply, element_add, element_smul, element_sub]
  have r7 : C.r = element (skip (5912, 2608) (y .keyMask)) 7 := by rw [hr7, Crowd.test, tt]
  obtain ⟨a0, a1, a2, a3, a4, a5, a7⟩ := element_testGapOf (ρ := ρ) α X B δ (element (skip (5912, 2608) (y .keyMask)))
  have fn (j) (hj : j ∈ G.members ρ \ G.corrupt) := (fill_gained (w := w) ht (cat (5912, 2608) X (σ y)) (k j) (co + cn y) j).1 (out hj)
  simp only [cut_cat, skip_cat, hX] at fn
  refine ⟨fun j hj => ⟨(fn j hj).2.1, (fn j hj).1⟩, fun j hj => ?_, ⟨a0, r7 ▸ a1, a3, a4, a7⟩, r7 ▸ fit_blinded .., fun z => ?_, fun ⟨c, hc⟩ => ?_⟩
  · refine Tags.handSum_new (old ▸ out hj) (fun k _ => hα j hj k) (fn j hj).2.1 ((fn j hj).2.2.trans ?_)
    rw [pads_new ok ht hr hj fun b => ns ⟨j, hj, b⟩, (Tags.padOn_apart (dj.symm.mono sdiff_subset sdiff_subset) co0 j).2, hcn y j hj id, ct, new]
    rfl
  · rw [← a1, show element (testGapOf ρ α X B δ _) 1 = 0 from z] at a2
    simpa [Tags.maskGap, Tags.prodGap] using a2
  · rw [te, dg] at hc
    obtain ⟨h1, h2⟩ := maskGap_on hG firsts_subset (firsts_card hG ne) (fun j hj k _ => hα j hj k) hc 0 (element (σ y) 1) δ.1 δ.2
    simp only [test_fit (C := C) hG ok ht hc (show 0 < 6 by decide), test_fit (C := C) hG ok ht hc (show 3 < 6 by decide),
      test_fit (C := C) hG ok ht hc (show 4 < 6 by decide)]
    rw [← a1] at a2
    exact ⟨(a2.trans h1).trans (by ring), a5.trans h2⟩
end MoulinHelped.Adaptive.Link
