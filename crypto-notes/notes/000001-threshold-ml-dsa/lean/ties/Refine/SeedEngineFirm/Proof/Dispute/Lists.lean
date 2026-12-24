import Refine.SeedEngineFirm.Proof.Dispute.Others
/-! # Tests, cuts, and the lanes that a pair shares -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

theorem tallies_one {len} (h : Facts b len) : ∃ c, tallies b.P = [c] ∧ c.tests.val.length ≤ 3 := by
  have : BatchOk b.P := by simpa [h.plan.2.1] using h.plan.2.2.2.2.2.mode
  obtain ⟨c, e, -, k, -⟩ := this.tally
  exact ⟨c, e, k⟩
theorem tests_spec {len} (h : Facts b len) : asks.tests b.P ⦃ r => r.val = (tallies b.P)[0]!.tests.val ⦄ := by
  obtain ⟨c, e, -⟩ := tallies_one h
  unfold asks.tests program.firm.Plan.tallies
  unfold tallies at e ⊢
  cases k : b.P.firm with
  | none => simp [k] at e
  | some F =>
    simp only [k, Option.elim_some, bind_tc_ok] at e ⊢
    refine spec_bind (Slice.index_usize_spec _ _ (by simp [e])) fun t ht => (spec_ok _).2 ?_
    simp [ht, e]
theorem summed_spec (P : Plan) : asks.summed P ⦃ r => r.val = summed P ⦄ := by
  unfold asks.summed summed
  cases P.firm with
  | none => exact empty_spec _
  | some F => simp
theorem cuts_spec (W : Words64) (a z : Usize) (h : a.val < z.val) (hz : z.val < 2 ^ 56) : asks.cuts a z ⦃ r => nats r.val = cuts a.val z.val ⦄ := by
  have M := umax W
  unfold asks.cuts asks.cuts_loop asks.PARTS
  step as ⟨d, hd⟩
  refine spec_bind (Pₘ := fun n => n.val = min 81 (z.val - a.val)) ?_ fun n hn => ?_
  · split
    · step; scalar_tac
    · simp only [spec_ok]; scalar_tac
  step as ⟨m, hm⟩
  refine spec_mono (Proof.list_loop _ (·.val) (fun k => a.val + (z.val - a.val) * k / n.val) (fun _ => True) m _ rfl ?_ ?_) ?_
  · intro i it it' x hi e hl
    simp only [asks.cuts_loop.body, e, bind_tc_ok]
    have b1 : (z.val - a.val) * i.val ≤ 2 ^ 56 * 81 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨d, hd⟩
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    have b2 : q.val ≤ z.val - a.val := by
      rw [hq, hp, hd]
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
    step as ⟨s, hs⟩
    step as ⟨o, ho⟩
    exact ⟨_, _, rfl, ho, by rw [hs, hq, hp, hd]⟩
  · intro it it' x e
    simp only [asks.cuts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨e, -⟩
    rw [nats, e, cuts, hm, hn]
/-- The ends of the parts rise from a to z. -/
theorem cuts_facts {a z : ℕ} (h : a < z) : (cuts a z).Pairwise (· < ·) ∧ (cuts a z).length = min 81 (z - a) + 1 ∧ (cuts a z)[0]! = a ∧
    (cuts a z)[min 81 (z - a)]! = z ∧ (z - a ≤ 81 → cuts a z = List.range' a (z - a + 1)) := by
  have n0 : 0 < min 81 (z - a) := by omega
  refine ⟨?_, by simp [cuts], by simp [cuts], ?_, fun c => ?_⟩
  · refine List.pairwise_map.2 (List.pairwise_lt_range.imp fun {i j} hij => Nat.add_lt_add_left ?_ _)
    have : (z - a) * i / min 81 (z - a) + 1 = ((z - a) * i + min 81 (z - a)) / min 81 (z - a) := (Nat.add_div_right _ n0).symm
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (this.trans_le (Nat.div_le_div_right ?_))
    have : (z - a) * (i + 1) ≤ (z - a) * j := Nat.mul_le_mul_left _ hij
    rw [Nat.mul_succ] at this
    omega
  · rw [getElem!_pos _ _ (by simp [cuts])]
    simp only [cuts, List.getElem_map, List.getElem_range]
    rw [Nat.mul_div_cancel _ n0]; omega
  · rw [cuts, show min 81 (z - a) = z - a by omega, List.range'_eq_map_range]
    exact List.map_congr_left fun k _ => by rw [Nat.mul_div_cancel_left _ (by omega)]

/-- The sum places of a pair, and the lanes before each. -/
def sharedPlaces (P : Plan) (pair : ℕ) : List ℕ :=
  ((summed P).zipIdx.filter fun a => (step P a.1.place.val).senders.val &&& pair = pair).map (·.2)
def IsShared (P : Plan) (pair : ℕ) (l before : List Usize) : Prop := nats l = sharedPlaces P pair ∧ nats before =
  (List.range (l.length + 1)).map fun k => (((sharedPlaces P pair).take k).map fun i => (step P (summed P)[i]!.place.val).count.val).sum
/-- The lanes of sum place number i. -/
def sumLanes (P : Plan) (i : ℕ) : ℕ := (step P (summed P)[i]!.place.val).count.val
theorem sharedPlaces_eq (P : Plan) (pair : ℕ) : sharedPlaces P pair =
    (List.range (summed P).length).filter fun i => (step P (summed P)[i]!.place.val).senders.val &&& pair = pair := by
  rw [sharedPlaces, zipIdx_eq, List.filter_map, List.map_map]
  exact List.map_id' _
theorem shared_eq (P : Plan) (pair : ℕ) : shared P pair = (sharedPlaces P pair).flatMap fun i => (List.range (sumLanes P i)).map (i, ·) := by
  rw [sharedPlaces_eq, shared, zipIdx_eq, List.flatMap_map]
  exact flatMap_filter _ _ _
theorem shared_length (P : Plan) (pair : ℕ) : (shared P pair).length = ((sharedPlaces P pair).map (sumLanes P)).sum := by
  simp [shared_eq, List.length_flatMap]
theorem sum_lanes {len} (h : Facts b len) {l : List ℕ} (s : l.Sublist (List.range (summed b.P).length)) : (l.map (sumLanes b.P)).sum < cap := by
  have B : BatchOk b.P := by simpa [h.plan.2.1] using h.plan.2.2.2.2.2.mode
  have e : (List.range (summed b.P).length).map (sumLanes b.P) = (nats ((summed b.P).map (·.place))).map fun p => (step b.P p).count.val :=
    List.ext_getElem (by simp) fun i h _ => by
      have : i < (summed b.P).length := by simpa using h
      simp [sumLanes, nats, getElem!_pos (summed b.P) i this]
  refine ((s.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans_lt (e ▸ (Proof.Vectors.sum_nodup (n := b.P.steps.val.length) _ ?_ ?_).trans_lt ?_)
  · exact B.search.sums.2.1.map fun _ _ => UScalar.eq_of_val_eq
  · intro p hp
    obtain ⟨_, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    exact (h.sums.2 a ha).2.1
  · refine Eq.trans_lt (congrArg List.sum ?_) h.plan.1.lengths.2.2.2.2.2.2
    refine List.ext_getElem (by simp) fun i a b => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [step_eq]
theorem shared_spec (W : Words64) {len} (h : Facts b len) (pair : U32) : asks.shared b.P pair ⦃ l before => IsShared b.P pair.val l.val before.val ∧
    (nats before.val)[l.val.length]! = (shared b.P pair.val).length ∧ (shared b.P pair.val).length < cap ⦄ := by
  have M := umax W
  have cap := cap_eq
  have top := h.sums.1
  unfold asks.shared asks.shared_loop
  refine spec_bind (summed_spec _) fun all ea => ?_
  simp only [lift, bind_tc_ok]
  let f (k : ℕ) := (List.range k).filter fun i => (step b.P (summed b.P)[i]!.place.val).senders.val &&& pair.val = pair.val
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize × alloc.vec.Vec Usize) => nats s.1.val = f k ∧
    nats s.2.val = (List.range ((f k).length + 1)).map fun j => (((f k).take j).map (sumLanes b.P)).sum) _ _ _ _ (by simp)
    ⟨rfl, by simp [f, alloc.slice.Slice.into_vec, nats]⟩ ?_ ?_
  · rintro i it it' ⟨o, s⟩ hi e ⟨h1, h2⟩
    have hi : i.val < (summed b.P).length := by simpa [ea] using hi
    simp only [asks.shared_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_at ea _ hi) fun a e1 => ?_
    refine spec_bind (step_at _ (h.sums.2 a (e1 ▸ bang_mem hi)).2.1) fun t et => ?_
    simp only [lift, bind_tc_ok]
    have sub : (f (i.val + 1)).Sublist (List.range (summed b.P).length) := List.filter_sublist.trans (List.range_sublist.2 hi)
    have l1 : o.val.length = (f i.val).length := by rw [← h1, nats_length]
    have l2 : s.val.length = (f i.val).length + 1 := by rw [← nats_length, h2]; simp
    have l3 : (f i.val).length ≤ i.val := (List.length_filter_le ..).trans (by simp)
    split
    · next c =>
      have c : (step b.P (summed b.P)[i.val]!.place.val).senders.val &&& pair.val = pair.val := by
        rw [← e1, ← et, ← UScalar.val_and, c]
      have g : f (i.val + 1) = f i.val ++ [i.val] := by simp only [f]; rw [filter_succ, if_pos (decide_eq_true c)]
      have big := sum_lanes h sub
      rw [g, List.map_append, List.sum_append] at big
      refine spec_bind (nats_at h2 _ (by simp [l1])) fun y ey => ?_
      have ey : y.val = ((f i.val).map (sumLanes b.P)).sum := by simp [ey, l1, List.take_of_length_le]
      have : t.count.val = sumLanes b.P i.val := by rw [et, e1, sumLanes]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at big
      step as ⟨z, ez⟩
      step as ⟨s', es⟩
      step as ⟨o', eo⟩
      refine ⟨_, rfl, by rw [eo, g, nats_append, h1]; rfl, ?_⟩
      rw [es, nats_append, h2, g, List.length_append, List.length_singleton, List.range_succ (n := _ + 1), List.map_append]
      congr 1
      · exact List.map_congr_left fun j hj => by rw [List.take_append_of_le_length (by simpa [Nat.lt_succ_iff] using hj)]
      · simp [nats, ez, ey, this, List.take_of_length_le]
    · next c =>
      have c : ¬ (step b.P (summed b.P)[i.val]!.place.val).senders.val &&& pair.val = pair.val := fun k => c (UScalar.eq_of_val_eq (by
        rw [UScalar.val_and, et, e1, k]))
      have g : f (i.val + 1) = f i.val := by simp only [f]; rw [filter_succ, if_neg (by simpa using c), List.append_nil]
      exact (spec_ok _).2 ⟨_, rfl, g ▸ h1, g ▸ h2⟩
  · rintro it it' ⟨o, s⟩ e ⟨h1, h2⟩
    simp only [asks.shared_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ?_
    have g : f (Slice.len all).val = sharedPlaces b.P pair.val := by rw [sharedPlaces_eq]; simp [f, ea]
    rw [g] at h1 h2
    have l1 : o.val.length = (sharedPlaces b.P pair.val).length := by rw [← h1, nats_length]
    refine ⟨_, rfl, ⟨h1, by rw [h2, l1]; rfl⟩, ?_, ?_⟩
    · rw [h2, l1, getElem!_pos _ _ (by simp), shared_length]; simp [List.take_of_length_le]
    · rw [shared_length, sharedPlaces_eq]; exact sum_lanes h List.filter_sublist

end Refine.SeedEngineFirm.Dispute
