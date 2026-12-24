import Refine.SeedEngineFirm.Proof.Honest.Rows.Rounds
/-! # The replies to Open in the record -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem bang bang_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
variable {aes : Cipher} {k : keys.Keys} {x : Member} {G H : Mem} {vs : Slice (Array U8 64#usize)} {d c : ℕ}

theorem last_shown (C : Ctx aes k x G H vs d) {z} (R : IsRing x.plan z) {a} (ha : a ∈ (testAt x.plan z.1 z.2).lasts.val)
    (hd : (step x.plan a.place.val).round.val ≤ d) : ∃ u, (step x.plan a.place.val).public = some u ∧ (step x.plan a.place.val).ring = (testAt x.plan z.1 z.2).ring ∧
      (x.mem.publics u.val).Has (testAt x.plan z.1 z.2).ring 1 ∧ IsShown x.plan u.val (testAt x.plan z.1 z.2).ring 1 := by
  obtain ⟨⟨lt, -, e1, e2⟩, -⟩ := ((R.test C.L.firm).lasts a ha).1
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Safe.has_public C.L.firm lt)
  obtain ⟨s, S⟩ := C.stands
  have W := (place_wires C.L.firm.toFramed lt).2.2 u hu
  rw [e1, e2] at W
  have t := (C.pure.replies _ lt u hu).2 (by have := C.views.2; have := C.L.views.1; omega)
  exact ⟨u, hu, e1, W.2.1 ▸ W.2.2.1 ▸ ((S.publics.at W.1 W.2.2.2).has t).2, W⟩
theorem zip_filter {α β : Type} (l : List α) (f : α → β) (p : α → Bool) : ((l.zip (l.map f)).filter (p ·.1)).map (·.2) = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]; split <;> simp [ih]
theorem opened_eq (C : Ctx aes k x G H vs d) (lt : c < (tallies x.plan).length) (le : (tallies x.plan)[c]!.commit.val ≤ d) {y o}
    (e : logAt x.plan x.views x.mem.publics d = some y) (h : y.replies x.plan c = some o) :
    o = (tallies x.plan)[c]!.tests.val.flatMap fun t => t.lasts.val.map fun a => shownAt x.plan x.mem a.place.val := by
  unfold logAt at e
  dsimp only at e
  split at e
  swap
  · cases e
  obtain rfl := Option.some.inj e
  have dn : (x.views.take (d + 1)).length - 1 = d := by have := C.views.2; simp; omega
  have all (a) (ha : a ∈ opensBy x.plan d) : ((Pair.Free (step x.plan a.2).ring ∧ (step x.plan a.2).ring ≠ .Residue ∧ (step x.plan a.2).ring ≠ .Short) ∧
      (shownAt x.plan x.mem a.2).Has (step x.plan a.2).ring 1) ∧ (step x.plan a.2).public.isSome := by
    simp only [opensBy, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨⟨T, n⟩, hT, t, ht, _, ⟨⟨b, hb, rfl⟩, r⟩, rfl⟩ := ha
    obtain ⟨hn, eT⟩ := List.mem_zipIdx' hT
    rw [show T = (tallies x.plan)[n] from eT] at ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have q : testAt x.plan n j = (tallies x.plan)[n].tests.val[j] := by simp [testAt, hn, hj]
    have R : IsRing x.plan (n, j) := ⟨hn, by simpa [ringsOf, hn] using hj⟩
    obtain ⟨u, e1, e2, e3, -⟩ := last_shown C R (q ▸ hb) r
    simp only [shownAt, e1, e2, Option.elim, Option.isSome_some, and_true]
    exact ⟨(told_test C.L.firm R).free, e3⟩
  have each : Pair.Each ((opensBy x.plan d).map fun a => (step x.plan a.2).ring) ((opensBy x.plan d).map fun a => shownAt x.plan x.mem a.2) :=
    List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a ha => (all a ha).1))
  have by' : ((opensBy x.plan d).flatMap fun a => (step x.plan a.2).public.elim [] fun p => encode 2 (step x.plan a.2).ring (x.mem.publics p.val)) =
      (List.zipWith wholeBytes ((opensBy x.plan d).map fun a => (step x.plan a.2).ring) ((opensBy x.plan d).map fun a => shownAt x.plan x.mem a.2)).flatten ++ [] := by
    rw [List.append_nil, List.zipWith_map, List.zipWith_self, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun a ha => ?_)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (all a ha).2
    rw [Pair.whole_eq (all a ha).1.1 (all a ha).1.2, shownAt, hu]; rfl
  simp only [Log.replies, Log.done, dn, by', (Pair.each_opens each []).2, Option.map_some] at h
  split at h
  swap
  · cases h
  rw [← Option.some.inj h, zip_filter _ _ fun a : ℕ × ℕ => decide (a.1 = c), opensBy, List.filter_flatMap, List.map_flatMap]
  have split : (tallies x.plan).zipIdx = ((tallies x.plan).zipIdx.take c ++ [((tallies x.plan)[c]!, c)]) ++ (tallies x.plan).zipIdx.drop (c + 1) := by
    rw [List.append_assoc, List.singleton_append, bang lt]
    conv_lhs => rw [← List.take_append_drop c (List.zipIdx _), List.drop_eq_getElem_cons (by simpa using lt)]
    simp
  have none (L : List (program.firm.Tallied × ℕ)) (hL : ∀ a ∈ L, a.2 ≠ c) : (L.flatMap fun a => ((a.1.tests.val.flatMap fun t =>
      ((t.lasts.val.map (·.place.val)).filter fun p => (step x.plan p).round.val ≤ d).map (a.2, ·)).filter fun a => decide (a.1 = c)).map
        fun a => shownAt x.plan x.mem a.2) = [] := List.flatMap_eq_nil_iff.2 fun a ha => List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 fun b hb => by
    simp only [List.mem_flatMap, List.mem_map] at hb
    obtain ⟨_, -, _, -, rfl⟩ := hb
    simpa using hL a ha)
  rw [split, List.flatMap_append, List.flatMap_append, none (List.take ..) fun a ha => ?_, none (List.drop ..) fun a ha => ?_, List.nil_append, List.append_nil, List.flatMap_singleton,
    List.filter_eq_self.2 fun b hb => ?_, List.map_flatMap]
  · refine List.flatMap_congr fun t ht => ?_
    rw [List.filter_eq_self.2 fun p hp => ?_, List.map_map, List.map_map]
    · rfl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    exact decide_eq_true ((((Safe.tally_ok C.L.firm lt).tests t ht).lasts a ha).2.2.1.le.trans le)
  · simp only [List.mem_flatMap, List.mem_map] at hb
    obtain ⟨_, -, _, -, rfl⟩ := hb
    simp
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
    simp; omega
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
    simp at hn ⊢; omega

end Refine.SeedEngineFirm.Honest.Rows
