import Refine.SeedEngineFirm.Proof.Dispute.TieSums
import Refine.SeedEngineFirm.Proof.Tally
/-! # The tally that has failed -/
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
variable {P : Plan}

theorem mapM_eq {α β γ : Type} {f : α → Option γ} {g : β → Option γ} : ∀ {l : List α} {m : List β}, l.map f = m.map g → l.mapM f = m.mapM g
  | [], [], _ => rfl
  | [], _ :: _, e | _ :: _, [], e => by simp at e
  | a :: l, b :: m, e => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    rw [List.mapM_cons, List.mapM_cons, e1, mapM_eq e2]
theorem joins_spec (m : Slice (alloc.vec.Vec U8)) (h : ∀ a ∈ m.val, 32 ≤ a.val.length) : joins m ⦃ r =>
    List.Forall₂ ((deadK 2).IsLane 2 .K) r.val (m.val.map fun a => kOf ((bytes a.val).take 32)) ⦄ := by
  unfold joins joins_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec store.Data) => List.Forall₂ ((deadK 2).IsLane 2 .K) r.val
    ((m.val.take i).map fun a => kOf ((bytes a.val).take 32))) _ _ _ _ (by simp) .nil ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < m.val.length := by simpa using hi
    have lr := hr.length_eq
    simp only [List.length_map, List.length_take] at lr
    have := h _ (List.getElem_mem hi)
    simp only [joins_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ea⟩
    subst ea
    step as ⟨s, es⟩
    have es : bytes s.val = (bytes m.val[i.val].val).take 32 := by simp [bytes, es, List.slice, List.map_take]
    refine spec_bind (decodeK_spec s (by simpa [bytes] using (congrArg List.length es).ge.trans' (by simp [bytes]; omega))) fun z hz => ?_
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [er, List.take_succ_eq_append_getElem hi, List.map_append]
    refine List.rel_append hr (.cons ?_ .nil)
    rw [Dead.IsLane, if_pos (by trivial)]
    exact ⟨_, rfl, fun _ _ => trivial, by rw [es, List.take_take, min_self] at hz; exact congrArg (fun y => [y]) hz⟩
  · intro it it' r e hr
    simp only [joins_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
theorem entries_spec' (W : Words64) (m : Slice (alloc.vec.Vec U8)) (back len : Usize) (h : ∀ a ∈ m.val, back.val ≤ a.val.length) (hl : len.val ≤ back.val)
    (hb : back.val < 2 ^ 40) : firm.dispute.entries m back len ⦃ r => r.val.map (bytes ·.val) = m.val.map fun a =>
      ((bytes a.val).drop (a.val.length - back.val)).take len.val ++ List.replicate 32 0 ⦄ := by
  have := umax W
  unfold firm.dispute.entries entries_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec (alloc.vec.Vec U8)) => r.val.map (bytes ·.val) = (m.val.take i).map fun a =>
    ((bytes a.val).drop (a.val.length - back.val)).take len.val ++ List.replicate 32 0) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < m.val.length := by simpa using hi
    have lr := congrArg List.length hr
    simp only [List.length_map, List.length_take] at lr
    have := h _ (List.getElem_mem hi)
    simp only [entries_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    subst ea
    step as ⟨f, ef⟩
    step as ⟨a, ea⟩
    subst ea
    step as ⟨g, eg⟩
    step as ⟨s, es⟩
    step as ⟨t, et⟩
    step as ⟨n, en⟩
    step as ⟨w, ew⟩
    step as ⟨r', er⟩
    have lt : t.val.length = len.val := by simp [et, es, List.slice]; scalar_tac
    refine ⟨_, rfl, ?_⟩
    rw [er, List.take_succ_eq_append_getElem hi, List.map_append, List.map_append, hr]
    have e1 : w.val = t.val ++ List.replicate 32 0#u8 := by
      simp only [ew, List.resize, en, lt]; rw [List.take_of_length_le (by omega)]; simp
    have e2 : bytes t.val = ((bytes m.val[i.val].val).drop (m.val[i.val].val.length - back.val)).take len.val := by
      simp [bytes, et, es, List.slice, ef, eg, List.map_take, List.map_drop]
    rw [List.map_singleton, List.map_singleton, e1, ← e2]
    simp only [bytes, List.map_append, List.map_replicate]; rfl
  · intro it it' r e hr
    simp only [entries_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
theorem all_there_spec (l : Slice store.Data) : all_there l ⦃ r => (r = true ↔ .None ∉ l.val) ⦄ := by
  unfold all_there all_there_loop
  refine spec_mono (all_loop _ (fun i => l.val[i]? ≠ some .None) _ _ _ (by simp) ?_ ?_) fun r hr => hr.trans ?_
  · intro i it it' c _ hi e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [all_there_loop.body, e, bind_tc_ok]
    step as ⟨d, ed⟩
    rw [List.getElem?_eq_getElem hi, ← ed]
    cases d <;> simp
  · intro it it' c e
    simp [all_there_loop.body, e]
  · simp only [true_and, List.mem_iff_getElem?, not_exists]
    exact ⟨fun k i e => k i (by simp) (by simpa using (List.getElem?_eq_some_iff.1 e).1) e, fun k i _ _ => k i⟩
theorem rings_one {len} (h : Facts b len) {r} (m : r ∈ ringsOf b.P 0) : CheckRing r ∧ TallyRings [r] := by
  obtain ⟨c, e, -⟩ := tallies_one h
  have mc : c ∈ tallies b.P := by simp [e]
  rw [ringsOf, e] at m
  obtain ⟨t, mt, rfl⟩ := List.mem_map.1 m
  have k := (h.plan.1.tallies.2 c mc).2 t mt
  refine ⟨k, ?_⟩
  have := (h.plan.2.2.2.2.2.tallies.2 c mc).rings.2.subset m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with q | q | q | q
  iterate 3 exact ⟨1#usize, by simp, by simp, by simp, by simp [q]⟩
  rw [q] at k ⊢
  rcases k with k | k | ⟨n, k, bd⟩ | k | k | k <;> cases k
  exact ⟨_, bd.1, bd.2, by simp, by simp⟩
theorem failed_spec (W : Words64) {len} (h : Facts b len) {log : Slice (alloc.vec.Vec (alloc.vec.Vec U8))} (hl : Full b.P ⟨log⟩) (rings : Slice Ring)
    (hr : rings.val = ringsOf b.P 0) (m : Slice (alloc.vec.Vec U8)) (hm : log.val[rounds b.P]? = some ⟨m⟩) (tail : Usize)
    (ht : tail.val = (tails b.P (rounds b.P)).1) : firm.dispute.failed rings m tail ⦃ r => r.map (·.val) = failed b.P (logOf ⟨log⟩) ⦄ := by
  have cp := cap_eq
  obtain ⟨c, ec, c3⟩ := tallies_one h
  have l3 : rings.val.length ≤ 3 := by simpa [hr, ringsOf, ec] using c3
  have ck : ∀ r ∈ rings.val, CheckRing r := fun r k => (rings_one h (hr ▸ k)).1
  have rv := h.plan.2.2.2.1
  have r1 : 1 ≤ rounds b.P := by by_contra k; simp [revealIn, show rounds b.P = 0 by omega] at rv
  have et : tail.val = eachBytes rings.val + 32 := by rw [ht, tails, rv, hr]
  have lm : m.val.length = (members (preparers b.P)).card := hl.2.1 _ (List.mem_of_getElem? hm)
  have em : ∀ j (hj : j < m.val.length), logOf ⟨log⟩ (rounds b.P) j = bytes m.val[j].val := fun j hj => by
    simp [logOf, show log.val[rounds b.P]? = _ from hm, List.getElem?_eq_getElem hj]
  have long : ∀ a ∈ m.val, tail.val ≤ a.val.length := fun a k => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem k
    have hj' : j < (listed (preparers b.P)).length := by rw [listed_length]; omega
    have := (hl.2.2 _ (List.getElem_mem hj')).1 _ r1 le_rfl
    rw [rank_at _ hj', em j hj, sentFirm, ← ht] at this
    simp only [bytes, List.length_map] at this; omega
  have small : eachBytes rings.val ≤ 3 * 1312 := (List.sum_le_card_nsmul _ 1312 fun a k => by
    obtain ⟨r, k', rfl⟩ := List.mem_map.1 k
    rcases ck r k' with e | e | ⟨n, e, bd⟩ | e | e | e <;> simp [e, ringBytes] <;> omega).trans (by simp; omega)
  unfold firm.dispute.failed failed_loop failed firstOf
  simp only [← hr, ← ht]
  generalize ep : (fun i => ∃ e ∈ (List.range (members (preparers b.P)).card).mapM fun j => SeedEngineFirm.eachOf [rings.val[i]!]
    ((logOf ⟨log⟩ (rounds b.P) j).drop ((logOf ⟨log⟩ (rounds b.P) j).length - tail.val + eachBytes (rings.val.take i))), Cancel [rings.val[i]!] e) = p
  have ep' := fun i => congrFun ep i
  simp only [ep']
  refine span_scan stepsSize _ (fun i => ∀ j < i, p j) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e hI
    have hi : i.val < rings.val.length := by simpa using hi
    have part : eachBytes (rings.val.take i.val) + ringBytes rings.val[i.val] 1 ≤ eachBytes rings.val := by
      have := (((List.take_sublist (i.val + 1) rings.val).map (ringBytes · 1)).sum_le_sum fun _ _ => Nat.zero_le _)
      rwa [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this
    simp only [failed_loop.body, e, bind_tc_ok]
    step as ⟨s, es⟩
    have es : s.val = rings.val.take i.val := by simpa [List.slice] using es
    refine spec_bind (elements_spec W s (fun r k => ck r (List.mem_of_mem_take (es ▸ k))) (by simp [es]; omega)) fun a ea => ?_
    rw [es] at ea
    step as ⟨back, eb⟩
    step as ⟨r, er⟩
    obtain ⟨k1, k2⟩ := rings_one h (hr ▸ er ▸ List.getElem_mem hi : r ∈ _)
    refine spec_bind (ringBytes_spec W r 1#usize k1.ok (by simp)) fun n en => spec_bind (entries_spec' W m back n (fun a k => by have := long a k; omega)
      (by rw [en, er]; simp; omega) (by omega)) fun l el => ?_
    step as ⟨j, ej⟩
    step as ⟨s1, e1⟩
    have e1 : s1.val = [r] := by rw [e1, er, ej]; simp [List.slice, List.take_one, List.head?_drop, hi]
    refine spec_bind ((Proof.entryCalls_holds W s1 (by simpa [e1] using k1) (by simp [e1]; omega)).2 l.deref (e1 ▸ k2)) fun o ho => ?_
    rw [deref_val, e1, mapM_eq (g := fun j => SeedEngineFirm.eachOf [r] ((logOf ⟨log⟩ (rounds b.P) j).drop
      ((logOf ⟨log⟩ (rounds b.P) j).length - tail.val + eachBytes (rings.val.take i.val)))) (m := List.range (members (preparers b.P)).card) (by
        rw [show l.val.map (fun e => entryOf [r] (bytes e.val)) = (l.val.map (bytes ·.val)).map (entryOf [r]) by simp, el]
        refine List.ext_getElem (by simp [lm]) fun j h1 _ => ?_
        have hj : j < m.val.length := by simpa using h1
        have := long _ (List.getElem_mem hj)
        have lb : (bytes m.val[j].val).length = m.val[j].val.length := by simp [bytes]
        simp only [List.getElem_map, List.getElem_range, em j hj, lb, entryOf, SeedEngineFirm.eachOf, show n.val = ringBytes r 1 from en]
        rw [if_pos (by simp [eachBytes, lb, er]; omega), List.take_append_of_le_length (by simp [lb, er]; omega), List.take_take, min_self,
          show m.val[j].val.length - back.val = m.val[j].val.length - tail.val + eachBytes (rings.val.take i.val) by omega])] at ho
    have key : (∃ t, o = .Ok t ∧ t = true) ↔ p i.val := by
      rw [← ep', getElem!_pos rings.val _ hi, ← er]
      generalize (List.range (members (preparers b.P)).card).mapM (m := Option) _ = z at ho
      cases o <;> cases z <;> simp_all [Matches, orElse]
    have fin : ¬ p i.val → some i.val = (List.range rings.val.length).find? fun k => ¬ p k := fun k =>
      (List.find?_range_eq_some.2 ⟨by simpa using k, by simpa using hi, fun j hj => by simpa using hI j hj⟩).symm
    cases o with
    | Err _ => simp only [bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 (.inr ⟨_, rfl, fin (mt key.2 (by simp))⟩)
    | Ok t =>
      cases t <;> simp only [bind_tc_ok, uncurry_apply_pair]
      · exact (spec_ok _).2 (.inr ⟨_, rfl, fin (mt key.2 (by simp))⟩)
      · exact (spec_ok _).2 (.inl ⟨rfl, fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hI j) (· ▸ key.1 ⟨_, rfl, rfl⟩)⟩)
  · intro it it' e hI
    simp only [failed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (List.find?_eq_none.2 fun j k => by simpa using hI j (by simpa using k)).symm⟩

end Refine.SeedEngineFirm.Dispute
