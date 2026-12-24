import Refine.SeedEngineFirm.Proof.SearchEnds.Pads
/-! # Step 4, joined -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}
variable {y : List Bytes}

theorem good_padded (h : Setting C I v len log A) (inv : Inv C v n W) {terms} (hw : W.wait = .pads terms) :
    Good C v n (onPadsOf C v W log terms y) := by
  simp only [Inv, hw] at inv
  obtain ⟨hn, asked, hp, cls, o⟩ := inv
  obtain ⟨E⟩ := h.tame
  obtain ⟨c, hc⟩ := carrier_there h.facts hp
  unfold onPadsOf
  extract_lets p i ring nb who
  rw [show carrier v.P p = some c from hc, Option.elim_some]
  extract_lets l e all sets own site said factor parts mine claims first
  refine good_names fun ok => ?_
  obtain ⟨el, mem, er, es, pos, pack, -⟩ := carrier_facts h.facts hp.1 hc
  have lt := Honest.Round.senders_lt h.framed hp.1
  have idx {j} (hj : j ∈ members W.asked) : ∃ k : who.idxOf j < who.length, who[who.idxOf j] = j :=
    ⟨List.idxOf_lt_length_of_mem (mem_iff.2 hj), List.getElem_idxOf _⟩
  let u (j : ℕ) := said[who.idxOf j]!.getD ([], [])
  have got (j) (hj : j ∈ members W.asked) := not_not.1 (ok _ (listed_length _ ▸ (idx hj).1))
  have some' (j) (hj : j ∈ members W.asked) : said[who.idxOf j]! = some (u j) := by
    obtain ⟨x, ex, -⟩ := got j hj
    simp only [u, show _ = some x from ex, Option.getD_some]
  have H : Heard C v log p i c (fn v.P terms) u := by
    have facts (j) (hj : j ∈ members W.asked) := said_facts (C := C) (all := all) (own := own j) (size := fun B => valueBytes (site B))
      (value := fun B => keyValue C ring (site B)) (x := y[who.idxOf j]!) (u := u j) (by
        obtain ⟨k, e⟩ := idx hj
        rw [← some' j hj, getElem!_pos said _ (by simpa [said] using k)]
        simp only [said, List.getElem_mapIdx, e])
    refine ⟨fun j hj => ⟨(facts j (asked ▸ hj)).1, (facts j (asked ▸ hj)).2.1⟩, fun j hj => ⟨asked ▸ (facts j (asked ▸ hj)).2.2.1, (facts j (asked ▸ hj)).2.2.2⟩,
      fun j hj => ?_⟩
    obtain ⟨x, ex, m, em, g⟩ := got j (asked ▸ hj)
    obtain ⟨k, e⟩ := idx (asked ▸ hj)
    rw [getElem!_pos who _ k, e] at em g
    obtain rfl : x = u j := Option.some.inj (Eq.trans (Eq.symm ex) (some' j (asked ▸ hj)))
    obtain rfl : m = message log v.P p c j := Option.some.inj (Eq.trans (Eq.symm em) (message_eq h hp hc hj))
    exact g
  have each : said = who.map fun j => some (u j) := List.ext_getElem (by simp [said]) fun k a b => by
    have lt : k < who.length := by simpa using b
    rw [List.getElem_map, ← some' _ (mem_of_lt lt), (listed_nodup _).idxOf_getElem, getElem!_pos said k a]
  have claim {a} : a ∈ claims ↔ ∃ j ∈ members W.asked, ∃ b ∈ (u j).2, (b.1, j, b.2.1) = a := by
    have : who.zip said = who.map fun j => (j, some (u j)) := by rw [each, List.zip_eq_zipWith, List.zipWith_map_right, List.zipWith_self]
    simp only [claims, this, List.flatMap_map, List.mem_flatMap, List.mem_map, Option.elim_some]
    exact exists_congr fun j => and_congr_left' mem_iff
  have key (no : ∀ V : ℕ → Bytes, ¬ ∀ j ∈ members (step v.P p).senders.val, ∀ a ∈ (u j).2, a.2.1 = V a.1) :
      Good C v n ((claims.filter fun a => a.2.2 ≠ (first a.1).2).getLast?.elim (stop W .order) fun a =>
        toKey v W p i a.1 (2 ^ (first a.1).1 + 2 ^ a.2.1) (first a.1).2 a.2.2) := by
    cases z : (claims.filter fun a => a.2.2 ≠ (first a.1).2).getLast? with
    | none => exact (no (fun B => (first B).2) fun j hj a m => by
        simpa using List.filter_eq_nil_iff.1 (List.getLast?_eq_none_iff.1 z) _ (claim.2 ⟨j, asked ▸ hj, a, m, rfl⟩)).elim
    | some a =>
      obtain ⟨m, ne⟩ := List.mem_filter.1 (List.mem_of_getLast? z)
      obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, m, decide_eq_true rfl⟩ : (claims.find? (·.1 = a.1)).isSome)
      have ef : first a.1 = x.2 := by simp only [first, ex, Option.map_some, Option.getD_some]
      obtain ⟨j, hj, b, mb, rfl⟩ := claim.1 m
      obtain ⟨k, hk, d, md, rfl⟩ := claim.1 (List.mem_of_find?_eq_some ex)
      have same : d.1 = b.1 := by simpa using List.find?_some ex
      have set := (H.keys j (asked ▸ hj)).1
      simp only [ef, decide_eq_true_eq, Option.elim_some] at ne ⊢
      have apart : k ≠ j := by
        rintro rfl
        have nd : ((u k).2.map (·.1)).Nodup := set ▸ List.Nodup.filter _ (by
          unfold setsOf; split; exacts [(crewSets_sorted ..).imp Nat.ne_of_lt, List.nodup_range.filter _])
        exact ne (by rw [List.inj_on_of_nodup_map nd md mb same])
      refine good_key hp hc (fun np => ?_) (by positivity) ?_ (by omega) ne.symm
      · have := List.mem_of_mem_filter (set ▸ List.mem_map_of_mem mb)
        simp only [setsOf, if_neg np, List.mem_filter, decide_eq_true_eq] at this
        exact es ▸ this.2
      · rw [← or_two_pow_pair apart]
        exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right one_lt_two (lt_of_member lt (asked ▸ hk))) (Nat.pow_lt_pow_right one_lt_two (lt_of_member lt (asked ▸ hj)))
  cases pk : (step v.P p).packed with
  | none =>
    rw [show all = [] from entries_plain (fun k => by have := pack.1 k; rw [show (step v.P W.ask.n[0]!).packed = none from pk] at this; cases this) _]
    exact key fun V => plain_off h hp hc E cls H pk o
  | some s =>
  have pd : c.load.Packed := pack.2 (by rw [show (step v.P W.ask.n[0]!).packed = _ from pk]; rfl)
  obtain ⟨hr, hb, -⟩ := desk_packed h hp hc E cls pk
  obtain ⟨r1, r2⟩ := round_facts h.facts hp.1
  obtain ⟨S, most, k, B, mk⟩ := (carrier_kinds h.facts hp.1 hc).2.2.resolve_right fun a => a.1.unpacked pd
  obtain ⟨-, -, slot, s1, s2, -⟩ := B.places _ mk
  obtain rfl : s.val = k := by rw [show (step v.P W.ask.n[0]!).packed = _ from pk] at slot; exact Option.some.inj slot
  have every : W.asked = preparers v.P := asked.trans (es.symm.trans B.senders)
  have split' : (c.first + i) / l.count * l.count + e = c.first + i := by simp only [e, l, if_pos pd, Nat.div_add_mod']
  have ma : (s.val, (c.first + i) / l.count, p, i) ∈ all := (mem_entries B).2
    ⟨_, mk, _, er ▸ hb, by rw [split']; exact ⟨Nat.le_add_right .., Nat.add_lt_add_left hp.2.1 _⟩, by rw [split', Nat.add_sub_cancel_left]⟩
  have em : mine = (s.val, (c.first + i) / l.count, p, i) := by
    obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 (List.ne_nil_of_mem (List.mem_filter.2 ⟨ma, decide_eq_true rfl⟩ :
      _ ∈ all.filter (·.2.2 = (p, i)))))
    obtain ⟨m, ep⟩ := List.mem_filter.1 (List.mem_of_getLast? ex)
    obtain ⟨a, m', b, -, r, rfl⟩ := (mem_entries B).1 m
    simp only [decide_eq_true_eq, Prod.mk.injEq] at ep
    obtain rfl : a = (p, s.val, c.first) := List.inj_on_of_nodup_map (bundle_nodup h.firm r1 r2 (el ▸ mem) B.carry) m' mk ep.1
    obtain rfl : b = (c.first + i) / l.count := Nat.eq_of_mul_eq_mul_right pos (by have := ep.2; have := r.1; dsimp only [l] at *; omega)
    simp only [mine, ex, Option.getD_some, ep.2]
  obtain ⟨m, hm, at'⟩ := List.getElem_of_mem ma
  have part (k j) (hj : j ∈ members (preparers v.P)) : cell parts (rank v.P j) k = (u j).1.getD k 0 := by
    obtain ⟨a, b⟩ := rank_facts hj
    simp [cell, parts, each, who, every, List.getD_eq_getElem?_getD, a, b]
  have sum (k) (hk : k < all.length) : (who.mapIdx fun j a => C.weight v.P.terms W.asked a s.val * factor a all[k] * cell parts j k).sum =
      spilled C v c i u s.val k := by
    rw [sum_rank (P := v.P) (by simp [ByRank, who, every, listed_length]), spilled]
    refine sum_congr rfl fun j hj => ?_
    simp only [who, every, fn_listed _ hj, part k j hj, getElem!_pos (entries v.P c.load (elementOf c i)) k hk]; rfl
  have other {k} (hk : k < all.length) (ne : k ≠ m) : ¬ (all[k].1 = s.val ∧ all[k].2.1 = (c.first + i) / l.count) := fun a => by
    rcases lt_or_gt_of_ne ne with b | b
    · exact List.pairwise_iff_getElem.1 (entries_apart B) k m hk hm b (by rw [at']; exact a)
    · exact List.pairwise_iff_getElem.1 (entries_apart B) m k hm hk b (by rw [at']; exact ⟨a.1.symm, a.2.symm⟩)
  split
  swap
  · next z =>
    refine key fun V same => packed_off h hp hc E cls H B hr pk o same hm at' (mem_Ico.2 ⟨s1, s2⟩) fun k hk ne => ?_
    have := List.find?_eq_none.1 z (all[k], k) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk))
    simp only [em, decide_eq_true_eq, not_and, not_not, sum k hk] at this
    exact this fun e => other hk ne (by rw [e]; exact ⟨rfl, rfl⟩)
  next a z =>
  obtain ⟨k, hk, rfl⟩ : ∃ k, ∃ hk : k < all.length, a = (all[k], k) :=
    let ⟨x, e⟩ := List.mem_zipIdx' (List.mem_of_find?_eq_some z); ⟨_, x, Prod.ext e rfl⟩
  have bad := List.find?_some z
  dsimp only at bad ⊢
  simp only [em, decide_eq_true_eq, sum k hk] at bad
  obtain ⟨b, mb, d, -, r, eb⟩ := (mem_entries B).1 (List.getElem_mem hk)
  obtain ⟨lb, rb, sb, -⟩ := B.places b mb
  obtain ⟨t, et, es'⟩ := Option.map_eq_some_iff.1 sb
  obtain ⟨L, eL⟩ := Option.isSome_iff_exists.1 (h.ordered.built.2.1.packed _ lb (by rw [et]; rfl))
  obtain ⟨lL, pL⟩ := line_at eL
  obtain ⟨-, -, -, ⟨q1, q2, q3, -⟩, -⟩ := h.ordered.built.2.1.same _ lL _ pL
  have rg : (line v.P L).ring = ring := q1.trans (rb.trans er)
  have sl : (line v.P L).slot.elim 0 (·.val) = all[k].1 := by
    rw [q3, ← eb, ← ((h.framed.steps _ lb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t et).1]; exact es'
  rw [show all[k].2.2.1 = b.1 by rw [← eb], eL, Option.elim_some]
  refine good_put (every ▸ h.all_ne) (every ▸ h.all_lt) (by omega) ⟨by omega, every, lL, ?_, rg ▸ hr, ⟨_, pL, by rw [et]; rfl⟩, fun j hj => ?_, fun ⟨x, w⟩ => ?_⟩
  · show all[k].2.2.2 < (line v.P L).count.val
    rw [q2, ← eb]; dsimp only; omega
  · rw [fn_column, part k j hj]
    exact (E.small _).2 (Honest.Rows.getD_mem _ (fun y m => (E.small _).1 ((H.parts j (asked ▸ every ▸ hj)).2 y m)) k)
  · refine bad.2 (E.coordinate_zero hr (spilled_mem h hp hc E cls H B hr ..) hb ?_)
    obtain ⟨g, γ, w1, w2, w3⟩ : Under C v (line v.P L).ring ((line v.P L).slot.elim 0 (·.val)) _ x := w
    rw [rg, sl] at *
    rw [spilled_part h hp hc E cls H B hr (mem_Ico.2 ⟨s1, s2⟩) hb hk (x := x) ⟨g, γ, w1, w2, fun j hj => by rw [← w3 j hj, fn_column, part k j hj]⟩]
    exact if_neg (other hk fun e => bad.1 (by subst e; exact at'))

end Refine.SeedEngineFirm.Dispute.Ends
