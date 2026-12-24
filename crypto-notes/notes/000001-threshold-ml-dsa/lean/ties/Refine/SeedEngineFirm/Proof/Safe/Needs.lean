import Refine.SeedEngineFirm.Proof.Safe.Good
/-! # Firm parties: what the link and the checks read is there -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open seed_engine.program.firm (Test Tallied)
variable {P : Plan} {me : ℕ} {m : Mem}

/-! ## The link -/
section
variable {wait : List (List ℕ)} {d c s : ℕ} (M : Mems P me m d c s) (h : FirmOk P) {l : Link} (hl : l ∈ P.link)
include M h hl
theorem Mems.nu {D} (hD : D ∈ dealers P) (e : D.owner.val = me) {w} (hw : w ∈ nuWires D) : (m.values w).There := by
  have b := in_batch h hl
  have F := (batch_of h b).flow
  obtain ⟨a, u⟩ := ((F.link l hl).2.2.2.2 D hD).1 w hw
  exact M.values b w a.1 ((free_stands b a).2.1 d) (.inr (.inr (early_batch b (.inl u)))) (e ▸ dealer_knows F hD _ (by simp [hw]))
theorem Mems.coin (i : ℕ) (hi : i < 2) (t : l.after.val + 1 + 2 * i ≤ d) : (replyAt P m (coinPlace P i)).There := by
  have F := (batch_of h (in_batch h hl)).flow.link l hl
  refine M.reply h ((link_ok h hl).link.2 i hi).1 ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [F.2.1 ▸ t, F.2.2.1 ▸ t]
variable (A : Waits P me m wait d (d + 1))
include A
theorem Mems.sums (t : l.after.val < c) (t' : c ≤ d) (t'' : d ≤ s) : SumsNeeds P me m := by
  intro D hD e w hw
  have b := in_batch h hl
  have F := (batch_of h b).flow
  refine (List.mem_append.1 hw).elim (M.nu h hl hD e) fun hw => ?_
  have n := ((F.link l hl).2.2.2.2 D hD).2.1 w hw
  exact known M A (free_stands b n) b (n.2.1.trans_lt t) t' t'' (e ▸ dealer_knows F hD _ (by simp [leafWires, hw]))
theorem Mems.prove (t : d = l.after.val + 3) (t' : c = d) (t'' : d ≤ s) : Own P me m fun d => listMask P d :: leafWires P d := by
  intro D hD e w hw
  have b := in_batch h hl
  have F := (batch_of h b).flow
  obtain ⟨-, -, n, -, -, r⟩ := (F.link l hl).2.2.2.2 D hD
  rcases List.mem_cons.1 hw with rfl | hw
  · have i := ((link_ok h hl).dealers D hD).list
    obtain ⟨a, o, ha, ho⟩ := masked_of (h.steps _ i.1) (.inr ⟨_, i.2.1⟩)
    have k := dealer_knows F hD (listMask P D) (by simp)
    simp only [listMask, ha, Option.elim] at k ⊢
    have mv : (a, o) ∈ moves (step P D.list.val) := mem_moves.2 (.inl ⟨ha, ho⟩)
    obtain ⟨w, -, -, -, u⟩ := (flows h).wires _ i.1 _ mv
    refine M.values b _ w.1 ((flows h).left_mask i.1 mv (by omega)) (.inr (.inr (u.resolve_right fun u => ?_))) (e ▸ k)
    have := (local_bit (h.nodes _ w.1) u.1).symm.trans (w.2.1.trans i.2.2.1)
    cases this
  · exact known M A (free_stands b (n w hw)) b ((n w hw).2.1.trans_lt (by omega)) t'.le t'' (e ▸ dealer_knows F hD _ (by simp [hw]))
theorem Mems.rows (t : l.after.val + 2 < c) (t' : l.after.val + 4 ≤ d) : ∀ D ∈ dealers P, (replyAt P m D.list.val).There ∧
    (∀ u ∈ D.sums.val, (replyAt P m u.gaps.val).There) ∧ ∀ w ∈ listWire P D :: leafWires P D, (m.points w).There := by
  intro D hD
  have b := in_batch h hl
  have O := (link_ok h hl).dealers D hD
  obtain ⟨-, -, n, -, r', r⟩ := ((batch_of h b).flow.link l hl).2.2.2.2 D hD
  refine ⟨M.reply h O.list.1 (by omega), fun u hu => M.reply h (O.sums u hu).2.1.1 (by rw [r' u hu]; omega), fun w hw => ?_⟩
  rcases List.mem_cons.1 hw with rfl | hw
  · obtain ⟨a, o, -, ho⟩ := masked_of (h.steps _ O.list.1) (.inr ⟨_, O.list.2.1⟩)
    simpa only [listWire, ho, Option.elim] using M.out h O.list.1 (by omega) ho
  · have := (n w hw).2.1
    exact there M A (free_stands b (n w hw)) (by omega) fun _ => by omega
theorem Mems.gap (t : l.after.val < c) (t' : l.after.val + 2 ≤ d) :
    (∀ D ∈ dealers P, ∀ u ∈ D.sums.val, (m.points u.nu.val).There ∧ (replyAt P m u.gaps.val).There) ∧
      ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (m.points w).There := by
  have b := in_batch h hl
  have F := (batch_of h b).flow.link l hl
  refine ⟨fun D hD u hu => ?_, fun i hi w hw => ?_⟩
  · obtain ⟨a, -, -, -, r', -⟩ := F.2.2.2.2 D hD
    have a := (a _ (List.mem_map_of_mem hu)).1
    have := a.2.1
    exact ⟨there M A (free_stands b a) (by omega) fun _ => by omega,
      M.reply h (((link_ok h hl).dealers D hD).sums u hu).2.1.1 (by rw [r' u hu]; omega)⟩
  · have a := F.2.2.2.1 i hi w hw
    have := a.2.1
    exact there M A (free_stands b a) (by omega) fun _ => by omega
end
theorem Links.complete {o d c} (L : Links P o d c) (h : FirmOk P) {y} (hy : y ∈ o) {l} (hl : l ∈ P.link) (t : l.after.val + 1 ≤ d) :
    Batch.Complete P y := by
  have := (batch_of h (in_batch h hl)).search.plain.1
  exact ⟨L.weights y hy l hl t, by simp [this], by simp [this]⟩

/-! ## Facts on checks -/
theorem tally_ok (h : FirmOk P) {c : ℕ} (hc : c < (tallies P).length) : TallyOk P (tallies P)[c]! := h.tallies.2 _ (bang_mem hc)
theorem IsRing.test {z} (r : IsRing P z) (h : FirmOk P) : TestIn P (tallies P)[z.1]! (testAt P z.1 z.2) :=
  (tally_ok h r.1).tests _ (bang_mem (by simpa [ringsOf] using r.2))
theorem test_facts {c : Tallied} {t : Test} (T : TestIn P c t) : (∀ i ∈ Slots.order t, i < P.lines.val.length) ∧
    t.levels.val.length = t.blocks.val.length ∧ (∀ a ∈ t.lasts.val, a.mask.val < P.nodes.val.length) ∧
    (t.rows.val = [] ∨ t.rows.val.length = P.terms.slots.val) := by
  have key {R T : Type} [CommRing R] {C : Field R T} (O : Slots.TestOk C P t) : (∀ i ∈ Slots.order t, i < P.lines.val.length) ∧
      t.levels.val.length = t.blocks.val.length ∧ (∀ a ∈ t.lasts.val, a.mask.val < P.nodes.val.length) ∧
      (t.rows.val = [] ∨ t.rows.val.length = P.terms.slots.val) :=
    ⟨fun i hi => (List.mem_append.1 hi).elim (fun t => (O.small i t).1) fun t => (O.whole i t).1, O.levels.1,
      fun a ha => (O.lasts.2.2.2 a ha).2.1.1, (O.blinds _ (by simp)).1⟩
  rcases T.rules with O | O | O | ⟨-, O⟩ <;> exact key O
theorem commit_none {r : ℕ} (e : commitIn P r = none) {c} (hc : c < (tallies P).length) : (tallies P)[c]!.commit.val ≠ r := by
  rw [commitIn, List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at e
  simpa using e c (List.mem_range.2 hc)
theorem commit_once (h : FirmOk P) {c c' : ℕ} (hc : c < (tallies P).length) (hc' : c' < (tallies P).length)
    (e : (tallies P)[c]!.commit.val = (tallies P)[c']!.commit.val) : c = c' := by
  have := List.pairwise_iff_getElem.1 h.tallies.1
  rw [bang hc, bang hc'] at e
  rcases Nat.lt_trichotomy c c' with t | t | t
  · have := this c c' hc hc' t; omega
  · exact t
  · have := this c' c hc' hc t; omega
theorem commit_some {r c : ℕ} (e : commitIn P r = some c) : c < (tallies P).length ∧ (tallies P)[c]!.commit.val = r := by
  simpa using List.mem_of_getLast? e
theorem nodup_le {l : List ℕ} {n : ℕ} (nd : l.Nodup) (h : ∀ a ∈ l, a < n) : l.length ≤ n := by
  simpa using (List.subperm_of_subset nd (l₂ := List.range n) fun a ha => List.mem_range.2 (h a ha)).length_le
theorem Works.short {l d In} (W : Works P l d In) (h : FirmOk P) : l.length + 1 < cap := by
  have small {z} (hz : z ∈ l.map key) : z.1 < (tallies P).length ∧ (tallies P)[z.1]!.commit.val < 256 ∧ z.2 < 4 := by
    have a := ((W.keys z).1 hz).1
    have := (h.laid.tallies.2 _ (bang_mem a.1)).1
    exact ⟨a.1, (tally_ok h a.1).rounds.2.trans h.kind.2.2.2.2.2, a.2.trans_le (by simpa [ringsOf] using this)⟩
  have := nodup_le (l := (l.map key).map fun z => 4 * (tallies P)[z.1]!.commit.val + z.2) (n := 1024)
    (W.nodup.map_on fun a ha b hb e => by
      have := small ha; have := small hb
      exact Prod.ext (commit_once h (small ha).1 (small hb).1 (by omega)) (by omega)) fun n hn => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hn
    have := small hz
    omega
  simp only [List.length_map] at this
  rw [cap_eq]; omega
theorem Works.one {l d In} (W : Works P l d In) {c i} (r : IsRing P (c, i)) (t : In (c, i)) :
    ∃ u, (l.filter fun u => u.check = c ∧ u.ring = i) = [u] ∧ u.level = levelAt P d (c, i) := by
  obtain ⟨u, hu, e⟩ := List.mem_map.1 ((W.keys _).2 ⟨r, t⟩)
  refine ⟨u, ?_, e ▸ W.level u hu⟩
  have nd := (List.Nodup.of_map _ W.nodup).filter fun u => decide (u.check = c ∧ u.ring = i)
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup nd (List.nodup_singleton u)).2 fun v => ?_)
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
  refine ⟨fun ⟨hv, q⟩ => List.inj_on_of_nodup_map W.nodup hv hu (e ▸ Prod.ext q.1 q.2), ?_⟩
  rintro rfl
  exact ⟨hu, Prod.mk.inj e⟩

/-! ## What rows, levels and commits read -/
section
variable {wait d s} (M : Mems P me m d (d + 1) s) (A : Waits P me m wait d (d + 1)) (h : FirmOk P) {z} (r : IsRing P z)
include M A h r
theorem row_there (t : (testAt P z.1 z.2).weighed.val ≤ d) {i} (hi : i ∈ Slots.order (testAt P z.1 z.2)) {w}
    (hw : w ∈ rowWires (line P i)) : (m.points w).There := by
  have := ((r.test h).rows i hi).2.1 w hw
  exact there M A (free_line h (line_mem ((test_facts (r.test h)).1 i hi)) hw) (by omega) fun _ => by omega
omit M A h r in
theorem factor_row {t : Test} {w} (f : Slots.Factor P t w) : ∃ i ∈ Slots.order t, w ∈ rowWires (line P i) := by
  obtain ⟨i, hi, p, hp, e⟩ := f
  refine ⟨i, List.mem_append_left _ hi, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨p, hp, ?_⟩)))⟩
  rcases e with rfl | rfl <;> simp
theorem groups_there (t : (testAt P z.1 z.2).weighed.val ≤ d) (l : ℕ) : Slots.GroupsThere P (testAt P z.1 z.2) m l :=
  fun _ _ f => let ⟨_, hi, hw⟩ := factor_row f; row_there M A h r t hi hw
theorem rows_there (t : (testAt P z.1 z.2).weighed.val = d) (given : ∀ L ∈ P.lines.val, ∀ u ∈ L.public,
    (shown P u.val).ready.val ≤ d → ((shown P u.val).given → (m.publics u.val).There) ∧ ∀ l, m.publics u.val ≠ .lanes l) :
    Slots.RowsThere P (testAt P z.1 z.2) m := by
  have T := r.test h
  have row {i} (hi) {w} (hw) := row_there M A h r t.le (i := i) hi (w := w) hw
  have near {i} (hi) (a) (ha : a ∈ beside (line P i)) := row hi (List.mem_append_right _ (List.mem_map_of_mem ha))
  refine ⟨fun a ha => ?_, fun i hi => ⟨fun w hw => ?_, fun a ha => near hi a (by simp [show _ = some a from ha]), fun u hu => ?_,
    fun y hy a ha e => ?_, fun D hD => ⟨near hi _ (by simp [show _ = some D from hD]), near hi _ (by simp [show _ = some D from hD])⟩⟩⟩
  · obtain ⟨-, -, -, -, u, n, -⟩ := T.lasts a ha
    exact M.points _ ((test_facts T).2.2.1 a ha) (fun p hp b hb e => absurd (UScalar.eq_of_val_eq e ▸ moves_spent hb) (n _ (step_mem hp)))
      (.inr (.inr (early_mask u)))
  · rcases List.mem_append.1 hw with hw | hw
    · exact row hi (List.mem_append_left _ hw)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
      exact near hi a (by simp [ha])
  · obtain ⟨ro, k⟩ := (T.rows i hi).2.2 u hu
    obtain ⟨g1, g2⟩ := given _ (line_mem ((test_facts T).1 i hi)) u hu (t ▸ ro)
    refine ⟨?_, g2⟩
    obtain g | ⟨s, hs, -, e⟩ := k
    · exact g1 g
    · obtain ⟨p, hp, rfl⟩ := exists_step hs
      exact M.publics p hp ((public_in (h.steps p hp) u e).2 ▸ t ▸ ro) u e
  · obtain ⟨n, c, ⟨q, s1, s2⟩, -, ey⟩ := M.stars y hy
    have L := (h.lines _ (line_mem ((test_facts T).1 i hi))).1.2.2.2
    split at L
    swap
    · rw [L.2.2.1] at ha; cases ha
    obtain ⟨q', t1, t2⟩ := L.2.1.1 a ha
    rw [e] at s1 s2 ey
    dsimp only at s1 s2 ey
    have r : (line P i).ring = .Z n := t1.2.1.symm.trans s1.2.1
    have pos := (h.nodes _ s1.1).2.1
    obtain rfl : q = q' := Nat.eq_of_mul_eq_mul_left (show 0 < 256 by decide) (s1.2.2.symm.trans t1.2.2)
    obtain ⟨-, -, s2⟩ := s2.resolve_right (by simp)
    obtain ⟨-, -, t2⟩ := t2.resolve_right (by simp [r])
    rw [ey, r, Nat.eq_of_mul_eq_mul_left (show 0 < q by have := s1.2.2; omega) (s2.2.2.symm.trans t2.2.2)]
end
/-- Each blind of a test is drawn for its check. -/
theorem is_blind {c : Tallied} {t : Test} (T : TestIn P c t) {a : Wire} (ha : some a ∈ t.rows.val ++ t.gap.val) : ∃ s, IsBlind P c a s := by
  rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨s, hs, e⟩ := List.getElem_of_mem ha
  exacts [⟨s, (T.blinds.1.2 s hs).2 a e⟩, ⟨s, (T.blinds.2.1.2 s hs).2 a e⟩]
/-- A test with a line has a blind. -/
theorem has_blind (h : FirmOk P) {c : Tallied} {t : Test} (T : TestIn P c t) (ne : Slots.order t ≠ []) : ∃ a s, IsBlind P c a s := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ ne
  have L := (h.lines _ (line_mem ((test_facts T).1 i hi))).1.2.2.2
  have lt : (line P i).slot.elim 0 (·.val) < P.terms.slots.val := by
    split at L <;> rename_i e <;> rw [e]
    exacts [L.1, h.slots_bounds.1]
  have part : ∃ j ∈ Slots.order t, PartIn P (line P j) ((line P i).slot.elim 0 (·.val)) ∨
    (line P i).slot.elim 0 (·.val) = 0 ∧ t.blocks.val ≠ [] := ⟨i, hi, .inl (.inl rfl)⟩
  rw [← (test_facts T).2.2.2.resolve_left fun e => T.blinds.1.1.1 e _ part] at lt
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((T.blinds.1.2 _ lt).1.2 part)
  exact ⟨a, _, (T.blinds.1.2 _ lt).2 a ha⟩

end Refine.SeedEngineFirm.Proof.Safe
