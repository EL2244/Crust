import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyB4
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyB4Cut
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyShows
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.MovedEntry
open Refine.MoulinMajorityFull.Batch.Party Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem audited_seeds_length {H : Here G} (hs : Audit.Seeded H) {A : Finset ℕ} (hA : A ⊆ Finset.range H.l.task.candidates)
    (hc : A.card = H.l.task.audits) : ((A.sort (· ≤ ·)).flatMap (H.seeds.getD · [])).length = 64 * H.l.task.audits := by
  rw [List.length_flatMap]
  have e : ∀ c ∈ A.sort (· ≤ ·), (H.seeds.getD c []).length = 64 := by
    intro c hc'
    have hcA : c ∈ A := (Finset.mem_sort _).1 hc'
    have hlt : c < H.seeds.length := by rw [hs.1]; exact Finset.mem_range.1 (hA hcA)
    rw [List.getD_eq_getElem _ _ hlt]
    exact hs.2 _ (List.getElem_mem _)
  rw [List.map_congr_left e]
  simp [Finset.length_sort, hc, mul_comm]

variable {H0 : Here G} (hS : Start H0)
include hS

theorem party_b4_law (cls : params.Params) (hcls : ClassReads cls (G.params H0.l.task.committee)) :
    Beside4Law link.Link.Insts.Moulin_majority_fullPrepRunning (·.line) (partyRole X.K) (At H0) (Mid H0) H0.l.task H0.l.party true
      cls none Party.sidOf nuOf DyAt 0 rOf wordOf := by
  intro x s r3 c7 m more data drawn dy dyv pts o2 d7 images v9 sz pts0 c0 b hAt hsz hmade hdt hb hr3 hd hdyv hdy hc7 hfol'
    hland hwait hmore hthin hlink he7 hd7 himg hv9 hdata
  have hfol := hfol' rfl
  obtain rfl := hb rfl
  obtain ⟨hR, hF, hn, hpl, -, hrd, haud⟩ := hAt
  have hR0 := hR
  obtain ⟨⟨hL, hn0, hbare, hsl⟩, ht, hi, hst, hfit, hA, hSA, hr64, htr, hlen, hk64⟩ := hR0
  have hn3 : s.l.n = 3 := by omega
  have big := showUsizeBig
  have hl : Stage.shows ≠ .committed := by decide
  have hI := partyRunning (X := X) hS.ok .shows hl H0.bare H0.l.task H0.l.party
  have hSP := partyShowParty (X := X) hS.ok .shows hl H0.bare H0.l.task H0.l.party (fun _ _ => rfl)
  have hb : ∃ S key, s.l.task = .batch S key s.l.task.attempts := by rw [ht]; exact hS.batch
  have hF4 := b4_fields htr hn3 hb
  have hfl3 : s.l.task.rounds.getD 3 [] = [.sum s.l.task.dealers [(false, 3136 * s.l.task.attempts)], .octets (s.l.task.rounders.sort (· ≤ ·)),
      .toCoordinator s.l.task.partyList [(false, 40), (true, 40)], .image (1536 * s.l.task.attempts)] := by
    have e := hF4; simp only [Here.staged, Link.fields, htr, hn3, if_true] at e; exact e
  obtain ⟨S0, key0, eT⟩ := hb
  have hK : s.l.task.attempts ≤ 32 := by have h := hfit.task; rw [← ht, eT] at h; exact h.2.2.2.2.1
  have htries0 : s.l.task.attempts ≠ 0 := by
    have h := hfit.task; rw [← ht, eT] at h; have h4 : 4 ≤ s.l.task.attempts := h.2.2.2.1; omega
  have ho2 : o2 = some x := by
    have hl' : (ok (some x) : Result (Option link.Link)) = ok o2 := hlink
    have h' : (ok (some x) : Result (Option link.Link)) ⦃ v => v = some x ⦄ := (spec_ok _).2 rfl
    rw [hl'] at h'; have h'' := (spec_ok _).1 h'; exact h''
  subst ho2
  obtain ⟨hp0, hq0, -⟩ := hdt rfl
  have hkp : pts.kept = pts0.kept ∧ pts.kept_q = pts0.kept_q := by
    by_cases c0' : (pts0.plain : alloc.vec.Vec field.Fp).val = []
    · rw [(hmade.1 c0').2]; exact ⟨rfl, rfl⟩
    · obtain ⟨-, -, -, e1, e2⟩ := hmade.2 c0'; exact ⟨e1, e2⟩
  rw [← ht, ← hi, ← hkp.1] at hp0; rw [← ht, ← hi, ← hkp.2] at hq0
  have h1 : 5632 * s.l.task.attempts ≤ (Plan.count s.l.task s.l.task.plan true).1 := by
    rw [eT]; simp [Plan.count, Task.plan, Task.attempts]; omega
  have h2 : 5632 * s.l.task.attempts ≤ (Plan.count s.l.task s.l.task.plan true).2 := by
    rw [eT]; simp [Plan.count, Task.plan, Task.attempts]
  rw [← ht] at hd
  have hk0 : s.l.task.slots = 0 := k_two eT
  rw [← Plan.cx_plain hk0] at hp0 hq0
  rw [show 5632 * s.l.task.attempts = 2816 * s.l.task.candidates by rw [cands_two hk0]; ring] at h1 h2
  have hent := Audit.entries_meets hL hfit.ok (ht ▸ hfit.task) (fun hr => (hrd (by omega) hr).seeded) hd (ht ▸ hcls)
    s.l.task.plan pts hp0 hq0 h1 h2
  have hent' := (spec_ok _).1 (show (ok d7 : Result _) ⦃ _ ⦄ from by
    have e : batch.entries_of (some x) drawn cls pts = drawn.entries x cls pts := by simp [batch.entries_of]
    rw [← he7, e]; exact hent)
  obtain ⟨d0, d1, hd01⟩ : ∃ d0 d1, d7.val = [d0, d1] := List.length_eq_two.1 hd7
  rw [hd01] at hent'
  simp only [owned, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hent'
  obtain ⟨hd0v, hd1v⟩ := hent'
  have hr3a : s.l.audited = r3.audited := by rw [hr3]; exact haud (by omega)
  have hform : H0.l.task.rounds.getD (s.l.n + 1 - 1) [] = .sum H0.l.task.dealers [(false, m.waiting)] ::
      [.octets (H0.l.task.rounders.sort (· ≤ ·)), .toCoordinator H0.l.task.partyList [(false, 40), (true, 40)], .image (1536 * H0.l.task.attempts)] := by
    rw [show s.l.n + 1 - 1 = 3 by omega, hwait, ← ht, hfl3]
  have hready := hSP.ready x s c7 m hR hc7 hfol hland (by omega) ⟨_, hform⟩
  rw [← ht] at hmore hwait
  rw [← ht, ← hi]
  have hml : more.val.length = 3 := hmore.length_eq
  have hh := show_beside_meets hI hR hc7 hready more data (by omega) (by rw [hdata, hd01]; simp; omega)
    (b := body4 s.l.task s.l.party ((partyRole X.K).own s) r3 m) (echo := ∅) (lists := false) (spread := false) (step := .other)
    (fun e fs' dt' hsh hbf hdt' => by
      obtain ⟨n, hnk, f, ef, efs⟩ := hbf
      have he := (hsh.2 m hc7).2.2.2
      rw [show s.l.n + 1 = 4 by omega, ← ht, ← hi] at he
      refine b4_roundK hS.ok hL (ht ▸ hfit) htr hn3 ⟨S0, key0, eT⟩ (by rw [ht, hi]; exact hlen) (by rw [ht, hi]; exact hr64)
        ef (by rw [hnk, hwait]) hmore hthin ?_ ?_ ?_ ?_ efs (by rw [hdt', hdata, hd01]; rfl)
      · rw [he, ← hwait]; rfl
      · rw [hd0v, hr3a]
      · intro hr
        have := congrArg List.length hd0v
        simp only [bytes, List.length_map] at this
        rw [this, if_pos hr]
        rw [← audits_two hk0]
        exact audited_seeds_length (hrd (by omega) hr).seeded hd.within hd.card
      · rw [hd1v]; simp [body4, htries0]; rfl)
    (fun fs' ld x' s' y hbf _ ho => by
      obtain ⟨n, hnk, f, ef, efs⟩ := hbf
      obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec n)
      obtain rfl : f' = f := by simpa [e'] using ef
      have ho' := ho
      obtain ⟨⟨kept', cmn, prv, hLd, hfs', -, -⟩, -⟩ := ho'
      have hGf := hLd.fields
      rw [hfs', efs] at hGf
      obtain ⟨s1, R1, S1, ψ1, hG⟩ := b4_game_fields sp hmore hGf
      rw [← hnk]
      exact (b4_landed hG ho).1)
  have hmk : ¬ (s.l.task matches .keygen _) := by rw [eT]; simp
  rw [← party_sendAfter_eq]
  have hf := meets_party_send X.K (Q := fun ld4 z y H' => MRel .shows H0.bare H0.l.task H0.l.party z.1 H' ∧
      (∃ fs', BesideFields m.waiting more fs' ∧ MOut fs' ld4 H' y) ∧ Prog.Is z.2 (m.land (landedSums m.waiting y.r)) ∧
      Ext c7 z.2)
    (meets_weaken hh (fun _ _ h => h) fun r z v ⟨hR', fs', ld, y, hbf, hr, hv, ho, his, hext⟩ =>
      ⟨ld, y, hr, hv, hR', ⟨fs', hbf, ho⟩, his, hext⟩)
    (by omega) hmk
  refine meets_weaken hf (fun _ _ h => h) ?_
  rintro r z ⟨v, σ⟩ ⟨ld4, y, H', rfl, hv, ⟨hR', ⟨fs', hbf', hO'⟩, his, hext⟩, rfl, hk⟩
  simp only at hv
  subst hv
  obtain ⟨n, hnk, f, ef, efs⟩ := hbf'
  obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec n)
  obtain rfl : f' = f := by simpa [e'] using ef
  have hO2 := hO'
  obtain ⟨⟨kept', cmn, prv, hLd, hfs', -, -⟩, -⟩ := hO2
  have hGf := hLd.fields
  rw [hfs', efs] at hGf
  obtain ⟨s1, R1, S1, ψ1, hG⟩ := b4_game_fields sp hmore hGf
  obtain ⟨-, -, hw3⟩ := b4_landed hG hO'
  have hlen3 : s.past.length = 3 := by rw [hpl, hn3]
  have hr3' : (quietState H' y).reply 3 = s.reply 3 := by
    have e : (quietState H' y).reply 3 = H'.reply 3 := reply_cons _ _ (by omega) (by rw [hk.past]; omega)
    rw [e]; unfold Here.reply; rw [hk.past]
  refine ⟨ld4, (y.r, y.lst), rfl, rfl, ⟨mrel_quiet y hR', ?_, ?_, ?_, fun h => by omega, fun _ hr =>
      rounder_send (hrd (by omega) (by rw [← hk.kept.t, ← hk.kept.party]; exact hr)) hk hk.nu, fun _ => ?_⟩,
    his, hext, ?_, ?_, ?_, ?_, trivial, hr3', hw3⟩
  · exact ⟨hk.kept.t.trans hF.t, hk.kept.party.trans hF.party, hk.kept.attempts.trans hF.attempts, hk.kept.start.trans hF.start,
      hk.kept.sid.trans hF.sid, hk.kept.bare.trans hF.bare, hk.kept.keys.trans hF.keys, hk.kept.runs.trans hF.runs,
      hk.kept.seeds.trans hF.seeds, hk.named.trans hF.named⟩
  · show H'.l.n + 1 = 5; rw [hk.next]; omega
  · show (y.r :: H'.past).length = H'.l.n; rw [List.length_cons, hk.past, hk.next, hpl]
  · show H'.l.audited = ((quietState H' y).reply 3).audited
    rw [hk.aud.2 (by omega), hr3', haud (by omega)]
  · exact quiet_own hk (hF.t ▸ hS.k0) (by omega)
  · show ((quietState H' y).reply 4).word = y.r.word
    unfold Here.reply quietState
    simp only [List.reverse_cons, hk.past]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen3])]
    simp [hlen3]
  · show H'.l.sid = s.l.sid; exact hk.kept.sid
  · show H'.l.ditherSalt = s.l.ditherSalt; exact hk.nu
end Refine.MoulinMajorityFull.Batch
