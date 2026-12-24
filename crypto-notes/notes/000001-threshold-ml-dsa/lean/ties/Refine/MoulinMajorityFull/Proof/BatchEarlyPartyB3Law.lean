import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyAudit
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyB3
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyB3Cut
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyB3Field
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyShows
open Refine.MoulinMajorityFull.Batch.Party Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem early_loop0_empty (hd : Slice (alloc.vec.Vec U8)) (h : hd.val = []) :
    batch.early_loop0 { start := 0#usize, «end» := Slice.len hd } hd (alloc.vec.Vec.new field.Fq) ⦃ dy => dy.val = [] ⦄ := by
  unfold batch.early_loop0
  refine Fips.range_loop _ 0 (fun _ s => s = alloc.vec.Vec.new field.Fq) _ _ _ (by simp [Slice.len, h]) (by simp) rfl ?_ ?_
  · intro i _ _ _ hi; omega
  · intro it s e hs; subst hs; simp only [batch.early_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩

variable {H0 : Here G} (hS : Start H0)
include hS

theorem party_b3_law (cls : params.Params) (hcls : ClassReads cls (G.params H0.l.task.committee)) :
    Beside3Law link.Link.Insts.Moulin_majority_fullPrepRunning (·.line) (partyRole X.K) (At H0) H0.l.task H0.l.party true cls none
      Party.sidOf nuOf DyAt 0 rOf := by
  intro x s c3 m more data a2 a3 pts count o1 v6 v7 sz pts0 c0 hAt hsz hmade hdt hc3 hfol' hland hwait hmore hthin hdata
    hrid hnu hcount hlink hv6 hv7
  have hfol := hfol' rfl
  obtain ⟨hR, hF, hn, hpl, -, hrd, -⟩ := hAt
  have hR0 := hR
  obtain ⟨⟨hL, hn0, hbare, hsl⟩, ht, hi, hst, hfit, hA, hSA, hr64, htr, hlen, hk64⟩ := hR0
  have hn2 : s.l.n = 2 := by omega
  have big := showUsizeBig
  have hl : Stage.shows ≠ .committed := by decide
  have hI := partyRunning (X := X) hS.ok .shows hl H0.bare H0.l.task H0.l.party
  have hSP := partyShowParty (X := X) hS.ok .shows hl H0.bare H0.l.task H0.l.party (fun _ _ => rfl)
  have hb : ∃ S key, s.l.task = .batch S key s.l.task.attempts := by rw [ht]; exact hS.batch
  have hF3 := b3_fields htr hn2 hb
  have hfl2 : s.l.task.rounds.getD 2 [] = [.sum s.l.task.dealers [(false, s.l.task.plan.signs)], .echo "dealt" s.l.task.partyList s.l.task.partyList,
      .toCoordinator (s.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * s.l.task.attempts)], .word 64] := by
    have e := hF3; simp only [Here.staged, Link.fields, htr, hn2, if_true] at e; exact e
  obtain ⟨S0, key0, eT⟩ := hb
  have hK : s.l.task.attempts ≤ 32 := by have h := hfit.task; rw [← ht, eT] at h; exact h.2.2.2.2.1
  have hnewE : s.l.task.receivers = ∅ := by rw [eT]; simp [Task.receivers]
  have ho1 : o1 = some x := by
    have hl' : (ok (some x) : Result (Option link.Link)) = ok o1 := hlink
    have h' : (ok (some x) : Result (Option link.Link)) ⦃ v => v = some x ⦄ := (spec_ok _).2 rfl
    rw [hl'] at h'; have h'' := (spec_ok _).1 h'; exact h''
  subst ho1
  have ha2 : bytes a2.val = s.l.sid := by
    obtain ⟨r0, er0, hr0⟩ := hI.sid x s hR
    have e2 : (ok r0 : Result (Std.Array U8 64#usize)) = ok a2 := er0.symm.trans hrid
    have h' : (ok r0 : Result (Std.Array U8 64#usize)) ⦃ v => bytes v.val = s.l.sid ⦄ := (spec_ok _).2 hr0
    rw [e2] at h'; have h'' := (spec_ok _).1 h'; exact h''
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
  have hfield := b3_field_spec (X := X) hL hS.ok (ht ▸ hfit.task) hnewE (ht ▸ hS.k0) hK (hrd (by omega)) (ht ▸ hcls) ha2 hnu hp0 hq0 h1 h2
    (by rw [hcount, ht])
  rw [← ht] at hv6
  have hv6' := (spec_ok _).1 (hv6 ▸ hfield)
  have hform : H0.l.task.rounds.getD (s.l.n + 1 - 1) [] = .sum H0.l.task.dealers [(false, m.waiting)] ::
      [.echo "dealt" H0.l.task.partyList H0.l.task.partyList, .toCoordinator (H0.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * H0.l.task.attempts)], .word 64] := by
    rw [show s.l.n + 1 - 1 = 2 by omega, hwait, ← ht, hfl2]
  have hready := hSP.ready x s c3 m hR hc3 hfol hland (by omega) ⟨_, hform⟩
  rw [← ht] at hmore hwait
  rw [← ht, ← hi]
  have hml : more.val.length = 3 := hmore.length_eq
  have hh := show_beside_meets hI hR hc3 hready more data (by omega) (by rw [hdata]; simp; omega)
    (b := { sum := (showBody s.l.task s.l.party ((partyRole X.K).own s) 3 m).sum, toCoordinator := s.l.task.plan.roundingMessage s.l.task s.l.party ((partyRole X.K).own s) })
    (echo := s.l.task.parties) (lists := false) (spread := false) (step := .other)
    (fun e fs' dt' hsh hbf hd => by
      obtain ⟨n, hnk, f, ef, efs⟩ := hbf
      have he := (hsh.2 m hc3).2.2.2
      rw [show s.l.n + 1 = 3 by omega, ← ht, ← hi] at he
      refine b3_roundK hS.ok hL (ht ▸ hfit) htr hn2 ⟨S0, key0, eT⟩ (by rw [ht, hi]; exact hlen) (by rw [ht, hi]; exact hr64)
        (fun hb' => by rw [ht, hi]; exact hk64 (hbare ▸ hb')) ef (by rw [hnk, hwait]) hmore hthin ?_ hv6' efs (by rw [hd, hdata])
      rw [he, ← hwait]; rfl)
    (fun fs' ld x' s' y hbf _ ho => by
      obtain ⟨n, hnk, f, ef, efs⟩ := hbf
      obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec n)
      obtain rfl : f' = f := by simpa [e'] using ef
      have ho' := ho
      obtain ⟨⟨kept', cmn, prv, hLd, hfs', -, -⟩, -⟩ := ho'
      have hGf := hLd.fields
      rw [hfs', efs] at hGf
      obtain ⟨s1, S1, T1, R1, ψ1, hG⟩ := b3_game_fields sp hmore hGf
      rw [← hnk]
      exact (b3_landed hG ho).1)
  have htries0 : s.l.task.attempts ≠ 0 := by
    have h := hfit.task; rw [← ht, eT] at h; have h4 : 4 ≤ s.l.task.attempts := h.2.2.2.1; omega
  have hh2 := meets_learns hh (head3_audit (X := X.toTables) _ _ _ _ _ s hn2 htries0 x.line)
  have hmk : ¬ (s.l.task matches .keygen _) := by rw [eT]; simp
  have hf := meets_party_send X.K (Q := fun ld3 z y H' => MRel .shows H0.bare H0.l.task H0.l.party z.1 H' ∧
      (∃ fs', BesideFields m.waiting more fs' ∧ MOut fs' ld3 H' y) ∧ Prog.Is z.2 (m.land (landedSums m.waiting y.r)) ∧
      Ext c3 z.2 ∧ AuditAt X.toTables s.l.task H'.l.sid y)
    (meets_weaken hh2 (fun _ _ h => h) fun r z v ⟨⟨hR', fs', ld, y, hbf, hr, hv, ho, his, hext⟩, hau⟩ =>
      ⟨ld, y, hr, hv, hR', ⟨fs', hbf, ho⟩, his, hext, hau y hv⟩)
    (by omega) hmk
  refine meets_weaken hf (fun _ _ h => h) ?_
  rintro r z ⟨v, σ⟩ ⟨ld3, y, H', rfl, hv, ⟨hR', ⟨fs', hbf', hO'⟩, his, hext, hau⟩, rfl, hk⟩
  simp only at hv
  subst hv
  obtain ⟨n, hnk, f, ef, efs⟩ := hbf'
  obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec n)
  obtain rfl : f' = f := by simpa [e'] using ef
  have hO2 := hO'
  obtain ⟨⟨kept', cmn, prv, hLd, hfs', -, -⟩, -⟩ := hO2
  have hGf := hLd.fields
  rw [hfs', efs] at hGf
  obtain ⟨s1, S1, T1, R1, ψ1, hG⟩ := b3_game_fields sp hmore hGf
  obtain ⟨-, hzero, ⟨dr, edr, hdr⟩, ⟨hd, ehd, hhd⟩⟩ := b3_landed hG hO'
  obtain ⟨hserv, haud, hrows⟩ := hau
  have hlen2 : s.past.length = 2 := by rw [hpl, hn2]
  refine ⟨⟨mrel_quiet y hR', ?_, ?_, ?_, fun h => by omega, fun _ hr =>
      rounder_send (hrd (by omega) (by rw [← hk.kept.t, ← hk.kept.party]; exact hr)) hk hk.nu, fun _ => ?_⟩,
    ld3, (y.r, y.lst), rfl, rfl, his, hext, ?_, ?_, ?_, ?_, ?_, ⟨dr, edr, ?_, ?_, ?_⟩, ⟨hd, fun _ => 0, ehd, trivial, ?_⟩⟩
  · exact ⟨hk.kept.t.trans hF.t, hk.kept.party.trans hF.party, hk.kept.attempts.trans hF.attempts, hk.kept.start.trans hF.start,
      hk.kept.sid.trans hF.sid, hk.kept.bare.trans hF.bare, hk.kept.keys.trans hF.keys, hk.kept.runs.trans hF.runs,
      hk.kept.seeds.trans hF.seeds, hk.named.trans hF.named⟩
  · show H'.l.n + 1 = 4; rw [hk.next]; omega
  · show (y.r :: H'.past).length = H'.l.n; rw [List.length_cons, hk.past, hk.next, hpl]
  · show H'.l.audited = ((quietState H' y).reply 3).audited
    rw [hk.aud.1 hn2]
    congr 1
    unfold Here.reply quietState
    simp only [List.reverse_cons, hk.past]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen2])]
    simp [hlen2]
  · exact quiet_own hk (hF.t ▸ hS.k0) (by omega)
  · show H'.l.ditherSalt = s.l.ditherSalt; exact hk.nu
  · show H'.l.sid = s.l.sid; exact hk.kept.sid
  · show y.r = (quietState H' y).reply 3
    unfold Here.reply quietState
    simp only [List.reverse_cons, hk.past]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen2])]
    simp [hlen2]
  · intro n' hn'; exact hzero n' (by rw [hnk, hwait]; exact hn')
  · show Audit.Served (X.gOf "audit" [H'.l.sid, bytes dr.val]) s.l.task.audits s.l.task.candidates 0
    rw [hdr, audits_two (ht ▸ hS.k0), cands_two (ht ▸ hS.k0)]; exact served_of_audit hK hserv
  · show y.r.audited = _; rw [hdr]; exact haud
  · show y.r.rows = _; rw [hdr]; exact hrows
  · exact spec_mono (early_loop0_empty hd hhd) fun dy hdy => by rw [hdy]; exact ⟨rfl, fun i h => absurd h (by simp)⟩
end Refine.MoulinMajorityFull.Batch
