import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyBeside
open Refine.MoulinMajorityFull.Batch.Party
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem mrel_quiet {s : Stage} {bare : Bool} {t : MoulinMajority.Task G} {i : Party G} {x : link.Link} {H : Here G} (y : Landing G)
    (h : MRel s bare t i x H) : MRel s bare t i x (quietState H y) := by
  obtain ⟨⟨hL, hn, hb, hsl⟩, ht, hi, hst, hfit, hA, hS, hr, htr, hlen, hk⟩ := h
  exact ⟨⟨⟨hL.group, hL.place, hL.keys, hL.sid, hL.digest, hL.round, hL.runs, hL.erased, hL.early, hL.seeds, hL.mode,
    hL.showing⟩, hn, hb, hsl⟩, ht, hi, hst, hfit, hA.keep rfl rfl rfl rfl rfl,
    fun hd f hf => ShowArcs.keep (hS hd f hf) rfl rfl rfl rfl, hr, htr, hlen, hk⟩

omit X in
theorem reply_cons (H : Here G) (r : Broadcast G) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ H.past.length) :
    ({ H with past := r :: H.past } : Here G).reply j = H.reply j := by
  unfold Here.reply
  simp only [List.reverse_cons]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]

variable {H0 : Here G} (hS : Start H0)
include hS

theorem party_shows_law : ShowLaw link.Link.Insts.Moulin_majority_fullPrepRunning (·.line) (partyRole X.K) (At H0) H0.l.task H0.l.party
    true wordOf DyAt rOf := by
  intro n x s c m hAt h5 h10 hc hfol' hland hfl b hb
  have hfol := hfol' rfl
  obtain rfl := hb rfl
  obtain ⟨hR, hF, hn, hpl, -, hrd, haud⟩ := hAt
  have hl : Stage.shows ≠ .committed := by decide
  have hI := partyRunning (X := X) hS.ok .shows hl H0.bare H0.l.task H0.l.party
  have hSP := partyShowParty (X := X) hS.ok .shows hl H0.bare H0.l.task H0.l.party (fun _ _ => rfl)
  have hform : H0.l.task.rounds.getD (s.l.n + 1 - 1) [] = [.sum H0.l.task.dealers [(false, m.waiting)]] := by
    rw [hn]; exact hfl
  have hready := hSP.ready x s c m hR hc hfol hland (by omega) ⟨[], hform⟩
  have hh := show_meets hI hR hc hready (b := showBody H0.l.task H0.l.party ((partyRole X.K).own s) n m) (echo := ∅)
    (lists := false) (spread := false) (step := .other)
    (fun e fs' dt' hsh hb hd => hSP.round s m.waiting e fs' dt' _ ⟨x, hR⟩ hform hb hd (by
      rw [(hsh.2 m hc).2.2.2, showBody, hn]; rfl) rfl)
    (fun fs' ld _ s' y hb _ ho => party_sums m.waiting fs' ld s' y hb ho)
  have hmk : ¬ (s.l.task matches .keygen _) := by rw [hR.2.1]; exact hS.notMake
  have hf := meets_party_send X.K (Q := fun (_ : Unit) z y H' => MRel .shows H0.bare H0.l.task H0.l.party z.1 H' ∧
      Prog.Is z.2 (m.land (landedSums m.waiting y.r)) ∧ Ext c z.2)
    (meets_weaken hh (fun _ _ h => h) fun r z v ⟨hR', _, _, y, _, hr, hv, _, his, hext⟩ => ⟨(), y, hr, hv, hR', his, hext⟩)
    (by omega) hmk
  refine meets_weaken hf (fun _ _ h => h) ?_
  rintro r z ⟨v, σ⟩ ⟨d, y, H', rfl, hv, ⟨hR', his, hext⟩, rfl, hk⟩
  simp only at hv
  subst hv
  have hlen : s.past.length = s.l.n := hpl
  refine ⟨⟨mrel_quiet y hR', ?_, ?_, ?_, (fun h => by omega), fun h3 hr => rounder_send (hrd (by omega) (by rw [← hk.kept.t, ← hk.kept.party]; exact hr)) hk hk.nu,
    fun _ => ?_⟩, rfl, _, rfl, his, hext, ?_, ?_, (fun _ _ => trivial), ?_⟩
  · exact ⟨hk.kept.t.trans hF.t, hk.kept.party.trans hF.party, hk.kept.attempts.trans hF.attempts, hk.kept.start.trans hF.start,
      hk.kept.sid.trans hF.sid, hk.kept.bare.trans hF.bare, hk.kept.keys.trans hF.keys, hk.kept.runs.trans hF.runs,
      hk.kept.seeds.trans hF.seeds, hk.named.trans hF.named⟩
  · show H'.l.n + 1 = n + 1; rw [hk.next]; omega
  · show (y.r :: H'.past).length = H'.l.n; rw [List.length_cons, hk.past, hk.next, hlen]
  · show H'.l.audited = ((quietState H' y).reply 3).audited
    rw [hk.aud.2 (by omega), haud (by omega)]
    have e : (quietState H' y).reply 3 = H'.reply 3 := reply_cons _ _ (by omega) (by rw [hk.past]; omega)
    rw [e]; unfold Here.reply; rw [hk.past]
  · exact quiet_own hk (hF.t ▸ hS.k0) (by omega)
  · show ((quietState H' y).reply 4).word = (s.reply 4).word
    have e : (quietState H' y).reply 4 = H'.reply 4 := reply_cons _ _ (by omega) (by rw [hk.past]; omega)
    rw [e]; unfold Here.reply; rw [hk.past]
  · show (quietState H' y).reply 3 = s.reply 3
    have e : (quietState H' y).reply 3 = H'.reply 3 := reply_cons _ _ (by omega) (by rw [hk.past]; omega)
    rw [e]; unfold Here.reply; rw [hk.past]
end Refine.MoulinMajorityFull.Batch
