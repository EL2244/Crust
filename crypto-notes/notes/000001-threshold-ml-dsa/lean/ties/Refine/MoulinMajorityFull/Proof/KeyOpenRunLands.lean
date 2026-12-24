import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsBase
import Refine.MoulinMajorityFull.Proof.ReshareLate
open MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem KeygenAt.next {ρ n : ℕ} {H H' : Here G} {sp : Bool} {y : Landing G} (hK : KeygenAt H ρ n) (hf : HeadFrame H H' sp y)
    (tk : ℕ) (p : List (Broadcast G)) :
    KeygenAt { H' with l := { H'.l with taken := tk }, past := p } ρ (n + 1) := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := hK
  refine ⟨hf.t.trans a, by simp only; rw [hf.next, hf.n, b], hf.attempts.trans c, hf.bare.trans d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show H'.l.party ∈ H'.l.task.parties; rw [hf.party, hf.t]; exact e
  · show ∀ j ∈ H'.l.task.partyList, j ≠ H'.l.party → (H'.keys j).length = 64
    rw [hf.party, hf.t, hf.keys]; exact f
  · show H'.l.task.Ok; rw [hf.t]; exact g
  · show NewPoints H'.l.task; rw [hf.t]; exact h
  · show Small H'.l.task; rw [hf.t]; exact i
  · show (H'.seeds.flatten ++ (H'.l.task.partners H'.l.party).flatMap H'.runs).length ≤ Usize.max
    rw [hf.seeds, hf.t, hf.party, hf.runs]; exact j

omit X in
theorem landsLate_of_head {L : Type} {X : Tables} {K : Kem} {line : L → Line}
    {c : Result (core.result.Result Received End × L)} {H : Here G} {l0 : Line} (keep : OutputShares) (s : Outgoing G OutputShares)
    {Q' : Received → L → Here G → Landing G → Prop}
    (hh : Meets X line endKind c ((Here.sendHead (s.body keep) s.echo s.lists s.spread s.step).run H) l0
      (fun t x' v => ∃ ld y, t = .Ok ld ∧ v.1 = .done y ∧ Q' ld x' v.2 y ∧ 2 ≤ y.n ∧ ¬ (y.n = 22 ∧ v.2.l.task matches .keygen _)))
    (hk : ∀ ld x' H'' y, Q' ld x' H'' y → H''.l.task.slots = 0) :
    LandsLate (partyRole K) keep line X c s H l0 (fun ld x' r l H' => ∃ y H'' tk, Q' ld x' H'' y ∧ r = y.r ∧ l = y.lst ∧
      H' = { H'' with l := { H''.l with taken := tk }, past := y.r :: H''.past }) := by
  unfold LandsLate lateRound Meets at *
  intro hg
  rw [StateT.run_bind, ExceptT.run_bind] at hg ⊢
  rw [send_prog] at hg ⊢
  rw [LawfulMonad.bind_assoc] at hg ⊢
  rw [pointsAsked_bind] at hg
  have hh := hh fun z hz => hg z (List.mem_append_left _ hz)
  rw [exec_bind]
  simp only [partyRole] at hg ⊢
  rcases he : exec X ((Here.sendHead (s.body keep) s.echo s.lists s.spread s.step).run H).run l0 with
    ⟨(h | ⟨v, s1⟩) | _ | _, l1⟩ <;> rw [he] at hh
  · simp only
    obtain ⟨t, L', hc, hl, hk⟩ := hh
    exact ⟨t, L', hc, hl, hk⟩
  · obtain ⟨t, x', hc, hl, ld, y, rfl, rfl, hQ, h2', h22'⟩ := hh
    simp only
    rw [party_quiet K y s1 h2' h22', show s1.l.task.receives y.n s1.received (s1.l.received y.x) = s1.received by
      rw [Task.hands_plain (hk _ _ _ _ hQ), if_neg (by omega)]]
    simp only [map_pure, pure_bind, Except.map, StateT.run_pure, ExceptT.run_pure, exec_pure]
    exact ⟨_, x', hc, hl, ld, _, rfl, rfl, y, s1, _, hQ, rfl, rfl, rfl⟩
  · exact hh
  · trivial

theorem landsLate_party (hok : G.Ok) {ρ n : ℕ} {keep : OutputShares} {x : link.Link} {H : Here G}
    (hx : LinkRel .committed x H) (hK : KeygenAt H ρ n) (h2 : 2 ≤ n) (h22 : n ≠ 22)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} (s : Outgoing G OutputShares)
    (hF : LinkRoundK .committed fs dt H (s.body keep) s.echo s.lists s.spread s.step) :
    LandsLate (partyRole X.K) keep (·.line) X.toTables (link.Link.Insts.Moulin_majority_fullPrepRunning.carry x fs dt) s H x.line
      (fun ld x' r l H' => LinkRel .committed x' H' ∧ KeygenAt H' ρ (n + 1) ∧ H'.l.party = H.l.party ∧ H'.l.task = H.l.task ∧
        H'.l.sid = H.l.sid ∧ (∃ c, H'.past = c :: H.past) ∧ x'.passed = x.passed ∧ x'.keys = x.keys ∧
        H'.report = H.report ∧ ∃ y H'', SendOut fs ld H'' y ∧ HeadFrame H H'' s.spread y ∧ H''.l.last = s.body keep ∧ r = y.r ∧ l = y.lst) := by
  obtain ⟨hl, hn, hb, hsl⟩ := hx
  obtain ⟨⟨hFl, hFo, hfit, ht, hnp, hs⟩, htf⟩ := hF
  have hh := Link.send_kept_spec hok hl hn ht hnp hs hFl hFo hfit htf hsl
  have hh' := meets_weaken hh (fun _ _ h => h) (R' := fun t x' v => ∃ ld y, t = .Ok ld ∧ v.1 = .done y ∧
      (LinkIs x' v.2 .committed ∧ ShortLine x'.line ∧ SendOut fs ld v.2 y ∧ HeadFrame H v.2 s.spread y ∧
        v.2.l.last = s.body keep ∧ x'.passed = x.passed ∧ x'.keys = x.keys) ∧ 2 ≤ y.n ∧
        ¬ (y.n = 22 ∧ v.2.l.task matches .keygen _)) (by
    rintro t x' v ⟨hL, hS, ld, y, rfl, hv, hO, hf, -, hk⟩
    refine ⟨ld, y, rfl, hv, ⟨hL, hS, hO, hf, hk.last, hk.passed, hk.keys⟩, by rw [hf.n, hK.count]; exact h2, ?_⟩
    rintro ⟨e, -⟩
    exact h22 (by rw [← hK.count, ← hf.n, e]))
  rw [show link.Link.Insts.Moulin_majority_fullPrepRunning.carry x fs dt = x.exchange fs dt from rfl]
  refine meets_weaken (landsLate_of_head (K := X.K) (Q' := fun ld x' H'' y => LinkIs x' H'' .committed ∧ ShortLine x'.line ∧
    SendOut fs ld H'' y ∧ HeadFrame H H'' s.spread y ∧ H''.l.last = s.body keep ∧ x'.passed = x.passed ∧
      x'.keys = x.keys) keep s hh' fun _ _ _ _ q => q.2.2.2.1.t ▸ hK.zero)
    (fun _ _ h => h) ?_
  rintro t x' v ⟨d, w, rfl, hv, y, H'', tk, ⟨hL, hS, hO, hf, hla, hpa, hke⟩, hr, hl', e⟩
  refine ⟨d, w, rfl, hv, ⟨?_, ?_, hb.symm ▸ ?_, hS⟩, ?_, ?_, ?_, ?_, ⟨y.r, ?_⟩, hpa, hke, ?_, y, H'', hO, hf, hla, hr, hl'⟩
  · rw [e]; exact hL.taken_past tk _
  · rw [e]; show H''.l.n ≠ 0; rw [hf.next]; omega
  · rw [e]; exact hf.bare
  · rw [e]; exact hK.next hf tk _
  · rw [e]; exact hf.party
  · rw [e]; exact hf.t
  · rw [e]; exact hf.sid hn
  · rw [e]; show y.r :: H''.past = y.r :: H.past; rw [hf.past]
  · rw [e]; exact hf.report

omit X in
theorem link_noted {s : Stage} {x : link.Link} {H : Here G} (hR : LinkRel s x H) (c : U32) (hc : c.val < 64)
    (o : core.result.Result Unit End) :
    ∃ x', link.Link.Insts.Moulin_majority_fullPrepRunning.noted x c o = ok (o, x') ∧ LinkRel s x' H ∧ x'.line = x.line ∧
      x'.passed = ⟨x.passed.bv ||| LinkMath.bitOf o.ok? c.val⟩ ∧ x'.keys = x.keys := by
  obtain ⟨hx, hn, hb, hsl⟩ := hR
  obtain ⟨r, hr, h1, h2⟩ := spec_imp_exists (link.Link.note_spec x c hc o)
  refine ⟨r.2, ?_, ?_, ?_, by rw [h2], by rw [h2]⟩
  · show link.Link.note x c o = _
    rw [hr, ← h1]
  · rw [h2]
    exact ⟨⟨hx.group, hx.place, hx.keys, hx.sid, hx.digest, hx.round, hx.runs, hx.erased, hx.early, hx.seeds, hx.mode,
      hx.showing⟩, hn, hb, hsl⟩
  · rw [h2]

end Refine.MoulinMajorityFull
