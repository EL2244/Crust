import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStale
import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunWire
import Refine.MoulinMajorityFull.Proof.ClaimKeepsShowBelow
import Refine.MoulinMajorityFull.Proof.ClaimKeepsShowPacked
import Refine.MoulinMajorityFull.Proof.ClaimKeepsShowStop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
import Refine.MoulinMajorityFull.Proof.PartyTakesAll
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem show_chain_end (k : Kit G) {pq : QParts B W} {X : Tables} (hX : Fits k X) {rs : List (ℕ × Bytes × Bytes)}
    {os : OnState G} {r : RunOf G} {ch : Chain (DutyQ B W)} (hct : ChainTied pq k.K X rs os r ch) (pick : Pick) (f : Feed)
    (hq : Host) :
    ∃ yq c' h', ch.step (pq.run X) hq (some none) = .ok (.ended yq, c', h') ∧
      PartyQ.Fits (Stood.ended yq : Stood (DoneQ B) EndQ) c' ∧ yq ≠ .source ∧ h' = hq ∧
      (∀ w, PartyQ.leftOf c' = some w → yq = .shown) ∧
      (wireAt k X pick (.abort r.c) os.1.1 (os.1.2.2, os.2) f).1 = PartyQ.leftOf c' := by
  obtain ⟨γ, P, p, R, view, d, t, hR, hrun, hc, hJ, -, hold, hns, hsw, -, -, -, -, hsp⟩ := hct
  have hshown : ∀ y : EndQ, endKindQ (B := B) (.Err y) .disclosed → y = .shown := by
    intro y hy
    rcases y with t | _ | _ | _ | _ | _ | _
    · unfold endKindQ at hy; split at hy <;> simp_all
    all_goals first | rfl | (unfold endKindQ at hy; simp_all)
  have hsrc : ∀ (y : EndQ) (e : Halt), endKindQ (B := B) (.Err y) e → y = .source → e = .source := by
    rintro y e hy rfl; simpa [endKindQ] using hy
  rcases hJ with ⟨-, hJ⟩ | ⟨-, rest, hMH, -⟩
  · have hmir : (∃ rest, MirrorE k.K os r.c p rest) ∨ ∃ (δ : Type) (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans)
        (fin : δ → PostCommit G (Option ReadyBatch)) (rest : Last δ → Run G γ), MirrorL k.K os r.c p keep serve fin rest := by
      rcases hJ with ⟨rest, share, hM, -, -⟩ | ⟨δ, keep, fin, rest, hM, -⟩
      · exact Or.inl ⟨rest, hM⟩
      · exact Or.inr ⟨δ, keep, _, fin, rest, hM⟩
    exact end_of_mirror k hX endKindQ_err hR hshown hsrc hrun hsp.1 hc hns hsw hold hmir pick f hq
  · exact end_of_mirror_helper k hX endKindQ_err hR hshown hsrc hrun hsp.1 hc hns hsw hold ⟨rest, hMH⟩ pick f hq

theorem show_live (hR : Reach k M) {d : Drawn} {h : Party G} {y : Handle} {f : Fault} {c n : ℕ}
    {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last} {hist : List Point}
    {u : Fin 3 → Sixty} {res : (Move.ask h (.disclose y) f c : Move G).Reply × (fedQ k N fin out last).σ × List Point}
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (hn : n < M)
    (hst : ¬ Stop (Tables.of k r d) (.ask h (.disclose y) f c) u hist res.2.2)
    {q : SignerQ B W} {p : Proc G} (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hw : w.Passes k N h (.disclose y) ∧ c < 2 ^ 64 ∧
      (f.fails = true → ∀ d, Public.disclose y ≠ .start d ∧ Public.disclose y ≠ .join d))
    (hqc : q.calls < 2 ^ 39) (hdead : p.dead = false) (hy : y.1 = p.number) {rn : RunOf G}
    (hlk : p.runs.lookup y.2 = some rn) {x : ℕ × ℕ × Chain (DutyQ B W)} (hwq : q.party.waiting y.2 = some x)
    {yv : Option Bytes} {b' : Lower k last}
    (hstop : GateRun k last (Tables.of k r d) (.inl (.inr (.abort rn.c))) (t.held, feedBelow t u, []) yv (t.held, b', res.2.2))
    (hres1 : res.1 = .sent (yv.bind leaving))
    (hres2 : res.2.1 = (t.st.put h ({ p with calls := p.calls + 1 }.dropOwner rn.owner), t.held, unfeed b')) :
    (World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (.disclose y) f c) w).1 = res.1 ∧
    Tied k N fin out last (Tables.of k r d) pq (n + 1) (hist ++ res.2.2)
      (World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (.disclose y) f c) w).2 res.2.1 := by
  obtain ⟨o, fl, ch⟩ := x
  obtain ⟨hpt, hcl, hk1, hk2, hfl⟩ := (ht.procs h).2 q p hq hp
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup hlk
  obtain ⟨rr, hrr, r1, r2, r3, hct⟩ := hpt.runs y.2 o fl ch hwq
  have e0 : rr = (y.2, rn) := eq_of_fst_nodup hpt.nodup hrr hmem r1
  subst e0
  have r2' : rn.owner = o := r2
  subst r2'
  obtain ⟨τ, hτ, hto⟩ := hpt.traced (y.2, rn) hmem (by simp [hwq])
  obtain ⟨-, hl1, -⟩ := stop_post hstop
  have hact := hl1 ⟨τ, hτ, hto.1⟩
  obtain ⟨ch0, -, pts, hby, hpts⟩ := lowerAct_by k last (Tables.of k r d) _ _ _ _ _ _ hact
  have hwb := lowerBy_wireAt' k last (Tables.of k r d) ch0 (.abort rn.c) (feedBelow t u) 0
  rw [hby] at hwb
  obtain ⟨hyv, hb'⟩ := hwb
  let box : Box := ⟨u, f, w.disk h, c⟩
  have hs : q.party.host.sound = true := by
    have h1 := hpt.mem.dead
    cases e : q.party.host.sound with
    | true => rfl
    | false => rw [hdead, e] at h1; exact absurd h1 (by decide)
  have hX : Fits k (Tables.of k r d) := ⟨rfl⟩
  obtain ⟨yq, c', h', hstep, hfit, hsrc, rfl, hq4, hleft⟩ := show_chain_end k hX hct (fun n _ p => ch0 n p)
    ⟨(feedBelow t u).2.1.2, 0⟩ (q.party.host.enter box)
  have hcall := q_show_ended pq (X := Tables.of k r d) y box q hqc (hy.trans hpt.number.symm) hs hwq hstep hfit hsrc hs hq4
  have e1 : World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (.disclose y) f c) w =
      w.take h (.disclose y) (SignerQ.call pq (Tables.of k r d) (.disclose y) box q) := by
    simp only [World.move, hq]; rw [if_pos hw]; rfl
  rw [e1, hcall]
  have hq' : ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none, host := q.party.host.enter box } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps rn.owner =
      (q.entered box).party.dropSteps rn.owner :=
    dropSteps_update (q.entered box).party (r := y.2) (f := fl) (ch := ch) hwq (q.party.host.enter box)
  rw [hq']
  have hyv' : yv = PartyQ.leftOf c' := by
    simp only at hyv
    rw [hyv]; exact hleft
  refine ⟨?_, ?_⟩
  · have hfst : ∀ z, (w.take h (.disclose y) (.ok (z, { q.entered box with party := (q.entered box).party.dropSteps rn.owner }))).1 = z :=
      fun z => congrArg Prod.fst (take_keep' pq w h (.disclose y) z _ rfl (ht.fit h))
    refine (hfst _).trans ?_
    rw [hres1, hyv']
    cases PartyQ.leftOf c' <;> rfl
  · rw [hres2]
    have hz1 : ∀ y v, (match PartyQ.leftOf c' with | some w => Shown.sent (msgOf w) | none => Shown.sent none) ≠
        .started (some y) v := by
      intro y v hv; cases e : PartyQ.leftOf c' <;> rw [e] at hv <;> cases hv
    have hz2 : ∀ rb, (match PartyQ.leftOf c' with | some w => Shown.sent (msgOf w) | none => Shown.sent none) ≠
        .report rb := by
      intro rb hv; cases e : PartyQ.leftOf c' <;> rw [e] at hv <;> cases hv
    have hcall' := hcall
    rw [hq'] at hcall'
    have hgood : ∀ z ∈ hist ++ res.2.2, ¬ Bad (Tables.of k r d) z := fun z hz =>
      (List.mem_append.1 hz).elim (ht.good z) (fun hz' hb => hst ⟨rfl, Or.inr (Or.inl ⟨z, hz', hb⟩)⟩)
    have hled : LedgerTied k (Tables.of k r d) (t.st.put h ({ p with calls := p.calls + 1 }.dropOwner rn.owner)) t.held t.state
        (w.take h (.disclose y) (.ok ((match PartyQ.leftOf c' with | some w => Shown.sent (msgOf w) | none => Shown.sent none),
          { q.entered box with party := (q.entered box).party.dropSteps rn.owner }))).2 := by
      rw [take_keep' pq w h _ _ _ rfl (ht.fit h)]
      have hlg : ({ w with
            proc := update w.proc h (some { q.entered box with party := (q.entered box).party.dropSteps rn.owner })
            calls := update w.calls h (w.calls h + 1)
            log := ⟨h, (w.started h).1, (w.started h).2, .disclose y,
              (match PartyQ.leftOf c' with | some w => Shown.sent (msgOf w) | none => Shown.sent none), w.disk h⟩ :: w.log } :
          World (partyQ pq) (Tables.of k r d)).ledger = w.ledger := by
        rw [ledger_cons w _ _ rfl]
        show Ledger.step (Tables.of k r d) w.ledger _ = w.ledger
        simp only [Ledger.step]
        exact files_same' w.ledger _ (by rw [ht.ledger.disks])
      have hap := aprr_of ht.ledger (hsp_put (p1 := { p with calls := p.calls + 1 }.dropOwner rn.owner) hp (fun _ h => h)
        (fun b rd hb => by simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb; exact hb) rfl) (congrArg Ledger.approved hlg) (congrArg Ledger.runs hlg) rfl
      apply LedgerTied.congr ht.ledger (hap := hap.1) (hrr := hap.2)
      all_goals first | rfl | (rw [hlg]) | skip
      intro h' hne
      try rw [hlg]
      refine ht.ledger.grants h' ?_
      by_cases e : h' = h
      · intro h0; rw [e, hq] at h0; cases h0
      · simpa [update_of_ne e] using hne
    have hA : Apart t.below := ht.apart
    obtain ⟨hA', hN', hF⟩ := wire_framed k (Tables.of k r d) (fun n _ p => ch0 n p) hA ht.runsIn (.abort rn.c)
      ⟨(feedBelow t u).2.1.2, 0⟩
    obtain ⟨ws1, ws2, -, -, ws5, -⟩ := wire_stop_state k (Tables.of k r d) (fun n _ p => ch0 n p) (s := t.below) rn.c
      ⟨(feedBelow t u).2.1.2, 0⟩
    have wsr := wire_stop_runs k (Tables.of k r d) (fun n _ p => ch0 n p) (s := t.below) rn.c ⟨(feedBelow t u).2.1.2, 0⟩
    simp only at hb'
    subst hb'
    refine tied_below (t := ((t.st.put h ({ p with calls := p.calls + 1 }.dropOwner rn.owner), t.held, t.2.2) :
      Beside k N fin out last)) (tied_word (ht := ht) (x := .disclose y)
      (q' := { q.entered box with party := (q.entered box).party.dropSteps rn.owner })
      (p' := { p with calls := p.calls + 1 }.dropOwner rn.owner) (hh := fun z hz => List.mem_append_left _ hz) (hq := hq) (hp := hp) (hf := rfl)
      (hro := rfl)
      (hready := readyTied_drop pq (by exact ht.ready h q p hq hp) rn.owner)
      (happ := (approvedTied_drop (approvedTied_enter (ht.approvals h q p hq hp) box (p.calls + 1)) hpt.runs hpt.nodup
        rn.owner).mono (fun z hz => List.mem_append_left _ hz) rfl)
      (hoapp := fun _ _ _ _ _ _ ha => ha.mono (fun z hz => List.mem_append_left _ hz) rfl) (hcalls := rfl) (hkg := ⟨Nat.le_succ_of_le hk1, Nat.le_succ_of_le hk2⟩)
      (hpt := procTied_drop (procTied_enter (s' := t.st.put h ({ p with calls := p.calls + 1 }.dropOwner rn.owner)) hpt box
        hfl.symm ⟨rfl, rfl, rfl⟩ (p.calls + 1)) rn.owner)
      (hoth := fun _ _ _ _ _ _ hpt1 => procTied_congr hpt1 ⟨rfl, rfl, rfl⟩) (hd := ⟨rfl, rfl, rfl, rfl⟩) (hled := hled)
      (hgood := hgood) (hz := hz1) (htitles := ht.titles) (hzr := hz2)
      (hhost := hosted_drop (ht.hosted h p hp) rn.owner)
      (htakes := takes_call _ q pq (.disclose y) box (ht.takes h q hq) _ hcall')
      (hbd := Or.inr (PartyQ.bounded_dropSteps (ht.bounded h q hq) rn.owner))
      (hwait := fun x hx => by
        show (q.party.waiting x).isSome = true
        cases e : q.party.waiting x with
        | some v => rfl
        | none =>
          exfalso
          simp only [PartyQ.dropSteps] at hx
          simp [e] at hx)
      (hlinks := ⟨fun e he => by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1,
        fun b rd hb => by simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb; exact hb⟩))
      _ rn.c ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hF
    · exact hN'
    · show (wireAt k (Tables.of k r d) (fun n _ p => ch0 n p) (.abort rn.c) t.below.1.1 (t.below.1.2.2, t.below.2)
        ⟨(feedBelow t u).2.1.2, 0⟩).2.1.1.links.length = _
      rw [ws1]; simp [Beside.wires, Beside.below]
    · intro l hl
      change (wireAt k (Tables.of k r d) (fun n _ p => ch0 n p) (.abort rn.c) t.below.1.1 (t.below.1.2.2, t.below.2)
        ⟨(feedBelow t u).2.1.2, 0⟩).2.1.1.links[rn.c]? = some l at hl
      rw [ws1] at hl
      simp only [List.getElem?_modify, if_true] at hl
      cases e : t.below.1.1.links[rn.c]? with
      | none => rw [e] at hl; cases hl
      | some x => rw [e] at hl; cases hl; rfl
    · intro h' p' hp'
      obtain ⟨-, hL2, hL3⟩ := ht.linksOnce
      by_cases e : h' = h
      · subst e
        have : p' = { p with calls := p.calls + 1 }.dropOwner rn.owner := by
          simpa [Beside.st, St.put] using hp'.symm
        subst this
        refine ⟨fun e' he' hc' => ?_, fun b rd hb hc' => ?_⟩
        · simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he'
          obtain ⟨he1, -, he3⟩ := he'
          obtain ⟨-, rfl⟩ := hL2 h' p h' p hp hp e' he1 (y.2, rn) hmem hc'
          exact he3 rfl
        · simp only [Proc.dropOwner] at hb
          rw [lookup_drop'] at hb
          split_ifs at hb
          exact hL3 h' p h' p hp hp (y.2, rn) hmem b rd hb hc'.symm
      · have hp2 : t.st.procs h' = some p' := by simpa [Beside.st, St.put, update_of_ne e] using hp'
        refine ⟨fun e' he' hc' => ?_, fun b rd hb hc' => ?_⟩
        · exact e (hL2 h' p' h p hp2 hp e' he' (y.2, rn) hmem hc').1
        · exact hL3 h p h' p' hp hp2 (y.2, rn) hmem b rd hb hc'.symm
    · show WireTied _ _ (wireAt k (Tables.of k r d) (fun n _ p => ch0 n p) (.abort rn.c) t.below.1.1 (t.below.1.2.2, t.below.2)
        ⟨(feedBelow t u).2.1.2, 0⟩).2.1.1
      rw [ws1]
      exact ⟨ht.wire.committees, by simp only [List.length_modify]; exact ht.wire.links, ht.wire.traces, ht.wire.recs,
        ht.wire.recsOf⟩
    · exact ws2
    · exact coreBare_wire k (Tables.of k r d) (fun n _ p => ch0 n p) ht.coreBare (.abort rn.c) ⟨(feedBelow t u).2.1.2, 0⟩
    · exact hA'
    · exact wsr
    · show (wireAt k (Tables.of k r d) (fun n _ p => ch0 n p) (.abort rn.c) t.below.1.1 (t.below.1.2.2, t.below.2)
        ⟨(feedBelow t u).2.1.2, 0⟩).2.1.1.stored = _
      rw [ws1]
      try rfl
    · exact congrArg (fun z => z.2.2) ws5
    · exact congrArg (fun z => z.1.pk) ws5
    · show (wireAt k (Tables.of k r d) (fun n _ p => ch0 n p) (.abort rn.c) t.below.1.1 (t.below.1.2.2, t.below.2)
        ⟨(feedBelow t u).2.1.2, 0⟩).2.1.1.links = _
      rw [ws1]; rfl
    · exact ws5
end Refine.MoulinMajorityFull
