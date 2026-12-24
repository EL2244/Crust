import Refine.MoulinMajorityFull.Proof.ClaimKeepsDrop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyFramed
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRespond
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyTrace
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartHedge
import Refine.MoulinMajorityFull.Proof.JoinFrame
import Refine.MoulinMajorityFull.Proof.JoinReplyKeeps
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

theorem readyTied_moved {X : Tables} {pq : QParts B W} {d : Hosts G} {s s' : OnState G} {o : Option ℕ} {p : Proc G}
    {q : SignerQ B W} (hF : Framed o s s') (hN : NamesIn s)
    (hc : ∀ b rd, p.ready.lookup b = some rd → o ≠ some rd.c) (hr : ReadyTied X pq d s p q) : ReadyTied X pq d s' p q := by
  refine ⟨fun b rb hb => ?_, hr.2⟩
  obtain ⟨rd, h1, h2, h3, ⟨H, keep, pool, hE, h4⟩, h5⟩ := hr.1 b rb hb
  exact ⟨rd, h1, h2, h3, ⟨H, keep, pool, Framed.endedL hF hN (hc b rd h1) hE, h4⟩, h5⟩

theorem readyTied_traces_at {X : Tables} {pq : QParts B W} {d d' : Hosts G} {os : OnState G} {p : Proc G}
    {q : SignerQ B W} (hr : ReadyTied X pq d os p q)
    (ht : ∀ b rd, p.ready.lookup b = some rd → d'.traces[rd.c]? = d.traces[rd.c]?) : ReadyTied X pq d' os p q := by
  refine ⟨fun b rb hb => ?_, hr.2⟩
  obtain ⟨rd, h1, h2, h3, h4, τ, hτ, h5⟩ := hr.1 b rb hb
  exact ⟨rd, h1, h2, h3, h4, τ, by rw [ht b rd h1]; exact hτ, h5⟩

theorem ledgerTied_state {P : Program G} {s : St G} {d : Hosts G} {st st' : State G} {w : World P X}
    (hL : LedgerTied k X s d st w) (hrecs : st'.stored = st.stored) (hwaves : st'.sessions = st.sessions)
    (hruns : ∀ e ∈ st.runs, ∃ e' ∈ st'.runs, e'.transcript.task = e.transcript.task) : LedgerTied k X s d st' w := by
  refine { hL with
    recs := by rw [hrecs]; exact hL.recs
    shares := by rw [hrecs]; exact hL.shares
    phases := by rw [hrecs, hwaves]; exact hL.phases
    made := fun h a r hr ho x hx hx2 => ?_
    reshared := fun h a r p y dd hr ho hw hrun => ?_ }
  · obtain ⟨e, he, e1⟩ := hL.made h a r hr ho x hx hx2
    obtain ⟨e', he', e2⟩ := hruns e he
    exact ⟨e', he', e2.trans e1⟩
  · obtain ⟨e, he, S, key, ρ, e1, rest⟩ := hL.reshared h a r p y dd hr ho hw hrun
    obtain ⟨e', he', e2⟩ := hruns e he
    exact ⟨e', he', S, key, ρ, e2.trans e1, rest⟩

theorem tied_reply {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    {h : Party G} {q q' : SignerQ B W} {p p' : Proc G} {x : Public} {z : Shown} {d' : Hosts G} {b' : Lower k last}
    {hedge : Bytes} {cnt lc : ℕ} {ch0 : Pick} {mv : ByteMove G} {f : Feed} {t' : Beside k N fin out last}
    (ht' : t' = ((t.st.put h p', d', unfeed b') : Beside k N fin out last))
    (ht : Tied k N fin out last X pq n hist w t) (hh : ∀ z ∈ hist, z ∈ hist') (hgood : ∀ z ∈ hist', ¬ Bad X z)
    (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hf : q'.party.host.files = w.disk h) (hro : q'.party.committee = q.party.committee)
    (hkg : q'.keyGens ≤ n + 1 ∧ q'.party.keyGens ≤ n + 1) (htk : q'.Takes X) (hbd : q'.party.Bounded)
    (hstarted : q'.party.started = q.party.started)
    (hab : q'.party.approvals = q.party.approvals)
    (hcalls : p'.calls = p.calls + 1) (hnum : p'.number = p.number) (happr : ∀ x ∈ p'.approved, x ∈ p.approved)
    (hruns : ∀ e ∈ p'.runs, e ∈ p.runs ∨
      (e.2.c = lc ∧ k.host e.2.party = h ∧ e.2.party ∉ G.corrupt ∧ ((e.2.kind = 1 ∨ e.2.kind = 4) → e.2.storedUnder.length = 64) ∧
        ∀ e' ∈ p'.runs, e'.2.c = lc → e' = e))
    (hrd : ∀ b rd, p'.ready.lookup b = some rd → p.ready.lookup b = some rd)
    (hlc : ∃ e ∈ p.runs, e.2.c = lc)
    (hmv : movedAt mv = some lc)
    (hbelow : t'.below =
      joined (wireAt k X ch0 mv (t.below.hedged hedge cnt).1.1
        ((t.below.hedged hedge cnt).1.2.2, (t.below.hedged hedge cnt).2) f).2.1)
    (hshare : ∀ tk j v, t.below.1.2.2.2.share tk j = some v →
      t'.below.1.2.2.2.share tk j = some v)
    (hstate : t'.state.stored = t.state.stored ∧ t'.state.sessions = t.state.sessions ∧
      (∀ e ∈ t.state.runs, ∃ e' ∈ t'.state.runs, e'.transcript.task = e.transcript.task) ∧ ∀ x ∈ t.state.reports, x ∈ t'.state.reports)
    (hmet : t'.state.attemptsSpent ≤ 32 * (n + 1))
    (hwl : t'.wires.links.length = t.wires.links.length) (hwrecs : t'.wires.stored = t.wires.stored)
    (hbt : BelowTied k t.st t'.below t'.state w.pk)
    (hd : d'.pk = t.held.pk ∧ d'.committees = t.held.committees ∧ d'.grants = t.held.grants ∧ d'.approved = t.held.approved ∧
      d'.disk = t.held.disk ∧ d'.spent = t.held.spent ∧ d'.opened = t.held.opened ∧ d'.vouched = t.held.vouched)
    (hlen : d'.traces.length = t.held.traces.length) (hother : ∀ c', c' ≠ lc → d'.traces[c']? = t.held.traces[c']?)
    (hpt : ProcTied pq k.K X (t.st.put h p') d'
      t'.below h p' q')
    (hready : ReadyTied X pq d' t'.below p' q')
    (happ : ApprovedTied X hist' d' h p' q')
    (hz : ∀ y v, z ≠ .started (some y) v)
    (hzr : (∀ rb, z ≠ .report rb) ∨ ReportsNamed k t'.below d' (w.take h x (.ok (z, q'))).2)
    (hnamed : ∀ e ∈ p'.runs, e.2.c = lc → (q'.party.waiting e.1).isSome → RunNamed t'.below d' e.2)
    (hwait : ∀ e ∈ p'.runs, e ∈ p.runs → (q'.party.waiting e.1).isSome → (q.party.waiting e.1).isSome)
    (hx : ∀ (L : Ledger G) (e : Logged G), e.call = x → Ledger.step X L e = L.files e)
    (hxs : ∀ d, x ≠ .start d ∧ x ≠ .join d := by intro d; exact ⟨nofun, nofun⟩) :
    Tied k N fin out last X pq (n + 1) hist' (w.take h x (.ok (z, q'))).2 t' := by
  obtain ⟨hpt0, hc0, hk1, hk2, hf0⟩ := (ht.procs h).2 q p hq hp
  have hA0 : Apart (t.below.hedged hedge cnt) := ht.apart
  have hN0 : NamesIn (t.below.hedged hedge cnt) := ht.runsIn
  obtain ⟨hA1, hN1, hF1⟩ := wire_framed k X ch0 hA0 hN0 mv f
  rw [hmv] at hF1
  rw [← hbelow] at hA1 hN1 hF1
  have hrecs : t'.below.1.2.2.2.stored = (t.below.hedged hedge cnt).1.2.2.2.stored := hstate.1
  obtain ⟨e0, he0, hlc0⟩ := hlc
  obtain ⟨hlb, hl1, hl2⟩ := ht.linksOnce
  have hothr : ∀ h' p₁, h' ≠ h → t.st.procs h' = some p₁ → ∀ e ∈ p₁.runs, some lc ≠ some e.2.c := by
    intro h' p₁ hne hp₁ e he hce
    have := (hl1 h p h' p₁ hp hp₁ e0 he0 e he (by rw [hlc0]; exact (Option.some_inj.mp hce))).1
    exact hne this.symm
  have hothy : ∀ h' p₁, t.st.procs h' = some p₁ → ∀ b rd, p₁.ready.lookup b = some rd → some lc ≠ some rd.c := by
    intro h' p₁ hp₁ b rd hrd hce
    exact hl2 h p h' p₁ hp hp₁ e0 he0 b rd hrd (by rw [hlc0]; exact Option.some_inj.mp hce)
  have hlt : ∀ h' p₁, t.st.procs h' = some p₁ → ∀ e ∈ p₁.runs, e.2.c < (t.below.hedged hedge cnt).1.1.links.length := by
    intro h' p₁ hp₁ e he
    have := (hlb h' p₁ hp₁).1 e he
    have hw := ht.wire.links
    show e.2.c < t.wires.links.length
    rw [hw]; exact this
  have hcore : CoreBare t'.below := by
    rw [hbelow]; exact coreBare_wire k X ch0 (s := t.below.hedged hedge cnt) ht.coreBare mv f
  have hseeds : t'.below.2.2.1 = t.below.2.2.1 := hF1.seeds
  have hwire := hF1.wire (by simp)
  have hst' : t'.st = t.st.put h p' := by rw [ht']; rfl
  have hheld : t'.held = d' := by rw [ht']; rfl
  have hd1 : d'.grants = t.held.grants := hd.2.2.1
  have hled : LedgerTied k X (t.st.put h p') d' t'.state (w.take h x (.ok (z, q'))).2 := by
    rw [take_keep' pq w h _ _ _ hf (ht.fit h)]
    have hlg : ({ w with
          proc := update w.proc h (some q')
          calls := update w.calls h (w.calls h + 1)
          log := ⟨h, (w.started h).1, (w.started h).2, x, z, w.disk h⟩ :: w.log } : World (partyQ pq) X).ledger = w.ledger := by
      rw [ledger_cons w _ _ rfl]
      show Ledger.step X w.ledger _ = w.ledger
      rw [hx _ _ rfl]
      exact files_same' w.ledger _ (by rw [ht.ledger.disks])
    have hap := aprr_of ht.ledger (hsp_put (p1 := p') hp happr hrd hnum)
      (congrArg Ledger.approved hlg) (congrArg Ledger.runs hlg) rfl
    refine ledgerTied_state ?_ hstate.1 hstate.2.1 hstate.2.2.1
    apply LedgerTied.congr ht.ledger (hap := hap.1) (hrr := hap.2)
    all_goals first | rfl | (rw [hlg]) | exact hd.2.2.2.2.2.2.2 | exact hd.2.2.2.2.2.2.1 | exact hd.2.2.2.2.2.1 |
      exact hd.2.2.2.2.1 | exact hd.2.2.2.1 | exact hd.2.1 | exact hd.1 | skip
    intro h' hne
    try rw [hlg]
    rw [hd1]
    refine ht.ledger.grants h' ?_
    by_cases e : h' = h
    · intro h0; rw [e, hq] at h0; cases h0
    · simpa [update_of_ne e] using hne
  subst ht'
  rw [take_keep w h x z q' hf (ht.fit h)] at hled ⊢
  refine { ht with
    pk := ⟨ht.pk.1, hd.1.trans ht.pk.2.1, ht.pk.2.2⟩
    committees := ht.committees.congr rfl hd.2.1 hh
    procs := fun h' => ?_
    ready := fun h' q₁ p₁ h1 h2 => ?_
    disks := fun h' => (ht.disks h').congr rfl rfl rfl hd.2.2.2.2.1
    count := ⟨by show d'.traces.length ≤ 2 * (n + 1); rw [hlen]; have := ht.count.1; omega,
      by show t.st.links ≤ 2 * (n + 1); have := ht.count.2.1; omega, hmet⟩
    ledger := hled
    wire := ⟨by show (Beside.below _).1.1.committees = t.st.committees; rw [hwire.2.1]; exact ht.wire.committees,
      by show _ = t.st.links; rw [hwl]; exact ht.wire.links,
      by show d'.traces.length = t.st.links; rw [hlen]; exact ht.wire.traces,
      fun e he => by rw [hwrecs]; exact ht.wire.recs e he,
      fun y hy => by rw [hwrecs] at hy; exact ht.wire.recsOf y hy⟩
    titles := fun g hg => ht.titles g (hd1 ▸ hg)
    grantFacts := by show GrantFacts k t.st.committees d'.grants d'.disk; rw [hd1, hd.2.2.2.2.1]; exact ht.grantFacts
    caps := caps_cons w (t.st.put h p') _ hxs ht.caps _ rfl rfl
    reports := hzr.elim (fun hzr' => ReportsNamed.mono ht.reports (fun y hy => by
        have e0 := hwrecs; simp only [Beside.wires, Beside.below] at e0 ⊢; rw [e0]; exact hy)
      hstate.2.2.2 (fun y hy => by show y ∈ d'.disk; rw [hd.2.2.2.2.1]; exact hy) (fun e he => by
        rcases List.mem_cons.1 he with rfl | he
        · exact Or.inr hzr'
        · exact Or.inl he)) (by rw [take_keep w h x z q' hf (ht.fit h)]; exact id)
    named := fun h' q₁ p₁ hq₁ hp₁ e1 he1 hw1 => by
      have hrw : ∀ y ∈ t.below.1.1.stored, y ∈ (Beside.below ((t.st.put h p', d', unfeed b') : Beside k N fin out last)).1.1.stored :=
        fun y hy => by have e0 := hwrecs; simp only [Beside.wires, Beside.below] at e0 ⊢; rw [e0]; exact hy
      have hdk : ∀ y ∈ t.held.disk, y ∈ d'.disk := fun y hy => by rw [hd.2.2.2.2.1]; exact hy
      by_cases e : h' = h
      · subst e
        simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
        subst this
        by_cases hc : e1.2.c = lc
        · exact hnamed e1 he1 hc hw1
        · rcases hruns e1 he1 with u | ⟨u, -⟩
          · have h0 := ht.named h' q p hq hp e1 u (hwait e1 he1 u hw1)
            exact RunNamed.framed (os := t.below.hedged hedge cnt) h0 hF1 (fun h0 => hc (Option.some_inj.mp h0).symm)
              (hlt h' p hp e1 u) hrw hdk
          · exact absurd u hc
      · simp only [update_of_ne e] at hq₁
        have hp₁' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.put, update_of_ne e] using hp₁
        have h0 := ht.named h' q₁ p₁ hq₁ hp₁' e1 he1 hw1
        exact RunNamed.framed (os := t.below.hedged hedge cnt) h0 hF1 (hothr h' p₁ e hp₁' e1 he1) (hlt h' p₁ hp₁' e1 he1) hrw hdk
    good := hgood
    coreBare := hcore
    below := ⟨hbt.runs, hbt.leads, hbt.recs, hbt.ring, hbt.pk⟩
    apart := hA1
    runsIn := hN1
    ringSeeds := by show _ = w.seeds; rw [hseeds]; exact ht.ringSeeds
    wired := ⟨by show (Beside.below _).1.1.pk = w.pk; rw [hwire.1]; exact ht.wired.1,
      by show (Beside.below _).1.1.barred = []; rw [hwire.2.2]; exact ht.wired.2⟩
    stored := ⟨fun e he => ht.stored.keys e he, fun e he e' he' => ht.stored.once e he e' he', fun e he => ht.stored.honest e he⟩
    started := fun h' q₁ h1 => ?_
    approvals := fun h' q₁ p₁ h1 h2 => ?_
    numbered := ?_
    hosted := ?_
    linksOnce := ?_
    grantBytes := fun g hg hn => (ht.grantBytes g (hd1 ▸ hg) hn).mono hh
    approvalBytes := ?_
    startsHeld := ?_
    takes := ?_
    honestParties := ?_
    readyOnce := fun h₁ p₁ h₂ p₂ b rd b' rd' hp₁ hp₂ hb hb' hc => by
      have hold : ∀ h₀ p₀, (t.st.put h p').procs h₀ = some p₀ → ∀ b rd, p₀.ready.lookup b = some rd →
          ∃ p₀', t.st.procs h₀ = some p₀' ∧ p₀'.ready.lookup b = some rd := by
        intro h₀ p₀ hp₀ b rd hb
        by_cases e : h₀ = h
        · subst e
          have : p₀ = p' := by simpa [Beside.st, St.put] using hp₀.symm
          subst this; exact ⟨p, hp, hrd b rd hb⟩
        · exact ⟨p₀, by simpa [Beside.st, St.put, update_of_ne e] using hp₀, hb⟩
      obtain ⟨q₁, e1, f1⟩ := hold h₁ p₁ hp₁ b rd hb
      obtain ⟨q₂, e2, f2⟩ := hold h₂ p₂ hp₂ b' rd' hb'
      exact ht.readyOnce h₁ q₁ h₂ q₂ b rd b' rd' e1 e2 f1 f2 hc
    readyPhases := fun h₁ p₁ b rd hp₁ hb l e a pool hl he ha hk => by
      obtain ⟨p₀, hp₀, hb₀, en⟩ : ∃ p₀, t.st.procs h₁ = some p₀ ∧ p₀.ready.lookup b = some rd ∧ p₁.number = p₀.number := by
        by_cases e0 : h₁ = h
        · subst e0
          have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
          subst this; exact ⟨p, hp, hrd b rd hb, hnum⟩
        · exact ⟨p₁, by simpa [Beside.st, St.put, update_of_ne e0] using hp₁, hb, rfl⟩
      have hc : rd.c < (t.below.hedged hedge cnt).1.1.links.length := by
        show rd.c < t.wires.links.length
        rw [ht.wire.links]; exact (hlb h₁ p₀ hp₀).2 b rd hb₀
      obtain ⟨f1, -, f3⟩ := hF1.links rd.c _ (hothy h₁ p₀ hp₀ b rd hb₀) (List.getElem?_eq_getElem hc)
      obtain rfl := Option.some_inj.mp (hl.symm.trans f1)
      obtain ⟨⟨d0, g1, g2, a', rc, g3, g4, g5, z0, g6, g7⟩, g8⟩ := ht.readyPhases h₁ p₀ b rd hp₀ hb₀ _ e a pool
        (List.getElem?_eq_getElem hc) he ((f3 e he).symm.trans ha) hk
      have hlg : ({ w with
          proc := update w.proc h (some q')
          calls := update w.calls h (w.calls h + 1)
          log := ⟨h, (w.started h).1, (w.started h).2, x, z, w.disk h⟩ :: w.log } : World (partyQ pq) X).ledger.runs =
            w.ledger.runs := by
        rw [ledger_cons w _ _ rfl]
        show (Ledger.step X w.ledger _).runs = _
        rw [hx _ _ rfl]; rfl
      exact ⟨⟨d0, by rw [en]; exact hlg ▸ g1, g2, a', rc, g3, g4, g5, z0, by rw [hstate.1]; exact g6, g7⟩, g8⟩
    recPairs := fun y hy e he hs1 hs2 a b0 rc hd0 hh0 hsv i hi hne => by
      rw [hwrecs] at hy
      obtain ⟨u1, u2⟩ := ht.recPairs y hy e he hs1 hs2 a b0 rc hd0 hh0 hsv i hi hne
      exact ⟨(rf_getD_prefix hF1.pairs u2 _).trans u1, lt_of_lt_of_le u2 hF1.pairs.length_le⟩
    recShare := fun y hy z0 hz0 => by
      rw [hwrecs] at hy
      have hz0' : z0 ∈ t.state.stored := by rw [← hstate.1]; exact hz0
      exact ht.recShare y hy z0 hz0'
    keysSeen := fun e he => hh _ (ht.keysSeen e he)
    joinSeen := fun h' q₁ hq₁ a e he => by
      by_cases e0 : h' = h
      · subst e0; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        rw [hab] at he
        obtain ⟨rho, T, e1, e2⟩ := ht.joinSeen h' q hq a e he
        exact ⟨rho, T, e1, hh _ e2⟩
      · simp only [update_of_ne e0] at hq₁
        obtain ⟨rho, T, e1, e2⟩ := ht.joinSeen h' q₁ hq₁ a e he
        exact ⟨rho, T, e1, hh _ e2⟩
    bounded := fun h' q₁ hq₁ => by
      by_cases e : h' = h
      · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁; exact hbd
      · simp only [update_of_ne e] at hq₁; exact ht.bounded h' q₁ hq₁
    wroteFresh := fun h' q₁ a P y0 hq₁ hw hP => by
      have hw' : w.ledger.wrote h' a = some (P, some y0) := by
        have hlg : ({ w with
            proc := update w.proc h (some q')
            calls := update w.calls h (w.calls h + 1)
            log := ⟨h, (w.started h).1, (w.started h).2, x, z, w.disk h⟩ :: w.log } : World (partyQ pq) X).ledger = w.ledger := by
          rw [ledger_cons w _ _ rfl]
          show Ledger.step X w.ledger _ = w.ledger
          rw [hx _ _ rfl]
          exact files_same' w.ledger _ (by rw [ht.ledger.disks])
        rw [← hlg]; exact hw
      by_cases e : h' = h
      · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        rw [hstarted]; exact ht.wroteFresh h' q a P y0 hq hw' hP
      · simp only [update_of_ne e] at hq₁; exact ht.wroteFresh h' q₁ a P y0 hq₁ hw' hP
    homes := fun h' p₁ hp₁ e1 he1 hk1 => by
      by_cases e : h' = h
      · subst e
        have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
        subst this
        rcases hruns e1 he1 with u | ⟨-, -, -, u, -⟩
        · exact ht.homes h' p hp e1 u hk1
        · exact u hk1
      · exact ht.homes h' p₁ (by simpa [Beside.st, St.put, update_of_ne e] using hp₁) e1 he1 hk1 }
  · by_cases e : h' = h
    · subst e
      refine ⟨by simp [Beside.st, St.put], fun q₁ p₁ h1 h2 => ?_⟩
      simp only [update_self] at h1
      simp only [Beside.st, St.put, update_self] at h2
      obtain rfl := Option.some_inj.mp h1
      obtain rfl := Option.some_inj.mp h2
      refine ⟨hpt, ?_, hkg.1, hkg.2, hf⟩
      simp only [update_self]; rw [hc0, hcalls]
    · refine ⟨?_, fun q₁ p₁ h1 h2 => ?_⟩
      · simp only [update_of_ne e, Beside.st, St.put]; exact (ht.procs h').1
      · simp only [update_of_ne e] at h1
        have h2' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.put, update_of_ne e] using h2
        obtain ⟨a, b, c, dd, ff⟩ := (ht.procs h').2 q₁ p₁ h1 h2'
        refine ⟨?_, by simp only [update_of_ne e]; exact b, by omega, by omega, ff⟩
        have a1 := procTied_held a hd1 (fun e1 he1 hw1 => by
          obtain ⟨τ, hτ, hT⟩ := a.traced e1 he1 hw1
          refine ⟨τ, ?_, hT⟩
          rw [hother e1.2.c (fun h0 => hothr h' p₁ e h2' e1 he1 (by rw [h0]))]; exact hτ)
        exact procTied_congr (rf_procTied_framed hF1 hN0 hrecs (procTied_hedged a1 hedge cnt) (hothr h' p₁ e h2')
          (hlt h' p₁ h2')) ⟨rfl, rfl, rfl⟩
  · by_cases e : h' = h
    · subst e; simp only [update_self] at h1
      have h2' : p₁ = p' := by simpa [Beside.st, St.put] using h2.symm
      obtain rfl := Option.some_inj.mp h1; subst h2'; exact hready
    · simp only [update_of_ne e] at h1
      have h2' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.put, update_of_ne e] using h2
      exact readyTied_moved hF1 hN0 (hothy h' p₁ h2') (readyTied_hedged (readyTied_traces_at (ht.ready h' q₁ p₁ h1 h2')
        (fun b rd hrd => hother rd.c (fun h0 => hothy h' p₁ h2' b rd hrd (by rw [h0])))) hedge cnt)
  · refine ⟨fun e he => ?_, fun h' hh' => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ht.numbered.2 h (by rw [hq]; exact Option.some_ne_none _)
      · exact ht.numbered.1 e he
    · by_cases e : h' = h
      · subst e; exact ht.numbered.2 h' (by rw [hq]; exact Option.some_ne_none _)
      · exact ht.numbered.2 h' (by simpa [update_of_ne e] using hh')
  · intro h' p₁ hp₁
    by_cases e : h' = h
    · subst e
      have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
      subst this
      refine ⟨fun e1 he1 => ?_, fun b rd hb => (ht.hosted h' p hp).2 b rd (hrd b rd hb)⟩
      rcases hruns e1 he1 with u | ⟨-, u, -, -, -⟩
      · exact (ht.hosted h' p hp).1 e1 u
      · exact u
    · exact ht.hosted h' p₁ (by simpa [Beside.st, St.put, update_of_ne e] using hp₁)
  · intro h₁ p₁ hp₁
    by_cases e : h₁ = h
    · subst e
      have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
      subst this
      refine ⟨fun e1 he1 => ?_, fun b rd hb => (ht.honestParties h₁ p hp).2 b rd (hrd b rd hb)⟩
      rcases hruns e1 he1 with u | ⟨-, -, u, -, -⟩
      · exact (ht.honestParties h₁ p hp).1 e1 u
      · exact u
    · exact ht.honestParties h₁ p₁ (by simpa [Beside.st, St.put, update_of_ne e] using hp₁)
  · intro e he d hc
    rcases List.mem_cons.1 he with rfl | he
    · exact absurd hc (hxs d).1
    · exact ht.startsHeld e he d hc
  · intro h' q₁ hq₁
    by_cases e : h' = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁; exact htk
    · simp only [update_of_ne e] at hq₁; exact ht.takes h' q₁ hq₁
  · intro h' q₁ hq₁
    by_cases e : h' = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
      rw [hab]; exact (ht.approvalBytes h' q hq).mono hh
    · simp only [update_of_ne e] at hq₁; exact (ht.approvalBytes h' q₁ hq₁).mono hh
  · by_cases e : h' = h
    · subst e; simp only [update_self] at h1; obtain rfl := Option.some_inj.mp h1
      show (w.started h').2 = q'.party.committee; rw [hro]; exact ht.started h' q hq
    · simp only [update_of_ne e] at h1; exact ht.started h' q₁ h1
  · by_cases e : h' = h
    · subst e
      simp only [update_self] at h1
      have h2' : p₁ = p' := by simpa [Beside.st, St.put] using h2.symm
      obtain rfl := Option.some_inj.mp h1; subst h2'; exact happ
    · simp only [update_of_ne e] at h1
      have h2' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.put, update_of_ne e] using h2
      exact (ht.approvals h' q₁ p₁ h1 h2').mono hh hd.2.2.2.1
  · have hpp : ∀ h₁ p₁, (t.st.put h p').procs h₁ = some p₁ →
        (h₁ = h ∧ p₁ = p') ∨ (h₁ ≠ h ∧ t.st.procs h₁ = some p₁) := by
      intro h₁ p₁ hp₁
      by_cases e : h₁ = h
      · subst e; left; exact ⟨rfl, by simpa [St.put] using hp₁.symm⟩
      · right; exact ⟨e, by simpa [St.put, update_of_ne e] using hp₁⟩
    have hlt0 : lc < t.st.links := hlc0 ▸ (hlb h p hp).1 e0 he0
    refine ⟨fun h₁ p₁ hp₁ => ?_, fun h₁ p₁ h₂ p₂ hp₁ hp₂ e he e' he' hc => ?_, fun h₁ p₁ h₂ p₂ hp₁ hp₂ e he b rd hrd => ?_⟩
    · rcases hpp h₁ p₁ hp₁ with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · refine ⟨fun e he => ?_, fun b rd hb => (hlb h₁ p hp).2 b rd (hrd b rd hb)⟩
        rcases hruns e he with u | ⟨u, -, -, -, -⟩
        · exact (hlb h₁ p hp).1 e u
        · rw [u]; exact hlt0
      · exact hlb h₁ p₁ h0
    · rcases hpp h₁ p₁ hp₁ with ⟨e1, e2⟩ | ⟨n1, h01⟩ <;> rcases hpp h₂ p₂ hp₂ with ⟨e3, e4⟩ | ⟨n2, h02⟩
      · subst e2; subst e4
        refine ⟨e1.trans e3.symm, ?_⟩
        rcases hruns e he with u | ⟨u1, -, -, -, u2⟩
        · rcases hruns e' he' with v | ⟨v1, -, -, -, v2⟩
          · exact (hl1 h p h p hp hp e u e' v hc).2
          · exact v2 e he (hc.trans v1)
        · exact (u2 e' he' (hc.symm.trans u1)).symm
      · subst e2
        rcases hruns e he with u | ⟨u1, -, -, -, -⟩
        · have := hl1 h p h₂ p₂ hp h02 e u e' he' hc
          exact ⟨e1.trans this.1, this.2⟩
        · exact absurd (show some lc = some e'.2.c by rw [← hc, u1]) (hothr h₂ p₂ n2 h02 e' he')
      · subst e4
        rcases hruns e' he' with v | ⟨v1, -, -, -, -⟩
        · have := hl1 h₁ p₁ h p h01 hp e he e' v hc
          exact ⟨this.1.trans e3.symm, this.2⟩
        · exact absurd (show some lc = some e.2.c by rw [hc, v1]) (hothr h₁ p₁ n1 h01 e he)
      · exact hl1 h₁ p₁ h₂ p₂ h01 h02 e he e' he' hc
    · have hy : ∀ h₀ p₀, (t.st.put h p').procs h₀ = some p₀ → ∀ b rd, p₀.ready.lookup b = some rd →
          ∃ p₀', t.st.procs h₀ = some p₀' ∧ p₀'.ready.lookup b = some rd := by
        intro h₀ p₀ hp₀ b rd hb
        rcases hpp h₀ p₀ hp₀ with ⟨e1, e2⟩ | ⟨-, h0⟩
        · subst e2; subst e1; exact ⟨p, hp, hrd b rd hb⟩
        · exact ⟨p₀, h0, hb⟩
      obtain ⟨p₂', h02, hb2⟩ := hy h₂ p₂ hp₂ b rd hrd
      rcases hpp h₁ p₁ hp₁ with ⟨e1, e2⟩ | ⟨-, h01⟩
      · subst e2
        rcases hruns e he with u | ⟨u1, -, -, -, -⟩
        · exact hl2 h p h₂ p₂' hp h02 e u b rd hb2
        · rw [u1]; exact fun h0 => hothy h₂ p₂' h02 b rd hb2 (by rw [h0])
      · exact hl2 h₁ p₁ h₂ p₂' h01 h02 e he b rd hb2

theorem replyMove_frame {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t t' : Beside k N fin out last}
    {hedge : Bytes} {cnt c : ℕ} {ch0 : Pick} {cm pr : Bytes} {f : Feed}
    (ht : Tied k N fin out last X pq n hist w t)
    (hbelow : t'.below = joined (wireAt k X ch0 (.reply c cm pr) (t.below.hedged hedge cnt).1.1
        ((t.below.hedged hedge cnt).1.2.2, (t.below.hedged hedge cnt).2) f).2.1)
    (hnor : t'.below.1.2.2.2.stored = t.below.1.2.2.2.stored ∧ t'.below.1.1.stored = t.below.1.1.stored) :
    (∀ tk j v, t.below.1.2.2.2.share tk j = some v → t'.below.1.2.2.2.share tk j = some v) ∧
    (t'.state.stored = t.state.stored ∧ t'.state.sessions = t.state.sessions ∧
      (∀ e ∈ t.state.runs, ∃ e' ∈ t'.state.runs, e'.transcript.task = e.transcript.task) ∧ ∀ x ∈ t.state.reports, x ∈ t'.state.reports) ∧
    t'.state.attemptsSpent ≤ 32 * (n + 1) ∧ t'.wires.links.length = t.wires.links.length ∧ t'.wires.stored = t.wires.stored ∧
    BelowTied k t.st t'.below t'.state w.pk := by
  obtain ⟨e1, e2, e3, e4, new, e5⟩ := wire_reply_keeps k X ch0 (s := t.below.hedged hedge cnt) ht.coreBare c cm pr f
  obtain ⟨b1, b2, b3, b4⟩ := wire_reply_below k X ch0 (s := t.below.hedged hedge cnt) ht.coreBare c cm pr f
  rw [← hbelow] at e1 e2 e3 e4 e5 b1 b2 b3 b4
  have hbt : BelowTied k t.st t'.below t'.state w.pk := by
    obtain ⟨r1, r2, r3, r4, r5⟩ := ht.below
    refine ⟨by rw [b1]; exact r1, fun c' => by rw [b2 (fun j tk => decide (tk.IsLeader j ∧ tk.cap.1 = c'))]; exact r2 c', fun y hy => ?_, by rw [b3]; exact r4,
      by rw [b4]; exact r5⟩
    rw [hnor.2] at hy
    obtain ⟨z, hz, z1, z2⟩ := r3 y hy
    exact ⟨z, by show z ∈ t'.below.1.2.2.2.stored; rw [hnor.1]; exact hz, z1, z2⟩
  refine ⟨fun tk j v hv => by rw [rf_share_recs hnor.1]; exact hv, ⟨hnor.1, e2, e4, fun x hx => ?_⟩, ?_, e1, hnor.2, hbt⟩
  · show x ∈ t'.below.1.2.2.2.reports
    rw [e5]; exact List.mem_append_right _ hx
  · show t'.below.1.2.2.2.attemptsSpent ≤ 32 * (n + 1)
    rw [e3]; have := ht.count.2.2; exact le_trans this (by omega)
section
variable (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W)

theorem respond_fixed {X : Tables} {c : ℕ} {cm pr : Bytes} {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point}
    {y : Option Bytes} (hrp : RespondPost k last X c cm pr d b l y d' b' l') (hy : ∀ m, y = some m → m.length ≤ 1) :
    (d'.pk = d.pk ∧ d'.committees = d.committees ∧ d'.grants = d.grants ∧ d'.approved = d.approved ∧ d'.disk = d.disk ∧
      d'.spent = d.spent ∧ d'.opened = d.opened ∧ d'.vouched = d.vouched) ∧
    d'.traces.length = d.traces.length ∧ ∀ c', c' ≠ c → d'.traces[c']? = d.traces[c']? := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, hm⟩ := hrp
  have fin : d'.disk = d.disk → (d'.traces = d.traces ∨ ∃ τ, d'.traces = d.traces.set c τ) → _ := fun hdk htr =>
    (⟨⟨e1, e2, e3, e4, hdk, e5, e6, e7⟩, by rcases htr with h | ⟨τ, h⟩ <;> simp [h],
      fun c' hc' => by rcases htr with h | ⟨τ, h⟩ <;> simp [h, List.getElem?_set_ne (Ne.symm hc')]⟩ :
      (d'.pk = d.pk ∧ d'.committees = d.committees ∧ d'.grants = d.grants ∧ d'.approved = d.approved ∧ d'.disk = d.disk ∧
        d'.spent = d.spent ∧ d'.opened = d.opened ∧ d'.vouched = d.vouched) ∧
      d'.traces.length = d.traces.length ∧ ∀ c', c' ≠ c → d'.traces[c']? = d.traces[c']?)
  cases hτ : d.traces[c]? with
  | none => rw [hτ] at hm; exact fin hm.2.2.1 (Or.inl hm.2.1)
  | some τ =>
    rw [hτ] at hm
    simp only at hm
    split_ifs at hm with h1 h2
    all_goals first
      | exact fin hm.2.2.1 (Or.inl hm.2.1)
      | exact fin hm.2.2.1 (Or.inr ⟨_, hm.2.1⟩)
      | (obtain ⟨htr, q0, y0, l2, -, hc⟩ := hm
         cases y0 with
         | none => exact fin hc.2.1 (Or.inr ⟨_, htr⟩)
         | some m =>
           obtain ⟨hy0, -, hdk⟩ := hc
           have hl := hy m hy0
           rw [if_neg (by omega)] at hdk
           exact fin hdk (Or.inr ⟨_, htr⟩))

theorem filed_none {X : Tables} {dL : Duty G} {s s' : OnState G} {c : ℕ} {γ : Type} {pp : Paused G γ} {cm : Bytes}
    {h1 : Host} {e' : Halt} {l' : Line} (hF : Filed X dL s s' c pp cm h1 (.done (.error e') l')) (hne : e' ≠ .disk)
    (hl : l'.host = some h1) : s'.1.2.2.2.stored = s.1.2.2.2.stored ∧ s'.1.1.stored = s.1.1.stored := by
  rcases hF with ⟨a, b, -⟩ | ⟨key, share, l, H, -, -, -, -, -, -, -, hif⟩
  · exact ⟨a, b⟩
  · exfalso
    simp only at hif
    split_ifs at hif with hr
    · obtain ⟨L, hL⟩ := hif
      cases hL
      exact hne rfl
    · obtain ⟨L, hL, hh⟩ := hif
      simp only [Next.line, Option.mem_def, Option.some.injEq] at hL
      subst hL
      rw [hl] at hh
      have hf := congrArg (fun x => x.map (fun y => y.files (Rust.fix 64 (storedAt X dL key share H).rh))) hh
      simp only [Option.map_some, Function.update_self] at hf
      apply hr
      left
      unfold Host.lacks
      rw [Option.some_inj.mp hf]
      simp

theorem dropSteps_cleared (m : PartyQ (DutyQ B W) B ApprovalsQ) {n0 o f : ℕ} {ch : Chain (DutyQ B W)}
    (hw : m.waiting n0 = some (o, f, ch)) :
    ({ m with waiting := Function.update m.waiting n0 none } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps o = m.dropSteps o := by
  simp only [PartyQ.dropSteps]
  congr 1
  funext c
  by_cases e : c = n0
  · subst e; simp [hw]
  · simp [Function.update_of_ne e]

def errQ (q : SignerQ B W) (box : Box) (n0 o : ℕ) : SignerQ B W :=
  { q with party := ({ q.party with host := q.party.host.enter box, waiting := Function.update q.party.waiting n0 none } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps o, calls := q.calls + 1 }

theorem settle_ended_snd (m : PartyQ (DutyQ B W) B ApprovalsQ) (r o nx : ℕ) (c : Chain (DutyQ B W)) (y' : EndQ) :
    (m.settle r o nx c (.ended y')).2 = m.dropSteps o := by
  unfold PartyQ.settle
  simp only [PartyQ.dropIfEnded]
  split <;> first | rfl | simp_all

theorem err_drop_carry {X : Tables} {hist hist' : List Point} {s s' : St G} {d d' : Hosts G} {os os' : OnState G} {h : Party G}
    {p : Proc G} {q : SignerQ B W} {box : Box} {hedge : Bytes} {cnt : ℕ} {n0 o f : ℕ} {ch : Chain (DutyQ B W)}
    {rn : RunOf G} (hpt : ProcTied pq k.K X s d os h p q) (hready : ReadyTied X pq d os p q)
    (happ : ApprovedTied X hist d h p q) (hh : ∀ z ∈ hist, z ∈ hist') (hbox : box.disk = q.party.host.files)
    (hw : q.party.waiting n0 = some (o, f, ch)) (hmem : (n0, rn) ∈ p.runs) (hown : rn.owner = o)
    (hone : ∀ e ∈ p.runs, e ≠ (n0, rn) → e.2.c ≠ rn.c) (hyc : ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ rn.c)
    (hF : Framed (some rn.c) (os.hedged hedge cnt) os') (hN : NamesIn (os.hedged hedge cnt))
    (hrecs : os'.1.2.2.2.stored = (os.hedged hedge cnt).1.2.2.2.stored)
    (hlt : ∀ e ∈ p.runs, e.2.c < os.1.1.links.length)
    (hdg : d'.grants = d.grants) (hda : d'.approved = d.approved) (hdtr : ∀ c, c ≠ rn.c → d'.traces[c]? = d.traces[c]?)
    (hs' : s'.committees = s.committees ∧ s'.stored = s.stored ∧ s'.pk = s.pk) (hsl : s.links ≤ s'.links) :
    ProcTied pq k.K X s' d' os' h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o) (errQ q box n0 o) ∧
      ReadyTied X pq d' os' (({ p with calls := p.calls + 1 } : Proc G).dropOwner o) (errQ q box n0 o) ∧
      ApprovedTied X hist' d' h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o) (errQ q box n0 o) := by
  have hw' : ({ q.party with host := q.party.host.enter box } : PartyQ (DutyQ B W) B ApprovalsQ).waiting n0 = some (o, f, ch) := hw
  have heq : errQ q box n0 o = { q with party := ({ q.party with host := q.party.host.enter box } : PartyQ (DutyQ B W) B ApprovalsQ).dropSteps o, calls := q.calls + 1 } := by
    unfold errQ
    rw [show ({ q.party with host := q.party.host.enter box, waiting := Function.update q.party.waiting n0 none } : PartyQ (DutyQ B W) B ApprovalsQ) = { ({ q.party with host := q.party.host.enter box } : PartyQ (DutyQ B W) B ApprovalsQ) with waiting := Function.update q.party.waiting n0 none } from rfl, dropSteps_cleared _ hw']
  rw [heq]
  have hav : ∀ e ∈ (({ p with calls := p.calls + 1 } : Proc G).dropOwner o).runs, some rn.c ≠ some e.2.c := by
    intro e he hc
    simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨he, h1, h2⟩ := he
    by_cases e0 : e = (n0, rn)
    · subst e0; exact h2 hown
    · exact hone e he e0 (Option.some_inj.mp hc).symm
  have hltd : ∀ e ∈ (({ p with calls := p.calls + 1 } : Proc G).dropOwner o).runs, e.2.c < (os.hedged hedge cnt).1.1.links.length := by
    intro e he
    simp only [Proc.dropOwner, List.mem_filter] at he
    exact hlt e he.1
  have ha := procTied_drop (procTied_enter hpt box hbox ⟨rfl, rfl, rfl⟩ (p.calls + 1)) o
  refine ⟨?_, ?_, ?_⟩
  · have hb := procTied_held ha hdg (fun e he hwe => by
      obtain ⟨τ, hτ, hT⟩ := ha.traced e he hwe
      refine ⟨τ, ?_, hT⟩
      rw [hdtr e.2.c (fun h0 => hav e he (by rw [h0]))]; exact hτ)
    exact procTied_congr (rf_procTied_framed hF hN hrecs (procTied_hedged hb hedge cnt) hav hltd) hs' (hl := hsl)
  · have hr := readyTied_drop (pq := pq) (q := { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 })
      (p := { p with calls := p.calls + 1 }) hready o
    refine readyTied_moved hF hN (fun b rd hb => ?_) (readyTied_hedged (readyTied_traces_at hr (fun b rd hb => ?_)) hedge cnt)
    · simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb
      exact fun h0 => hyc b rd hb (Option.some_inj.mp h0).symm
    · simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb
      exact hdtr rd.c (hyc b rd hb)
  · have hA := approvedTied_drop (approvedTied_enter happ box (p.calls + 1)) (procTied_enter hpt box hbox ⟨rfl, rfl, rfl⟩ (p.calls + 1)).runs
      hpt.nodup o
    exact hA.mono hh hda

theorem PartyTie.died {X : Tables} {D B' : Type} {s : St G} {h : Party G} {p p' : Proc G} {q q' : PartyQ D B' ApprovalsQ}
    (hm : PartyTie X s h p q) (s' : St G) (hs : s'.committees = s.committees ∧ s'.stored = s.stored ∧ s'.pk = s.pk)
    (hr : q'.committee = q.committee ∧ p'.committee = p.committee) (hd : q'.host.sound = false ∧ p'.dead = true)
    (he : q'.host.seed = q.host.seed) (hf : q'.host.files = q.host.files) (hk : q'.keyGens = p'.keygens)
    (ha : q'.approvals = q.approvals ∧ p'.resharing = p.resharing ∧ p'.joining = p.joining) : PartyTie X s' h p' q' := by
  have hby : ∀ y, s'.committeeBy y = s.committeeBy y := fun y => by simp only [St.committeeBy, hs.1]
  have hek : q'.host.ek X = q.host.ek X := by simp only [Host.ek, he]
  have hrec : ∀ y nm, q'.keyShareOf X y nm = q.keyShareOf X y nm := fun y nm => by
    simp only [PartyQ.keyShareOf, PartyQ.partyIn, hf, hek]
  obtain ⟨r1, d1, o1, -, hh, hj, rc, ro, hm1, la⟩ := hm
  refine ⟨hr.1.trans (r1.trans hr.2.symm), by rw [hd.2, hd.1]; rfl, by rw [hek, o1, hs.2.2], hk, fun nm y l1 l2 => ?_,
    fun nm y l1 l2 => ?_, fun y nm l1 l2 => ?_, fun y nm r' b hy e => ?_, ?_, fun y ρ d e => ?_⟩
  · rw [ha.1, ha.2.1]; obtain ⟨a, b⟩ := hh nm y l1 l2; exact ⟨a, fun d n e => by rw [hby]; exact b d n e⟩
  · rw [ha.1, ha.2.2]; obtain ⟨a, b⟩ := hj nm y l1 l2
    refine ⟨a, fun jq n e => ?_⟩
    obtain ⟨c1, e0, x1, x2, x3, x4⟩ := b jq n e
    exact ⟨fun ρ d' hρ => c1 ρ d' (by rw [← hby]; exact hρ), e0, x1, x2, fun ρ d' hρ => x3 ρ d' (by rw [← hby]; exact hρ), x4⟩
  · rw [hrec, hs.2.1]; exact rc y nm l1 l2
  · rw [hrec] at e; rw [hby]; exact ro y nm r' b hy e
  · rw [hby, hr.1]; exact hm1
  · rw [hby] at e; exact la y ρ d e

def diedP (p : Proc G) : Proc G := { p with calls := p.calls + 1, dead := true, runs := [], ready := [] }
def diedQ (q : SignerQ B W) (h₁ : Host) : SignerQ B W :=
  { q with party := { q.party with host := h₁.fail, waiting := fun _ => none, ready := fun _ => none }, calls := q.calls + 1 }

theorem procTied_died {pq : QParts B W} {K : Kem} {X : Tables} {s s' : St G} {d d' : Hosts G}
    {os os' : OnState G} {h : Party G} {p : Proc G} {q : SignerQ B W} {h₁ : Host}
    (hpt : ProcTied pq K X s d os h p q) (hs' : s'.committees = s.committees ∧ s'.stored = s.stored ∧ s'.pk = s.pk)
    (hsl : s.links ≤ s'.links) (hdg : d'.grants = d.grants) (he : h₁.seed = q.party.host.seed)
    (hf : h₁.files = q.party.host.files) (hhe : h₁.hedge = q.party.host.hedge) (hseeds : os'.2.2.1 = os.2.2.1) :
    ProcTied pq K X s' d' os' h (diedP p) (diedQ q h₁) := by
  refine ⟨PartyTie.died hpt.mem s' hs' ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ he hf hpt.mem.keygens ⟨rfl, rfl, rfl⟩, ?_,
    fun c o f ch hw => by simp [diedQ] at hw, hpt.number, hpt.started, fun e he' => by simp [diedP] at he',
    fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, by simp [diedP], fun e he' => by simp [diedP] at he',
    by show q.calls + 1 = p.calls + 1; rw [hpt.qcalls], fun e he' => by simp [diedP] at he', ?_, ?_, ?_,
    fun e he' => by simp [diedP] at he', fun e he' => by simp [diedP] at he', ?_⟩
  · obtain ⟨n, hn, hg⟩ := hpt.grants
    exact ⟨n, by show n ≤ p.calls + 1; omega, by rw [hdg]; exact hg⟩
  · rw [hdg]; exact hpt.keyed
  · exact ⟨by show h₁.seed = os'.2.2.1 h; rw [hseeds, he]; exact hpt.seeded.1,
      by show h₁.hedge = p.hedge; rw [hhe]; exact hpt.seeded.2⟩
  · show p.started ≤ s'.links; exact le_trans hpt.startedLe hsl
  · rw [hdg]; exact hpt.joinRep
end
end Refine.MoulinMajorityFull
