import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineEnded
import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineOpen
import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineStartBase
import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineStartLedger
import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineStartProcs
import Refine.MoulinMajorityFull.Proof.JoinFrame
open Refine.MoulinMajorityFull.SignerQ.PartyQ MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

def relayOnlineRun (c : ℕ) (rd : ReadyOf G) (b : Handle) (ts m : Bytes) : RunOf G :=
  { c := c, party := rd.party, kind := 5, owner := b.2, parts := rd.parts, msg := m, attempts := ts.length - 1, named := rd.named,
    slots := rd.slots, w := rd.w, passed := rd.passed }
def relayOnlineProc (p : Proc G) (c : ℕ) (rd : ReadyOf G) (b : Handle) (ts m : Bytes) : Proc G :=
  { p with runs := (p.started + 1, relayOnlineRun c rd b ts m) :: p.runs, started := p.started + 1 }

theorem length_le_of_rising32 {l : List ℕ} (hp : l.Pairwise (· < ·)) (hl : ∀ τ ∈ l, τ < 32) : l.length ≤ 32 := by
  have hn : l.Nodup := hp.imp (fun h => ne_of_lt h)
  have hs : l.toFinset ⊆ Finset.range 32 := fun τ hτ => Finset.mem_range.2 (hl τ (List.mem_toFinset.1 hτ))
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ (Finset.range 32).card := Finset.card_le_card hs
    _ = 32 := Finset.card_range 32

theorem caps_nostart {P : Program G} {k : Kit G} (w : World P X) (s : St G) (e : Logged G)
    (hx : ∀ d, e.call ≠ .start d ∧ e.call ≠ .join d)
    (hc : s.keygen = (w.log.filter fun e => decide e.Keygen).length ∧
      s.keysLed = (w.log.filter fun e => decide (w.LedRun k [1] e)).length ∧
      s.resharingsLed = (w.log.filter fun e => decide (w.LedRun k [3] e)).length)
    (w' : World P X) (hl : w'.log = e :: w.log) (hr : w'.committees = w.committees) :
    s.keygen = (w'.log.filter fun e => decide e.Keygen).length ∧
      s.keysLed = (w'.log.filter fun e => decide (w'.LedRun k [1] e)).length ∧
      s.resharingsLed = (w'.log.filter fun e => decide (w'.LedRun k [3] e)).length := by
  have hK : ¬ e.Keygen := by rintro ⟨d, hd, -⟩; rcases hd with hd | hd; exact (hx d).1 hd; exact (hx d).2 hd
  have hL : ∀ c, ¬ w'.LedRun k c e := by rintro c ⟨d, hd, -⟩; exact (hx d).1 hd
  have hLR : ∀ c (e' : Logged G), w'.LedRun k c e' ↔ w.LedRun k c e' := by
    intro c e'; simp only [World.LedRun, World.Leads, World.Lists, hr]
  obtain ⟨c1, c2, c3⟩ := hc
  rw [hl]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.filter_cons_of_neg (by simpa using hK), c1]
  · rw [List.filter_cons_of_neg (by simpa using hL [1]), c2]; congr 1; exact List.filter_congr fun e' _ => by simp [hLR]
  · rw [List.filter_cons_of_neg (by simpa using hL [3]), c3]; congr 1; exact List.filter_congr fun e' _ => by simp [hLR]

theorem endedL_afterOnline {os : OnState G} {cb : ℕ} {H : Here G} {keep : OutputShares} {pool : ReadyBatch} (hE : EndedL os cb H keep (some pool))
    {l0 : Link G} {e0 : ℕ} {a0 : OnlineRun G} (hl0 : os.1.1.links[cb]? = some l0) (hat0 : l0.runBelow = .inr e0)
    (ha0 : os.1.2.2.2.runs[e0]? = some a0) (tsL : List ℕ) (m : Bytes)
    (Kw : (Ask.spend pool.key pool.A m).Ans → Broadcast G → (Party G → Vals) → PostCommit G Bool) (ln : Link G) :
    EndedL (({ os.1.1 with links := os.1.1.links ++ [ln] }, ((), (os.1.2.2.1, onlineSettled X os.1.2.2.2 e0 a0 pool tsL m Kw))), os.2)
      cb H keep (some { pool with image := fun x => if x ∈ tsL then none else pool.image x }) := by
  obtain ⟨l, e, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hE
  rw [hl0] at h1; obtain rfl := Option.some_inj.mp h1
  rw [hat0] at h4; obtain rfl : e0 = e := by cases h4; rfl
  rw [ha0] at h5; obtain rfl := Option.some_inj.mp h5
  have hlt : cb < os.1.1.links.length := by
    rcases Nat.lt_or_ge cb os.1.1.links.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hl0; cases hl0
  have he0 : e0 < os.1.2.2.2.runs.length := by
    rcases Nat.lt_or_ge e0 os.1.2.2.2.runs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ha0; cases ha0
  refine ⟨l0, e0, { a0 with result := some (some { pool with image := fun x => if x ∈ tsL then none else pool.image x }) },
    ?_, h2, h3, hat0, ?_, h6, h7, h8, rfl, h10⟩
  · show (os.1.1.links ++ [ln])[cb]? = some l0
    rw [List.getElem?_append_left hlt]; exact hl0
  · show (onlineSettled X os.1.2.2.2 e0 a0 pool tsL m Kw).runs[e0]? = _
    simp only [onlineSettled, onlineState]
    rw [List.getElem?_set_ne (by simp; omega), List.getElem?_append_left (by simp; omega), List.getElem?_set_self he0]

theorem tied_after_started_pf {M n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (hR : Reach k M) (hnM : n < M) (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hwq : w.proc h = some q) (hp : t.st.procs h = some p) (b : Handle) (o : Bytes) (f : Fault) (c : ℕ) (u : Fin 3 → Sixty)
    (hpass : t.st.Passes k N h p (.openSigning b o) ∧ c < 2 ^ 64)
    (rd : ReadyOf G) (rid ts m : Bytes) (hl : p.ready.lookup b.2 = some rd) (hdead : p.dead = false) (hnum : b.1 = p.number)
    (h2 : decodeParts o = some [rid, ts, m]) (h3 : rd.sid = rid ∧ (rd.named, m) ∈ p.approved) (rb : B)
    (hrb : q.party.ready b.2 = some rb) (wv : W) (rb' : B) (htake : (pq.ops X).take rb true ts m = some (.ok (wv, rb')))
    (τ : Trace G) (hτ : t.held.traces[rd.c]? = some τ) (hlive : τ.live = true) (hjoin : τ.joins = false)
    (hτseat : τ.party = rd.party) (hτname : τ.r.name = rd.named)
    (H : Here G) (keep : OutputShares) (pool : ReadyBatch) (hE : EndedL t.below rd.c H keep (some pool)) (hHseat : H.l.party = rd.party)
    (hHrid : H.l.sid = rd.sid) (hAs : ReadyAs (pq.ops X) rb pool) (tsL : List ℕ) (hT : AttemptsOk pool ts tsL)
    (him : ∀ τ, 32 ≤ τ → pool.image τ = none)
    (dL : Duty G) (ch : Pick) (mw : Bytes) (hmw : mw.length ≤ 8192)
    (hg1 : (onlineWire X ch rd.c o ((feedBelow t u).hedged p.hedge c)).1 = some mw)
    (b3 : Lower k last) (hb3 : b3 = lowerOf (onlineWire X ch rd.c o ((feedBelow t u).hedged p.hedge c)))
    (hws : ∃ l e a Kw, (onOf ((feedBelow t u).hedged p.hedge c)).1.1.links[rd.c]? = some l ∧ l.runBelow = .inr e ∧
      (onOf ((feedBelow t u).hedged p.hedge c)).1.2.2.2.runs[e]? = some a ∧ a.party = H.l.party ∧ a.transcript.task = H.l.task ∧
      a.result = some (some pool) ∧
      signingHere H.l.task H.l.party pool tsL m = .ask (.spend pool.key pool.A m) (fun mu => .send { echo := H.l.task.parties } (Kw mu)) ∧
      (onlineWire X ch rd.c o ((feedBelow t u).hedged p.hedge c)).2 =
        (({ (onOf ((feedBelow t u).hedged p.hedge c)).1.1 with links := (onOf ((feedBelow t u).hedged p.hedge c)).1.1.links ++
            [onlineOpen X l (onOf ((feedBelow t u).hedged p.hedge c)).1.2.2.2.runs.length tsL m] },
          ((onOf ((feedBelow t u).hedged p.hedge c)).1.2.2.1,
            onlineSettled X (onOf ((feedBelow t u).hedged p.hedge c)).1.2.2.2 e a pool tsL m Kw),
          (onOf ((feedBelow t u).hedged p.hedge c)).2), ⟨((feedBelow t u).hedged p.hedge c).2.1.2, 0⟩))
    (p' : Paused G (Last Bool))
    (hM : MirrorL k.K (onOf b3) (onOf ((feedBelow t u).hedged p.hedge c)).1.1.links.length p' keep (serve dL keep) onlineFin pure)
    (c' : Chain (DutyQ B W)) (hc'duty : c'.duty = .online rb' ts m wv) (hc'left : c'.left = none)
    (hat : ChainAt X ((onlineRun X.K dL keep pool o).run H) c' p')
    (hrisky : ∀ z ∈ pointsAsked X ((onlineRun X.K dL keep pool o).run H).run (Line.start c'.tape none), Risky z → ¬ Bad X z)
    (pts : List Point) (hgood : ∀ z ∈ hist ++ pts, ¬ Bad X z) (hst : ¬ Collides X hist pts)
    (hct : ChainTied pq k.K X t.st.committees (onOf b3) (relayOnlineRun t.st.links rd b ts m) c')
    (hob : b.2 ≤ p.started)
    (hbd : (startedQ { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 }
      b.2 rb' c' (q.party.host.enter ⟨u, f, w.disk h, c⟩) (SignerQ.approval X ((pq.ops X).keyShare rb) m)).party.Bounded)
    (hcbr : ∀ h2 p2 b2 rd2, t.st.procs h2 = some p2 → p2.ready.lookup b2 = some rd2 → rd2.c = rd.c → h2 = h ∧ b2 = b.2)
    (hnew : ReadyOne X pq { t.held with opened := (τ.party, m) :: t.held.opened, traces := t.held.traces ++ [τ] } (onOf b3)
      (relayOnlineProc { p with calls := p.calls + 1 } t.st.links rd b ts m) b.2 rb')
    (hrw : ∃ d0, (h, (w.started h).1, (p.number, b.2), d0) ∈ w.ledger.runs ∧ (∀ j, w.SignsIn d0 j ↔ j ∈ H.l.task.parties) ∧
      ∃ a' rec, w.HoldsShare k h a' rec ∧ List.ofFn a' = rd.parts.getD 3 [] ∧ rec.called = rd.parts.getD 5 [] ∧
        ∃ z : Party G × KeyInfo × Vals, t.state.stored[t.st.placeOf h a']? = some z ∧ z.2.1.keyNo = pool.key.keyNo) :
    Tied k N fin out last X pq (n + 1) (hist ++ pts)
      (w.take h (.openSigning b o) (.ok (.started (some (q.number, q.party.started + 1)) (msgOf mw),
        startedQ { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 }
          b.2 rb' c' (q.party.host.enter ⟨u, f, w.disk h, c⟩) (SignerQ.approval X ((pq.ops X).keyShare rb) m)))).2
      ((onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2,
        { t.held with opened := (τ.party, m) :: t.held.opened, traces := t.held.traces ++ [τ] }, unfeed b3) := by
  obtain ⟨hpt, hcalls, hkg0, hkg1, hfiles⟩ := (ht.procs h).2 q p hwq hp
  have hh : ∀ z ∈ hist, z ∈ hist ++ pts := fun z hz => List.mem_append_left _ hz
  have hfs : (startedQ { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 }
      b.2 rb' c' (q.party.host.enter ⟨u, f, w.disk h, c⟩) (SignerQ.approval X ((pq.ops X).keyShare rb) m)).party.host.files = w.disk h := by
    simp [startedQ, prune, Host.enter]
  rw [take_keep w h _ _ _ hfs (ht.fit h)]
  obtain ⟨l0, e0, a0, Kw, hl0, hat0, ha0, hseat0, hdgt0, hkept0, hsig0, hw2⟩ := hws
  have hps : ∀ h2, (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2.procs h2 =
      update t.st.procs h (some (relayOnlineProc { p with calls := p.calls + 1 } t.st.links rd b ts m)) h2 := by
    intro h2; simp only [onlineAfter, relayOnlineProc, relayOnlineRun, St.put, Function.update_idem]
  have hlk : (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2.links =
      t.st.links + 1 := by simp only [onlineAfter, St.put]
  subst hb3
  refine {
    coreBare := ?coreBare
    apart := ?apart
    pk := ⟨ht.pk.1, ht.pk.2.1, ht.pk.2.2⟩
    committees := ht.committees.congr rfl rfl hh
    procs := ?procs
    ready := ?ready
    disks := fun h' => (ht.disks h').congr rfl rfl rfl rfl
    made := ht.made
    broke := ht.broke
    count := ?count
    ledger := ?ledger
    stored := { ht.stored with }
    wire := ?wire
    titles := ht.titles
    grantFacts := ht.grantFacts
    committeeKeys := ht.committeeKeys
    noClash := ht.noClash
    caps := ?caps
    fit := ht.fit
    reports := ?reports
    numbered := ?numbered
    hosted := ?hosted
    honestParties := ?honestSeats
    below := ?below
    wired := ?wired
    startsHeld := ?startsHeld
    takes := ?takes
    grantBytes := fun g0 hg0 hn => (ht.grantBytes g0 hg0 hn).mono hh
    approvalBytes := ?approvalBytes
    started := ?started
    approvals := ?approvals
    good := hgood
    linksOnce := ?linksOnce
    runsIn := ?runsIn
    ringSeeds := ?ringSeeds
    bounded := ?bounded
    wroteFresh := ?wroteFresh
    homes := ?homes
    named := ?named
    readyOnce := ?readyOnce
    readyPhases := ?readyWaves
    recPairs := ?recPairs
    recShare := ?recShare
    keysSeen := ?keysSeen
    joinSeen := ?joinSeen }
  case named =>
    have hlen' : (onOf ((feedBelow t u).hedged p.hedge c)).1.1.links.length = t.st.links := ht.wire.links
    have htr : ∀ r : RunOf G, r.c < t.st.links → RunNamed t.below t.held r →
        RunNamed (Beside.below (((onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2,
          { t.held with opened := (τ.party, m) :: t.held.opened, traces := t.held.traces ++ [τ] },
          unfeed (lowerOf (onlineWire X ch rd.c o ((feedBelow t u).hedged p.hedge c)))) : Beside k N fin out last))
          ({ t.held with opened := (τ.party, m) :: t.held.opened, traces := t.held.traces ++ [τ] }) r := by
      intro r hr hN
      have hc : r.c < (onOf ((feedBelow t u).hedged p.hedge c)).1.1.links.length := by rw [hlen']; exact hr
      refine hN.mono ?_ ?_ (fun y hy => ?_) (fun y hy => hy)
      · simp only [Beside.below, unfeed, lowerOf]; rw [hw2]; simp only
        rw [List.getElem?_append_left hc]; rfl
      · rintro key ⟨l, e, a, k', h1, h2, h3, h4, h5⟩
        obtain ⟨a', ha', hwa⟩ := onlineSettled_wait (X := X) ha0 tsL m Kw h3
        refine ⟨l, e, a', k', ?_, h2, ?_, by rw [hwa]; exact h4, h5⟩
        · simp only [Beside.below, unfeed, lowerOf]; rw [hw2]; simp only
          rw [List.getElem?_append_left hc]; exact h1
        · simp only [Beside.below, unfeed, lowerOf]; rw [hw2]; exact ha'
      · simp only [Beside.below, unfeed, lowerOf]; rw [hw2]; exact hy
    intro h1 q1 p1 hq1 hp1 e he hwait
    have hp1' := hp1
    erw [hps] at hp1'
    by_cases eh : h1 = h
    · subst eh
      simp only [update_self] at hq1 hp1'
      obtain rfl := Option.some_inj.mp hq1
      obtain rfl := Option.some_inj.mp hp1'
      simp only [relayOnlineProc, List.mem_cons] at he
      rcases he with rfl | he
      · refine ⟨fun h5 => by simp [relayOnlineRun] at h5, fun h5 => by simp [relayOnlineRun] at h5, fun h5 => ?_⟩
        have := h5.1; simp [relayOnlineRun] at this
      · have hsta : q.party.started = p.started := hpt.started
        have hne : e.1 ≠ q.party.started + 1 := by have := hpt.fresh e he; rw [hsta]; omega
        simp only [startedQ, prune, Function.update_of_ne hne] at hwait
        exact htr e.2 ((ht.linksOnce.1 h1 p hp).1 e he) (ht.named h1 q p hwq hp e he hwait)
    · simp only [update_of_ne eh] at hq1 hp1'
      exact htr e.2 ((ht.linksOnce.1 h1 p1 hp1').1 e he) (ht.named h1 q1 p1 hq1 hp1' e he hwait)
  case keysSeen =>
    intro e he
    exact List.mem_append_left _ (ht.keysSeen e (by simpa [Beside.st, onlineAfter, St.put] using he))
  case joinSeen =>
    intro h' q₁ hq₁ a en he
    by_cases e : h' = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
      obtain ⟨rho, T, hk, hm⟩ := ht.joinSeen h' q hwq a en (by simpa [startedQ, prune] using he)
      exact ⟨rho, T, hk, List.mem_append_left _ hm⟩
    · simp only [update_of_ne e] at hq₁
      obtain ⟨rho, T, hk, hm⟩ := ht.joinSeen h' q₁ hq₁ a en he
      exact ⟨rho, T, hk, List.mem_append_left _ hm⟩
  case readyOnce =>
    have hr : ∀ h2 p2, (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2.procs h2 = some p2 →
        ∃ p0, t.st.procs h2 = some p0 ∧ p2.ready = p0.ready := by
      intro h2 p2 hp2
      erw [hps] at hp2
      by_cases e : h2 = h
      · subst e; simp only [update_self] at hp2; obtain rfl := Option.some_inj.mp hp2
        exact ⟨p, hp, rfl⟩
      · simp only [update_of_ne e] at hp2; exact ⟨p2, hp2, rfl⟩
    intro h1 p1 h2 p2 b1 r1 b2 r2 hp1 hp2 hl1 hl2 hc
    obtain ⟨p1', hp1', e1⟩ := hr h1 p1 hp1
    obtain ⟨p2', hp2', e2⟩ := hr h2 p2 hp2
    rw [e1] at hl1; rw [e2] at hl2
    exact ht.readyOnce h1 p1' h2 p2' b1 r1 b2 r2 hp1' hp2' hl1 hl2 hc
  case recPairs =>
    intro y hy e he a bb rc hd hh hs
    simp only [Beside.wires, Beside.below, Beside.st, unfeed, lowerOf] at hy ⊢; rw [hw2] at hy ⊢
    exact ht.recPairs y hy e (by simpa [Beside.st, onlineAfter, St.put] using he) a bb rc hd hh hs
  case recShare =>
    intro y hy z hz hzy hzy2 e he hye hye2 a bb rc hd hh hs
    simp only [Beside.wires, Beside.state, Beside.below, Beside.st, unfeed, lowerOf] at hy hz ⊢; rw [hw2] at hy hz
    simp only [onlineSettled, onlineState] at hz
    exact ht.recShare y hy z hz hzy hzy2 e (by simpa [Beside.st, onlineAfter, St.put] using he) hye hye2 a bb rc hd hh hs
  case readyWaves =>
    intro h1 p1 b1 r1 hp1 hl1 l e a pool' hlk hat ha hk
    have hp1' := hp1
    erw [hps] at hp1'
    obtain ⟨p0, hp0, hready, hnum0⟩ : ∃ p0, t.st.procs h1 = some p0 ∧ p1.ready = p0.ready ∧ p1.number = p0.number := by
      by_cases e' : h1 = h
      · subst e'; simp only [update_self] at hp1'; obtain rfl := Option.some_inj.mp hp1'; exact ⟨p, hp, rfl, rfl⟩
      · simp only [update_of_ne e'] at hp1'; exact ⟨p1, hp1', rfl, rfl⟩
    rw [hready] at hl1
    have hlen' : (onOf ((feedBelow t u).hedged p.hedge c)).1.1.links.length = t.st.links := ht.wire.links
    have hc : r1.c < (onOf ((feedBelow t u).hedged p.hedge c)).1.1.links.length := by
      rw [hlen']; exact (ht.linksOnce.1 h1 p0 hp0).2 b1 r1 hl1
    simp only [Beside.below, unfeed, lowerOf] at hlk ha; rw [hw2] at hlk ha
    simp only at hlk ha
    rw [List.getElem?_append_left hc] at hlk
    have hkne : a.result ≠ none := by rw [hk]; simp
    have hled : ∀ d0, (h1, (w.started h1).1, (p0.number, b1), d0) ∈ w.ledger.runs →
        (h1, (w.started h1).1, (p1.number, b1), d0) ∈ (World.ledger { w with proc := update w.proc h (some (startedQ { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 } b.2 rb' c' (q.party.host.enter ⟨u, f, w.disk h, c⟩) (SignerQ.approval X ((pq.ops X).keyShare rb) m))), calls := update w.calls h (w.calls h + 1), log := ⟨h, (w.started h).1, (w.started h).2, .openSigning b o, .started (some (q.number, q.party.started + 1)) (msgOf mw), w.disk h⟩ :: w.log }).runs := by
      intro d0 hd0
      rw [ledger_cons w _ _ rfl, (ledger_online (X := X) w.ledger _ b o rfl (by rw [ht.ledger.disks])).2.2.1, hnum0]; exact hd0
    rcases onlineSettled_get (X := X) ha0 tsL m Kw ha hkne with ⟨rfl, rfl⟩ | ⟨-, ha'⟩
    · have hp' : pool' = { pool with image := fun x => if x ∈ tsL then none else pool.image x } := by
        simpa using hk.symm
      obtain ⟨⟨d0, hd0, hseats, a', rec, hrec, e3, e5, z, hz, hzof⟩, hn3, hlist⟩ :=
        ht.readyPhases h1 p0 b1 r1 hp0 hl1 l e a0 pool hlk hat ha0 hkept0
      refine ⟨⟨d0, hled d0 hd0, hseats, a', rec, hrec, e3, e5, z, ?_, by rw [hp']; exact hzof⟩, hn3, hlist⟩
      simp only [Beside.state, Beside.below, Beside.st, unfeed, lowerOf]
      simp only [hw2]
      simp only [onlineSettled, onlineState, onlineAfter, St.put, St.placeOf]; exact hz
    · obtain ⟨⟨d0, hd0, hseats, a', rec, hrec, e3, e5, z, hz, hzof⟩, hn3, hlist⟩ :=
        ht.readyPhases h1 p0 b1 r1 hp0 hl1 l e a pool' hlk hat ha' hk
      refine ⟨⟨d0, hled d0 hd0, hseats, a', rec, hrec, e3, e5, z, ?_, hzof⟩, hn3, hlist⟩
      simp only [Beside.state, Beside.below, Beside.st, unfeed, lowerOf]
      simp only [hw2]
      simp only [onlineSettled, onlineState, onlineAfter, St.put, St.placeOf]; exact hz
  case bounded =>
    intro h' q₁ hq₁
    by_cases e : h' = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁; exact hbd
    · simp only [update_of_ne e] at hq₁; exact ht.bounded h' q₁ hq₁
  case wroteFresh =>
    intro h' q₁ a P y hq₁ hwr hP
    rw [ledger_cons w _ _ rfl, step_wrote _ _ (by show w.ledger.disks h = w.disk h; rw [ht.ledger.disks])] at hwr
    by_cases e : h' = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
      exact (ht.wroteFresh h' q a P y hwq hwr hP).trans (by simp [startedQ, prune])
    · simp only [update_of_ne e] at hq₁; exact ht.wroteFresh h' q₁ a P y hq₁ hwr hP
  case homes =>
    intro h' p₁ hp₁ e he hk
    have hp₁' := hp₁
    erw [hps] at hp₁'
    by_cases e' : h' = h
    · subst e'; simp only [update_self] at hp₁'; obtain rfl := Option.some_inj.mp hp₁'
      simp only [relayOnlineProc] at he
      rcases List.mem_cons.1 he with rfl | he
      · simp [relayOnlineRun] at hk
      · exact ht.homes h' p hp e he hk
    · simp only [update_of_ne e'] at hp₁'; exact ht.homes h' p₁ hp₁' e he hk
  case numbered =>
    refine ⟨fun e he => ?_, fun h' hh' => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ht.numbered.2 h (by rw [hwq]; exact Option.some_ne_none _)
      · exact ht.numbered.1 e he
    · by_cases e : h' = h
      · subst e; exact ht.numbered.2 h' (by rw [hwq]; exact Option.some_ne_none _)
      · exact ht.numbered.2 h' (by simpa [update_of_ne e] using hh')
  case startsHeld =>
    intro e he d0 hc
    rcases List.mem_cons.1 he with rfl | he
    · cases hc
    · exact ht.startsHeld e he d0 hc
  case takes =>
    intro h' q₁ hq₁
    by_cases e : h' = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁; exact ht.takes h' q hwq
    · simp only [update_of_ne e] at hq₁; exact ht.takes h' q₁ hq₁
  case approvalBytes =>
    intro h' q₁ hq₁
    by_cases e : h' = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁; exact (ht.approvalBytes h' q hwq).mono hh
    · simp only [update_of_ne e] at hq₁; exact (ht.approvalBytes h' q₁ hq₁).mono hh
  case started =>
    intro h' q₁ hq₁
    by_cases e : h' = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁; exact ht.started h' q hwq
    · simp only [update_of_ne e] at hq₁; exact ht.started h' q₁ hq₁
  case caps =>
    exact caps_nostart w _ ⟨h, (w.started h).1, (w.started h).2, .openSigning b o, .started (some (q.number, q.party.started + 1)) (msgOf mw), w.disk h⟩
      (fun d => ⟨fun e => (by cases e), fun e => (by cases e)⟩) ht.caps _ rfl rfl
  case ringSeeds =>
    simp only [Beside.below, unfeed, lowerOf]; rw [hw2]; exact ht.ringSeeds
  case wired =>
    simp only [Beside.wires, unfeed, lowerOf]; rw [hw2]; exact ht.wired
  case count =>
    have h32 : tsL.length ≤ 32 := by
      obtain ⟨-, -, -, hpw, him'⟩ := hT
      exact length_le_of_rising32 hpw fun τ hτ => by
        by_contra hc; exact him' τ hτ (him τ (by omega))
    refine ⟨?_, ?_, ?_⟩
    · show (t.held.traces ++ [τ]).length ≤ 2 * (n + 1); rw [List.length_append]; have := ht.count.1; simp; omega
    · show t.st.links + 1 ≤ 2 * (n + 1); have := ht.count.2.1; omega
    · simp only [Beside.state, Beside.below, unfeed, lowerOf]; rw [hw2]
      show (onlineSettled X t.state e0 a0 pool tsL m Kw).attemptsSpent ≤ 32 * (n + 1)
      simp only [onlineSettled, onlineState]
      have := ht.count.2.2
      split_ifs <;> omega
  case hosted =>
    intro h2 p2 hp2
    replace hp2 := (hps h2).symm.trans hp2
    by_cases e : h2 = h
    · subst e; simp only [update_self, Option.some.injEq] at hp2; subst hp2
      refine ⟨fun e0 he0 => ?_, fun b' rd' hb' => (ht.hosted h2 p hp).2 b' rd' hb'⟩
      rcases List.mem_cons.1 he0 with rfl | he0
      · exact (ht.hosted h2 p hp).2 b.2 rd hl
      · exact (ht.hosted h2 p hp).1 e0 he0
    · simp only [update_of_ne e] at hp2; exact ht.hosted h2 p2 hp2
  case linksOnce =>
    suffices L : (∀ h2 p2, (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2.procs h2 = some p2 → (∀ e ∈ p2.runs, e.2.c < (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2.links) ∧
        ∀ bb rr, p2.ready.lookup bb = some rr → rr.c < (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2.links) ∧
      (∀ h2 p2 h3 p3, (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2.procs h2 = some p2 → (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2.procs h3 = some p3 → ∀ e ∈ p2.runs, ∀ e' ∈ p3.runs,
        e.2.c = e'.2.c → h2 = h3 ∧ e = e') ∧
      (∀ h2 p2 h3 p3, (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2.procs h2 = some p2 → (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2.procs h3 = some p3 → ∀ e ∈ p2.runs, ∀ bb rr,
        p3.ready.lookup bb = some rr → e.2.c ≠ rr.c) from L
    simp only [hlk]
    have hmem : ∀ h2 p2 (e : ℕ × RunOf G), update t.st.procs h (some (relayOnlineProc { p with calls := p.calls + 1 } t.st.links rd b ts m)) h2 = some p2 → e ∈ p2.runs →
        (h2 = h ∧ e.2.c = t.st.links ∧ e = (p.started + 1, relayOnlineRun t.st.links rd b ts m)) ∨ ∃ p3, t.st.procs h2 = some p3 ∧ e ∈ p3.runs := by
      intro h2 p2 e hp2 he
      by_cases eh : h2 = h
      · subst eh; simp only [update_self, Option.some.injEq] at hp2; subst hp2
        rcases List.mem_cons.1 he with rfl | he
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr ⟨p, hp, he⟩
      · simp only [update_of_ne eh] at hp2; exact Or.inr ⟨p2, hp2, he⟩
    have hrdy : ∀ h2 p2, update t.st.procs h (some (relayOnlineProc { p with calls := p.calls + 1 } t.st.links rd b ts m)) h2 = some p2 →
        ∃ p3, t.st.procs h2 = some p3 ∧ p2.ready = p3.ready := by
      intro h2 p2 hp2
      by_cases eh : h2 = h
      · subst eh; simp only [update_self, Option.some.injEq] at hp2; subst hp2; exact ⟨p, hp, rfl⟩
      · simp only [update_of_ne eh] at hp2; exact ⟨p2, hp2, rfl⟩
    have hL := ht.linksOnce
    refine ⟨fun h2 p2 hp2 => ⟨fun e he => ?_, fun b' rd' hb' => ?_⟩, fun h2 p2 h3 p3 hp2 hp3 e he e' he' hc => ?_,
      fun h2 p2 h3 p3 hp2 hp3 e he b' rd' hb' => ?_⟩
    · replace hp2 := (hps h2).symm.trans hp2
      rcases hmem h2 p2 e hp2 he with ⟨-, hc, -⟩ | ⟨p4, hp4, he4⟩
      · omega
      · have := (hL.1 h2 p4 hp4).1 e he4; omega
    · replace hp2 := (hps h2).symm.trans hp2
      obtain ⟨p4, hp4, er⟩ := hrdy h2 p2 hp2
      rw [er] at hb'
      have := (hL.1 h2 p4 hp4).2 b' rd' hb'; omega
    · replace hp2 := (hps h2).symm.trans hp2; replace hp3 := (hps h3).symm.trans hp3
      rcases hmem h2 p2 e hp2 he with ⟨eh, hc1, rfl⟩ | ⟨p4, hp4, he4⟩ <;>
        rcases hmem h3 p3 e' hp3 he' with ⟨eh', hc2, rfl⟩ | ⟨p5, hp5, he5⟩
      · exact ⟨eh.trans eh'.symm, rfl⟩
      · have := (hL.1 h3 p5 hp5).1 e' he5; omega
      · have := (hL.1 h2 p4 hp4).1 e he4; omega
      · exact hL.2.1 h2 p4 h3 p5 hp4 hp5 e he4 e' he5 hc
    · replace hp2 := (hps h2).symm.trans hp2; replace hp3 := (hps h3).symm.trans hp3
      obtain ⟨p5, hp5, er⟩ := hrdy h3 p3 hp3
      rw [er] at hb'
      rcases hmem h2 p2 e hp2 he with ⟨-, hc1, -⟩ | ⟨p4, hp4, he4⟩
      · have := (hL.1 h3 p5 hp5).2 b' rd' hb'; omega
      · exact hL.2.2 h2 p4 h3 p5 hp4 hp5 e he4 b' rd' hb'
  case approvals =>
    intro h2 q₁ p₁ hq₁ hp₁
    replace hp₁ := (hps h2).symm.trans hp₁
    by_cases e : h2 = h
    · subst e
      simp only [update_self] at hq₁ hp₁
      obtain rfl := Option.some_inj.mp hq₁
      obtain rfl := Option.some_inj.mp hp₁
      have hA := ht.approvals h2 q p hwq hp
      obtain ⟨rd', hl', -, hnamed, -⟩ := (ht.ready h2 q p hwq hp).1 b.2 rb hrb
      have erd : rd' = rd := by rw [hl] at hl'; exact (Option.some_inj.mp hl').symm
      subst rd'
      have hsta : q.party.started = p.started := hpt.started
      have hfr : ∀ e0 ∈ p.runs, e0.1 ≤ p.started := hpt.fresh
      refine ⟨hA.names, hA.pairs, hA.held, hA.party, fun nm m0 => hA.duty nm m0, fun x hx => hh _ (hA.seen x hx), hA.inj,
        ?_, hA.lens, hA.size.trans (Nat.le_succ _), ?_, ?_⟩
      · intro r a hw hwt
        simp only [startedQ, prune] at hw hwt
        by_cases er : r = q.party.started + 1
        · subst er
          simp only [update_self, Option.isSome_some, if_true, Option.some.injEq] at hw
          subst hw
          refine ⟨(p.started + 1, relayOnlineRun t.st.links rd b ts m), List.mem_cons_self .., by simp [relayOnlineProc, hsta], rfl, ?_⟩
          simp only [relayOnlineRun, SignerQ.approval]; rw [hnamed]
        · simp only [Function.update_of_ne er] at hw hwt
          rw [if_pos hwt] at hw
          obtain ⟨e0, he0, h1, h2', h3'⟩ := hA.phases r a hw hwt
          exact ⟨e0, List.mem_cons_of_mem _ he0, h1, h2', h3'⟩
      · intro r a hw hwt e0 he0 her hek
        simp only [startedQ, prune] at hw hwt
        rcases List.mem_cons.1 he0 with rfl | he0
        · exact h3.2
        · have hne : r ≠ q.party.started + 1 := by have := hfr e0 he0; rw [hsta]; omega
          simp only [Function.update_of_ne hne] at hw hwt
          rw [if_pos hwt] at hw
          exact hA.phasesHeld r a hw hwt e0 he0 her hek
      · intro e0 he0 hek hwt
        simp only [startedQ, prune] at hwt ⊢
        rcases List.mem_cons.1 he0 with rfl | he0
        · simp [hsta]
        · have hne : e0.1 ≠ q.party.started + 1 := by have := hfr e0 he0; rw [hsta]; omega
          simp only [Function.update_of_ne hne] at hwt ⊢
          rw [if_pos hwt]
          exact hA.runsOnline e0 he0 hek hwt
    · simp only [update_of_ne e] at hq₁ hp₁
      exact (ht.approvals h2 q₁ p₁ hq₁ hp₁).mono hh rfl
  case coreBare =>
    exact coreBare_wire k X ch (s := onOf ((feedBelow t u).hedged p.hedge c)) ht.coreBare (.sign rd.c o) ⟨((feedBelow t u).hedged p.hedge c).2.1.2, 0⟩
  case apart =>
    exact (wire_framed k X ch (s := onOf ((feedBelow t u).hedged p.hedge c)) ht.apart ht.runsIn (.sign rd.c o) ⟨((feedBelow t u).hedged p.hedge c).2.1.2, 0⟩).1
  case runsIn =>
    exact (wire_framed k X ch (s := onOf ((feedBelow t u).hedged p.hedge c)) ht.apart ht.runsIn (.sign rd.c o) ⟨((feedBelow t u).hedged p.hedge c).2.1.2, 0⟩).2.1
  case ledger =>
    simp only [Beside.state, Beside.below, unfeed, lowerOf]; rw [hw2]
    obtain ⟨hrecs, hreports, hruns, hwaves⟩ := onlineSettled_keeps (X := X) t.state e0 a0 pool tsL m Kw ha0
    have hsp : ∀ h2 p2, (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2.procs h2 = some p2 →
        ∃ p0, t.st.procs h2 = some p0 ∧ (∀ x ∈ p2.approved, x ∈ p0.approved) ∧
          (∀ b rd, p2.ready.lookup b = some rd → p0.ready.lookup b = some rd) ∧ p2.number = p0.number := by
      intro h2 p2 hp2
      rw [hps h2] at hp2
      by_cases e : h2 = h
      · subst e; simp only [update_self] at hp2; obtain rfl := Option.some_inj.mp hp2
        exact ⟨p, hp, fun _ h => h, fun _ _ h => h, rfl⟩
      · simp only [update_of_ne e] at hp2; exact ⟨p2, hp2, fun _ h => h, fun _ _ h => h, rfl⟩
    have hopen := online_opening_noted ht.ledger ht.committees ⟨h, (w.started h).1, (w.started h).2, .openSigning b o, .started (some (q.number, q.party.started + 1)) (msgOf mw), w.disk h⟩ h p hp b o rfl rfl rfl rfl hnum rd hl m
      (openingOf_of h2) h3.2 τ.party hτseat (by rw [hτseat]; exact (ht.hosted h p hp).2 b.2 rd hl)
    refine ledgerTied_onlineStarted (s' := (onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m (some mw)).2) ht.ledger { w with proc := update w.proc h (some (startedQ { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 } b.2 rb' c' (q.party.host.enter ⟨u, f, w.disk h, c⟩) (SignerQ.approval X ((pq.ops X).keyShare rb) m))), calls := update w.calls h (w.calls h + 1), log := ⟨h, (w.started h).1, (w.started h).2, .openSigning b o, .started (some (q.number, q.party.started + 1)) (msgOf mw), w.disk h⟩ :: w.log } ⟨h, (w.started h).1, (w.started h).2, .openSigning b o, .started (some (q.number, q.party.started + 1)) (msgOf mw), w.disk h⟩ rfl rfl rfl rfl (fun h' hh' => ?_) b o rfl rfl rfl rfl hsp hrecs hruns
      τ.party m τ hopen ?_
    · by_cases e : h' = h
      · subst e; intro e; rw [e] at hwq; cases hwq
      · intro e2; apply hh'; simp only [update_of_ne e]; exact e2
    intro y hy
    rw [hwaves] at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · refine Or.inr (online_new_noted ht.ledger ⟨h, (w.started h).1, (w.started h).2, .openSigning b o, .started (some (q.number, q.party.started + 1)) (msgOf mw), w.disk h⟩ h p hp b o rfl rfl rfl rfl hnum ⟨_, _, rfl⟩ rd hl m
        (openingOf_of h2) _ rfl ?_)
      simp only [hdgt0]
      exact hrw
    · exact Or.inl hy
  case reports =>
    simp only [Beside.below, Beside.held, unfeed, lowerOf]; rw [hw2]
    refine ReportsNamed.mono ht.reports (fun y hy => hy) (fun x hx => by simp only [onlineSettled, onlineState]; exact hx) (fun y hy => hy) ?_
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inr (fun rb h => by cases h)
    · exact Or.inl he
  case procs =>
    have hF := (wire_framed k X ch (s := onOf ((feedBelow t u).hedged p.hedge c)) ht.apart ht.runsIn (.sign rd.c o) ⟨((feedBelow t u).hedged p.hedge c).2.1.2, 0⟩).2.2
    obtain ⟨hrecs0, -, -, -⟩ := onlineSettled_keeps (X := X) t.state e0 a0 pool tsL m Kw ha0
    have hsound : q.party.host.sound = true := by
      have hd' := hpt.mem.dead
      rw [hdead] at hd'
      cases hh2 : q.party.host.sound
      · rw [hh2] at hd'; cases hd'
      · rfl
    exact procs_after_online ht hwq hp (relayOnlineRun t.st.links rd b ts m) c' b.2 rd.c _ _ (onOf _) p.hedge c τ
      (fun _ => rfl) (fun _ => rfl) rfl hps ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, by rw [ht.wire.traces]; rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl, fun x hx => by simp [startedQ, prune, Function.update_of_ne hx]⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by rw [hrb]; rfl) hsound ⟨rfl, rfl⟩ ⟨hlive, hτseat, fun _ => hjoin, fun h5 => absurd rfl h5, fun h1 => (by rcases h1 with h1 | h1 <;> cases h1), fun h2 => (by simp [relayOnlineRun] at h2)⟩
      hF ht.runsIn (by simp only [onOf, lowerOf]; rw [hw2]; exact hrecs0)
      (fun h2 p2 hp2 e he => ht.linksOnce.2.2 h2 p2 h p hp2 hp e he b.2 rd hl) hct hob hlk.symm.le
  case wire =>
    simp only [Beside.wires, Beside.st, Beside.held, unfeed, lowerOf]; rw [hw2]
    refine ⟨ht.wire.committees, ?_, ?_, ht.wire.recs, ht.wire.recsOf⟩
    · show (t.wires.links ++ [_]).length = _; rw [List.length_append, ht.wire.links]; exact hlk.symm
    · show (t.held.traces ++ [τ]).length = _; rw [List.length_append, ht.wire.traces]; exact hlk.symm
  case ready =>
    have hF := (wire_framed k X ch (s := onOf ((feedBelow t u).hedged p.hedge c)) ht.apart ht.runsIn (.sign rd.c o) ⟨((feedBelow t u).hedged p.hedge c).2.1.2, 0⟩).2.2
    exact ready_after_online ht hwq hp b.2 rd.c rb' _ _ (onOf _) p.hedge c τ (fun _ => rfl) hps ⟨rfl, rfl⟩
      (by simp [startedQ, prune]) rfl hF ht.runsIn hcbr hnew
  case honestSeats =>
    intro h2 p2 hp2
    replace hp2 := (hps h2).symm.trans hp2
    by_cases eh : h2 = h
    · subst eh
      simp only [update_self, Option.some.injEq] at hp2
      subst hp2
      obtain ⟨hr, hrd⟩ := ht.honestParties h2 p hp
      refine ⟨fun e he => ?_, fun b' rd' hb' => hrd b' rd' hb'⟩
      simp only [relayOnlineProc, List.mem_cons] at he
      rcases he with rfl | he
      · exact hrd b.2 rd hl
      · exact hr e he
    · simp only [update_of_ne eh] at hp2
      exact ht.honestParties h2 p2 hp2
  case below =>
    obtain ⟨r1, r2, r3, r4, r5⟩ := ht.below
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Beside.below, Beside.st, unfeed, lowerOf]
      rw [hw2]
      simpa [onlineAfter, St.put, Beside.below, Beside.st, onOf, feedBelow, Lower.hedged] using Nat.le_succ_of_le r1
    · intro c0
      have := r2 c0
      simp only [Beside.below, unfeed, lowerOf]
      rw [hw2]
      simp only [Beside.st, Beside.below, onOf, feedBelow, Lower.hedged, onlineAfter, St.put] at this ⊢
      split_ifs at this ⊢ <;> omega
    · intro y hy
      simp only [Beside.below, unfeed, lowerOf] at hy
      rw [hw2] at hy
      obtain ⟨z, hz, z1, z2⟩ := r3 y (by simpa [Beside.below, onOf, feedBelow, Lower.hedged] using hy)
      refine ⟨z, ?_, z1, z2⟩
      simp only [Beside.state, Beside.below, unfeed, lowerOf]
      rw [hw2]
      simpa [onlineSettled, onlineState, Beside.state, Beside.below, onOf, feedBelow, Lower.hedged] using hz
    · simp only [Beside.below, unfeed, lowerOf]
      rw [hw2]
      simpa [Beside.st, Beside.below, onOf, feedBelow, Lower.hedged, onlineAfter, St.put] using r4
    · simp only [Beside.below, unfeed, lowerOf]
      rw [hw2]
      simpa [Beside.below, onOf, feedBelow, Lower.hedged] using r5

end Refine.MoulinMajorityFull
