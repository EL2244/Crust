import Refine.MoulinMajorityFull.Proof.ClaimStep
import Refine.MoulinMajorityFull.Proof.ClaimTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

theorem take_keep (w : World (partyQ (G := G) pq) X) (h : Party G) (x : Public) (z : Shown) (q' : SignerQ B W)
    (hf : q'.party.host.files = w.disk h) (hfit : Fit (w.disk h)) :
    w.take h x (.ok (z, q')) = (z, { w with
      proc := update w.proc h (some q'), calls := update w.calls h (w.calls h + 1),
      log := ⟨h, (w.started h).1, (w.started h).2, x, z, w.disk h⟩ :: w.log }) := by
  have hk : Keeps' (w.disk h) ((partyQ (G := G) pq).disk X q') := by
    show Keeps' (w.disk h) q'.party.host.files
    rw [hf]; intro _ _; rfl
  unfold World.take; rw [returned_of_ok]; simp only
  have hF : Fit ((partyQ (G := G) pq).disk X q') := by
    show Fit q'.party.host.files
    rw [hf]; exact hfit
  rw [if_neg (not_not.2 ⟨hk, hF⟩)]
  show (z, { w with
    proc := update w.proc h (some q'), calls := update w.calls h (w.calls h + 1),
    disk := update w.disk h q'.party.host.files,
    log := ⟨h, (w.started h).1, (w.started h).2, x, z, q'.party.host.files⟩ :: w.log }) = _
  rw [hf, Function.update_eq_self]

theorem DiskTied.congr {s s' : St G} {d d' : Hosts G} {h : Party G} {disk : Dig → Option Bytes}
    (hD : DiskTied k X s d h disk) (hs : s'.stored = s.stored) (hpk : s'.pk = s.pk) (hro : s'.committees = s.committees)
    (hd : d'.disk = d.disk) : DiskTied k X s' d' h disk := by
  have hby : ∀ y, s'.committeeBy y = s.committeeBy y := fun y => by simp only [St.committeeBy, hro]
  exact ⟨fun a b e => by rw [hs, hd]; exact hD.toStored a b e, fun e he => hD.ofStored e (hs ▸ he),
    fun y hy => by rw [hs]; exact hD.ofDuty y (hd ▸ hy), fun y nm l1 l2 => by rw [hpk, hs]; exact hD.keyShares y nm l1 l2,
    fun y nm r b hl e => by rw [hby]; rw [hpk] at e; exact hD.committees y nm r b hl e⟩

theorem CommitteesTied.congr {hist hist' : List Point} {ws : List (ℕ × Bytes)} {s s' : St G} {d d' : Hosts G}
    (hR : CommitteesTied X hist ws s d) (hs : s'.committees = s.committees) (hd : d'.committees = d.committees)
    (hh : ∀ z ∈ hist, z ∈ hist') : CommitteesTied X hist' ws s' d' :=
  ⟨hs ▸ hR.world, hs ▸ hR.hashes, by rw [hd, hs]; exact hR.duty, hs ▸ hR.laid, hs ▸ hR.bytes, hs ▸ hR.inj,
    fun x hx => hh _ (hR.seen x (hs ▸ hx))⟩

theorem readyTied_traces {pq : QParts B W} {d d' : Hosts G} {os : OnState G} {p : Proc G} {q : SignerQ B W}
    (hr : ReadyTied X pq d os p q) (ht : d'.traces = d.traces) : ReadyTied X pq d' os p q := by
  unfold ReadyTied at *; rw [ht]; exact hr

theorem ApprovedTied.mono {hist hist' : List Point} {d d' : Hosts G} {h : Party G} {p : Proc G} {q : SignerQ B W}
    (hA : ApprovedTied X hist d h p q) (hh : ∀ z ∈ hist, z ∈ hist') (hd : d'.approved = d.approved) :
    ApprovedTied X hist' d' h p q :=
  { hA with duty := fun nm m => by rw [hd]; exact hA.duty nm m, seen := fun x hx => hh _ (hA.seen x hx) }

theorem ApprovedTied.congr {hist : List Point} {d : Hosts G} {h : Party G} {p p' : Proc G} {q q' : SignerQ B W}
    (hA : ApprovedTied X hist d h p q) (h1 : p'.approved = p.approved) (h2 : p'.runs = p.runs) (h3 : q'.messages = q.messages)
    (h4 : q'.party.messages = q.party.messages) (h5 : q'.party.phases = q.party.phases)
    (h6 : q'.party.waiting = q.party.waiting)
    (h7 : p.calls ≤ p'.calls := by first | exact Nat.le_refl _ | exact Nat.le_succ _ | omega) :
    ApprovedTied X hist d h p' q' := by
  obtain ⟨a, b, c, e, f, g, i, j, l1, l2, l3, l4⟩ := hA
  refine ⟨h1 ▸ a, fun x hx => ?_, fun x v hv => ?_, fun x => ?_, fun nm m => ?_, h1 ▸ g, h1 ▸ i, fun r x hw hwt => ?_,
    h1 ▸ l1, by rw [h1]; exact l2.trans h7, fun r x hw hwt e he e1 e2 => ?_, fun e he e1 e2 => ?_⟩
  · rw [h3]; exact b x (h1 ▸ hx)
  · rw [h3] at hv; rw [h1]; exact c x v hv
  · rw [h4, h3]; exact e x
  · rw [h1]; exact f nm m
  · rw [h5] at hw; rw [h6] at hwt; rw [h2]; exact j r x hw hwt
  · rw [h5] at hw; rw [h6] at hwt; rw [h2] at he; rw [h1]; exact l3 r x hw hwt e he e1 e2
  · rw [h2] at he; rw [h6] at e2; rw [h5]; exact l4 e he e1 e2

theorem WireTied.congr {s s' : St G} {d d' : Hosts G} {ws : Wires G} (hW : WireTied s d ws) (h1 : s'.committees = s.committees)
    (h2 : s'.links = s.links) (h3 : s'.stored = s.stored) (h4 : d'.traces = d.traces) : WireTied s' d' ws :=
  ⟨h1 ▸ hW.committees, h2 ▸ hW.links, by rw [h4, h2]; exact hW.traces, fun e he => by rw [h1]; exact hW.recs e (h3 ▸ he),
    fun y hy => by obtain ⟨e, he, x⟩ := hW.recsOf y hy; rw [h1, h3]; exact ⟨e, he, x⟩⟩

theorem Tied.succ {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) (hh : ∀ z ∈ hist, z ∈ hist') (hgood : ∀ z ∈ hist', ¬ Bad X z) :
    Tied k N fin out last X pq (n + 1) hist' w t := by
  refine { ht with
    committees := ht.committees.congr rfl rfl hh
    good := hgood
    grantBytes := ht.grantBytes.mono hh fun _ hg _ => hg
    approvalBytes := fun h q hq => (ht.approvalBytes h q hq).mono hh
    procs := fun h => ⟨(ht.procs h).1, fun q p hq hp => ?_⟩
    count := ⟨by have := ht.count.1; omega, by have := ht.count.2.1; omega, by have := ht.count.2.2; omega⟩
    approvals := fun h q p hq hp => (ht.approvals h q p hq hp).mono hh rfl
    keysSeen := fun e he => hh _ (ht.keysSeen e he)
    joinSeen := fun h q hq a e he => let ⟨rho, T, e1, e2⟩ := ht.joinSeen h q hq a e he; ⟨rho, T, e1, hh _ e2⟩ }
  obtain ⟨a, b, c, d, e⟩ := (ht.procs h).2 q p hq hp
  exact ⟨a, b, by omega, by omega, e⟩

theorem caps_cons {P : Program G} (w : World P X) (s : St G) (e : Logged G) (hnk : ∀ d, e.call ≠ .start d ∧ e.call ≠ .join d)
    (hc : s.keygen = (w.log.filter fun e => decide e.Keygen).length ∧
      s.keysLed = (w.log.filter fun e => decide (w.LedRun k [1] e)).length ∧
      s.resharingsLed = (w.log.filter fun e => decide (w.LedRun k [3] e)).length)
    (w' : World P X) (hl : w'.log = e :: w.log) (hr : w'.committees = w.committees) :
    s.keygen = (w'.log.filter fun e => decide e.Keygen).length ∧
      s.keysLed = (w'.log.filter fun e => decide (w'.LedRun k [1] e)).length ∧
      s.resharingsLed = (w'.log.filter fun e => decide (w'.LedRun k [3] e)).length := by
  have hK : ¬ e.Keygen := by
    rintro ⟨d, hc, -⟩
    rcases hc with hc | hc
    exacts [(hnk d).1 hc, (hnk d).2 hc]
  have hL : ∀ c, ¬ w'.LedRun k c e := by rintro c ⟨d, hc, -, -⟩; exact (hnk d).1 hc
  have hLR : ∀ c (e' : Logged G), w'.LedRun k c e' ↔ w.LedRun k c e' := by
    intro c e'; simp only [World.LedRun, World.Leads, World.Lists, hr]
  obtain ⟨c1, c2, c3⟩ := hc
  rw [hl]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.filter_cons_of_neg (by simpa using hK), c1]
  · rw [List.filter_cons_of_neg (by simpa using hL [1]), c2]; congr 1; exact List.filter_congr fun e' _ => by simp [hLR]
  · rw [List.filter_cons_of_neg (by simpa using hL [3]), c3]; congr 1; exact List.filter_congr fun e' _ => by simp [hLR]

theorem lists_iff {P : Program G} {hist : List Point} {w : World P X} {s : St G} {d : Hosts G}
    (hR : CommitteesTied X hist w.committees s d) (dd : Bytes) (j : Party G) : w.Lists dd j ↔ s.Lists dd j := by
  obtain ⟨hw, hh⟩ := And.intro hR.world hR.hashes
  constructor
  · rintro ⟨p, hp, x, hx, e1, e2, e3⟩
    rw [← hw] at hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    exact ⟨p, hp, x', hx', by rw [hh x' hx']; exact e1, e2, e3⟩
  · rintro ⟨p, hp, x, hx, e1, e2, e3⟩
    exact ⟨p, hp, (x.1, x.2.1), by rw [← hw]; exact List.mem_map.2 ⟨x, hx, rfl⟩, by rw [← hh x hx]; exact e1, e2, e3⟩
theorem caps_tie {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) (h : Party G) (x : Public) : w.Caps k h x ↔ t.st.Caps k h x :=
  caps_iff k w t.st (lists_iff ht.committees) ht.caps.1 ht.caps.2.1 ht.caps.2.2 h x

theorem ledger_cons {P : Program G} {g : Tables} (w : World P g) (w' : World P g) (e : Logged G) (hl : w'.log = e :: w.log) :
    w'.ledger = Ledger.step g w.ledger e := by
  unfold World.ledger; rw [hl, List.reverse_cons, List.foldl_append]; rfl

theorem step_runs_mono {g : Tables} (L : Ledger G) (e : Logged G) : ∀ x ∈ L.runs, x ∈ (Ledger.step g L e).runs := by
  intro x hx
  have hs : ∀ (L' : Ledger G) h p j nm new, (L'.spend h p j nm new).runs = L'.runs := by
    intro L' h p j nm new; unfold Ledger.spend; split <;> rfl
  unfold Ledger.step
  cases e.call <;> simp only [] <;> (repeat' split) <;> simp_all [hs, Ledger.files, Ledger.drop]

theorem step_wrote {g : Tables} (L : Ledger G) (e : Logged G) (hd : L.disks e.host = e.disk) :
    (Ledger.step g L e).wrote = L.wrote := by
  have hf : (L.files e).wrote = L.wrote := by
    simp only [Ledger.files]
    funext h0 a
    by_cases e0 : h0 = e.host
    · subst e0; simp only [Function.update_self, hd]; simp
    · simp only [Function.update_of_ne e0]
  unfold Ledger.step
  repeat' (first | exact hf | split | simp only [Ledger.drop, Ledger.spend])

theorem tied_word {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} {h : Party G} {q q' : SignerQ B W}
    {p p' : Proc G} {x : Public} {z : Shown} {d' : Hosts G} (ht : Tied k N fin out last X pq n hist w t)
    (hh : ∀ z ∈ hist, z ∈ hist') (hq : w.proc h = some q) (hp : t.st.procs h = some p) (hf : q'.party.host.files = w.disk h)
    (hro : q'.party.committee = q.party.committee) (hready : ReadyTied X pq d' t.below p' q')
    (happ : ApprovedTied X hist' d' h p' q')
    (hoapp : ∀ h', h' ≠ h → ∀ q₁ p₁, w.proc h' = some q₁ → t.st.procs h' = some p₁ →
      ApprovedTied X hist t.held h' p₁ q₁ → ApprovedTied X hist' d' h' p₁ q₁)
    (hcalls : p'.calls = p.calls + 1) (hkg : q'.keyGens ≤ n + 1 ∧ q'.party.keyGens ≤ n + 1)
    (hpt : ProcTied pq k.K X (t.st.put h p') d' t.below h p' q')
    (hoth : ∀ h', h' ≠ h → ∀ q₁ p₁, w.proc h' = some q₁ → t.st.procs h' = some p₁ →
      ProcTied pq k.K X t.st t.held t.below h' p₁ q₁ → ProcTied pq k.K X (t.st.put h p') d' t.below h' p₁ q₁)
    (hd : d'.pk = t.held.pk ∧ d'.committees = t.held.committees ∧ d'.disk = t.held.disk ∧ d'.traces = t.held.traces)
    (hled : LedgerTied k X (t.st.put h p') d' t.state (w.take h x (.ok (z, q'))).2)
    (hgood : ∀ z ∈ hist', ¬ Bad X z) (hz : ∀ y v, z ≠ .started (some y) v)
    (htitles : ∀ g ∈ d'.grants, g.r.name ≠ [] → ∀ x ∈ t.st.committees, ∀ y ∈ t.st.committees, x.2.2 = g.r.committee →
      y.2.2 = g.new → titleOf x.2.1 = titleOf y.2.1)
    (hzr : ∀ rb, z ≠ .report rb)
    (hhost : (∀ e ∈ p'.runs, k.host e.2.party = h) ∧ ∀ b rd, p'.ready.lookup b = some rd → k.host rd.party = h)
    (htakes : q'.Takes X)
    (hgf : GrantFacts k t.st.committees d'.grants d'.disk := by exact ht.grantFacts)
    (hgb : ∀ g ∈ d'.grants, g.r.name ≠ [] → g ∈ t.held.grants ∨ GrantFrom X hist' t.st.committees g := by
      exact fun _ hg _ => Or.inl hg)
    (hab : q'.party.approvals = q.party.approvals ∨ ApprovalBytes X hist' q'.party.approvals := by exact Or.inl rfl)
    (hlinks : (∀ e ∈ p'.runs, e ∈ p.runs) ∧ ∀ b rd, p'.ready.lookup b = some rd → p.ready.lookup b = some rd := by
      exact ⟨fun _ h => h, fun _ _ h => h⟩)
    (hbd : (q'.party.started = q.party.started ∧ q'.party.waiting = q.party.waiting ∧ q'.party.phases = q.party.phases ∧
      q'.party.ready = q.party.ready) ∨ q'.party.Bounded := by exact Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (hsq : q.party.started ≤ q'.party.started := by exact le_rfl)
    (hpn : p'.number = p.number := by first | rfl | simp)
    (hcap : (∀ d, x ≠ .start d ∧ x ≠ .join d) ∨
      (t.st.keygen = ((w.take h x (.ok (z, q'))).2.log.filter fun e => decide e.Keygen).length ∧
        t.st.keysLed = ((w.take h x (.ok (z, q'))).2.log.filter fun e => decide ((w.take h x (.ok (z, q'))).2.LedRun k [1] e)).length ∧
        t.st.resharingsLed = ((w.take h x (.ok (z, q'))).2.log.filter fun e => decide ((w.take h x (.ok (z, q'))).2.LedRun k [3] e)).length) ∧
        ∀ d, x = .start d → ∃ p ∈ decodeParts d, w.Holds (p.getD 3 []) := by
      exact Or.inl fun d => ⟨nofun, nofun⟩)
    (hwait : ∀ c, (q'.party.waiting c).isSome → (q.party.waiting c).isSome := by exact fun _ h => h)
    (hjs : q'.party.approvals.new = q.party.approvals.new ∨ ∀ a e, q'.party.approvals.new a = some e →
      ∃ (rho : Shared.Gauss.Key) (T : Vec 6 Fq), e.1.key = List.ofFn rho ++ packT T ∧
        (Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn rho, packT T, X.imageOf rho T]))) : Point) ∈ hist' := by
      exact Or.inl rfl) :
    Tied k N fin out last X pq (n + 1) hist' (w.take h x (.ok (z, q'))).2 ((t.st.put h p', d', t.2.2) : Beside k N fin out last) := by
  rw [take_keep w h x z q' hf (ht.fit h)] at hled hcap ⊢
  refine { ht with
    pk := ⟨ht.pk.1, hd.1.trans ht.pk.2.1, ht.pk.2.2⟩
    committees := ?_
    procs := fun h' => ?_
    ready := fun h' q₁ p₁ h1 h2 => ?_
    disks := fun h' => (ht.disks h').congr rfl rfl rfl hd.2.2.1
    count := ⟨?_, ?_, by show t.state.attemptsSpent ≤ 32 * (n + 1); have := ht.count.2.2; omega⟩
    ledger := hled
    stored := ⟨fun e he => ht.stored.keys e he, fun e he e' he' => ht.stored.once e he e' he', fun e he => ht.stored.honest e he⟩
    below := ⟨ht.below.runs, ht.below.leads, ht.below.recs, ht.below.ring, ht.below.pk⟩
    wire := ht.wire.congr rfl rfl rfl hd.2.2.2
    started := fun h' q₁ h1 => ?_
    approvals := fun h' q₁ p₁ h1 h2 => ?_
    good := hgood
    titles := htitles
    grantFacts := hgf
    caps := hcap.elim (fun hnk => caps_cons w (t.st.put h p') _ hnk ht.caps _ rfl rfl) (·.1)
    reports := ht.reports.cons _ rfl (fun rb hb => hzr rb hb) hd.2.2.1
    numbered := by
      refine ⟨fun e he => ?_, fun h' hh' => ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact ht.numbered.2 h (by rw [hq]; exact Option.some_ne_none _)
        · exact ht.numbered.1 e he
      · by_cases e : h' = h
        · subst e; exact ht.numbered.2 h' (by rw [hq]; exact Option.some_ne_none _)
        · exact ht.numbered.2 h' (by simpa [update_of_ne e] using hh')
    hosted := fun h' p₁ hp₁ => by
      by_cases e : h' = h
      · subst e
        have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
        subst this; exact hhost
      · exact ht.hosted h' p₁ (by simpa [Beside.st, St.put, update_of_ne e] using hp₁)
    honestParties := fun h' p₁ hp₁ => by
      by_cases e : h' = h
      · subst e
        have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
        subst this
        obtain ⟨a, b⟩ := ht.honestParties h' p hp
        exact ⟨fun e' he => a e' (hlinks.1 e' he), fun b' rd hb => b b' rd (hlinks.2 b' rd hb)⟩
      · exact ht.honestParties h' p₁ (by simpa [Beside.st, St.put, update_of_ne e] using hp₁)
    wired := ht.wired
    linksOnce := by
      have hpp : ∀ h₁ p₁, (t.st.put h p').procs h₁ = some p₁ → ∃ p₀, t.st.procs h₁ = some p₀ ∧
          (∀ e ∈ p₁.runs, e ∈ p₀.runs) ∧ ∀ b rd, p₁.ready.lookup b = some rd → p₀.ready.lookup b = some rd := by
        intro h₁ p₁ hp₁
        by_cases e : h₁ = h
        · subst e
          have : p₁ = p' := by simpa [St.put] using hp₁.symm
          subst this; exact ⟨p, hp, hlinks⟩
        · exact ⟨p₁, by simpa [St.put, update_of_ne e] using hp₁, fun _ h => h, fun _ _ h => h⟩
      obtain ⟨hb, hd1, hd2⟩ := ht.linksOnce
      refine ⟨fun h₁ p₁ hp₁ => ?_, fun h₁ p₁ h₂ p₂ hp₁ hp₂ e he e' he' hc => ?_, fun h₁ p₁ h₂ p₂ hp₁ hp₂ e he b rd hrd => ?_⟩
      · obtain ⟨p₀, h0, hr, hy⟩ := hpp h₁ p₁ hp₁
        exact ⟨fun e he => (hb h₁ p₀ h0).1 e (hr e he), fun b rd hrd => (hb h₁ p₀ h0).2 b rd (hy b rd hrd)⟩
      · obtain ⟨p₀, h0, hr, -⟩ := hpp h₁ p₁ hp₁
        obtain ⟨p₀', h0', hr', -⟩ := hpp h₂ p₂ hp₂
        exact hd1 h₁ p₀ h₂ p₀' h0 h0' e (hr e he) e' (hr' e' he') hc
      · obtain ⟨p₀, h0, hr, -⟩ := hpp h₁ p₁ hp₁
        obtain ⟨p₀', h0', -, hy'⟩ := hpp h₂ p₂ hp₂
        exact hd2 h₁ p₀ h₂ p₀' h0 h0' e (hr e he) b rd (hy' b rd hrd)
    grantBytes := fun g hg hn => (hgb g hg hn).elim (fun u => (ht.grantBytes g u hn).mono hh) id
    approvalBytes := fun h' q₁ hq₁ => by
      by_cases e : h' = h
      · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        exact hab.elim (fun u => u ▸ (ht.approvalBytes h' q hq).mono hh) id
      · simp only [update_of_ne e] at hq₁; exact (ht.approvalBytes h' q₁ hq₁).mono hh
    startsHeld := fun e he d hc => by
      rcases List.mem_cons.1 he with rfl | he
      · exact hcap.elim (fun hnk => absurd hc (hnk d).1) (fun hc' => hc'.2 d hc)
      · exact ht.startsHeld e he d hc
    takes := fun h' q₁ hq₁ => by
      by_cases e : h' = h
      · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁; exact htakes
      · simp only [update_of_ne e] at hq₁; exact ht.takes h' q₁ hq₁
    bounded := fun h' q₁ hq₁ => by
      by_cases e : h' = h
      · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        exact hbd.elim (fun ⟨e1, e2, e3, e4⟩ => by
          have hb := ht.bounded h' q hq
          unfold PartyQ.Bounded PartyQ.InRange at hb ⊢; rw [e1, e2, e3, e4]; exact hb) id
      · simp only [update_of_ne e] at hq₁; exact ht.bounded h' q₁ hq₁
    wroteFresh := fun h' q₁ a P y hq₁ hwr hP => by
      rw [ledger_cons w _ _ rfl, step_wrote _ _ (by show w.ledger.disks h = w.disk h; rw [ht.ledger.disks])] at hwr
      by_cases e : h' = h
      · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        exact (ht.wroteFresh h' q a P y hq hwr hP).trans hsq
      · simp only [update_of_ne e] at hq₁; exact ht.wroteFresh h' q₁ a P y hq₁ hwr hP
    homes := fun h' p₁ hp₁ e he hk => by
      by_cases e' : h' = h
      · subst e'
        have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
        subst this; exact ht.homes h' p hp e (hlinks.1 e he) hk
      · exact ht.homes h' p₁ (by simpa [Beside.st, St.put, update_of_ne e'] using hp₁) e he hk
    keysSeen := fun e he => hh _ (ht.keysSeen e he)
    named := fun h₁ q₁ p₁ hq₁ hp₁ e he hwt => by
      by_cases e' : h₁ = h
      · subst e'; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
        subst this
        exact (ht.named h₁ q p hq hp e (hlinks.1 e he) (hwait _ hwt)).mono rfl (fun _ a => a) (fun _ a => a)
          (fun y hy => by show y ∈ d'.disk; rw [hd.2.2.1]; exact hy)
      · simp only [update_of_ne e'] at hq₁
        exact (ht.named h₁ q₁ p₁ hq₁ (by simpa [Beside.st, St.put, update_of_ne e'] using hp₁) e he hwt).mono rfl
          (fun _ a => a) (fun _ a => a) (fun y hy => by show y ∈ d'.disk; rw [hd.2.2.1]; exact hy)
    readyOnce := by
      have hpp : ∀ h₁ p₁, (t.st.put h p').procs h₁ = some p₁ → ∃ p₀, t.st.procs h₁ = some p₀ ∧
          ∀ b rd, p₁.ready.lookup b = some rd → p₀.ready.lookup b = some rd := by
        intro h₁ p₁ hp₁
        by_cases e : h₁ = h
        · subst e
          have : p₁ = p' := by simpa [St.put] using hp₁.symm
          subst this; exact ⟨p, hp, hlinks.2⟩
        · exact ⟨p₁, by simpa [St.put, update_of_ne e] using hp₁, fun _ _ h => h⟩
      intro h₁ p₁ h₂ p₂ b rd b' rd' hp₁ hp₂ hb hb' hc
      obtain ⟨p₀, h0, hy⟩ := hpp h₁ p₁ hp₁
      obtain ⟨p₀', h0', hy'⟩ := hpp h₂ p₂ hp₂
      exact ht.readyOnce h₁ p₀ h₂ p₀' b rd b' rd' h0 h0' (hy b rd hb) (hy' b' rd' hb') hc
    readyPhases := fun h₁ p₁ b rd hp₁ hb l e a pool hl he ha hk => by
      obtain ⟨p₀, h0, hy, hnum⟩ : ∃ p₀, t.st.procs h₁ = some p₀ ∧
          (∀ b rd, p₁.ready.lookup b = some rd → p₀.ready.lookup b = some rd) ∧ p₁.number = p₀.number := by
        by_cases e : h₁ = h
        · subst e
          have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
          subst this; exact ⟨p, hp, hlinks.2, hpn⟩
        · exact ⟨p₁, by simpa [Beside.st, St.put, update_of_ne e] using hp₁, fun _ _ h => h, rfl⟩
      obtain ⟨⟨d0, hr, hs, a', rec, hrec, e3, e5, z0, hz0, hk⟩, hn, hl⟩ :=
        ht.readyPhases h₁ p₀ b rd h0 (hy b rd hb) l e a pool hl he ha hk
      refine ⟨⟨d0, ?_, hs, a', rec, hrec, e3, e5, z0, hz0, hk⟩, hn, hl⟩
      rw [ledger_cons w _ _ rfl, hnum]; exact step_runs_mono _ _ _ hr
    joinSeen := fun h' q₁ hq₁ a e he => by
      by_cases e' : h' = h
      · subst e'; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        exact hjs.elim (fun hj => by
          rw [hj] at he; obtain ⟨rho, T, e1, e2⟩ := ht.joinSeen h' q hq a e he; exact ⟨rho, T, e1, hh _ e2⟩) (fun hj => hj a e he)
      · simp only [update_of_ne e'] at hq₁
        obtain ⟨rho, T, e1, e2⟩ := ht.joinSeen h' q₁ hq₁ a e he
        exact ⟨rho, T, e1, hh _ e2⟩ }
  · exact ht.committees.congr rfl hd.2.1 hh
  · by_cases e : h' = h
    · subst e
      refine ⟨by simp [Beside.st, St.put], fun q₁ p₁ h1 h2 => ?_⟩
      simp only [update_self] at h1
      simp only [Beside.st, St.put, update_self] at h2
      obtain rfl := Option.some_inj.mp h1
      obtain rfl := Option.some_inj.mp h2
      obtain ⟨-, hc, -, -, -⟩ := (ht.procs h').2 q p hq hp
      refine ⟨hpt, ?_, hkg.1, hkg.2, hf⟩
      simp only [update_self]; rw [hc, hcalls]
    · refine ⟨?_, fun q₁ p₁ h1 h2 => ?_⟩
      · simp only [update_of_ne e, Beside.st, St.put]; exact (ht.procs h').1
      · simp only [update_of_ne e] at h1
        have h2' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.put, update_of_ne e] using h2
        obtain ⟨a, b, c, d, f⟩ := (ht.procs h').2 q₁ p₁ h1 h2'
        exact ⟨hoth h' e q₁ p₁ h1 h2' a, by simp only [update_of_ne e]; exact b, by omega, by omega, f⟩
  · by_cases e : h' = h
    · subst e
      simp only [update_self] at h1
      have h2' : p₁ = p' := by simpa [Beside.st, St.put] using h2.symm
      obtain rfl := Option.some_inj.mp h1; subst h2'; exact hready
    · simp only [update_of_ne e] at h1
      have h2' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.put, update_of_ne e] using h2
      exact readyTied_traces (ht.ready h' q₁ p₁ h1 h2') hd.2.2.2
  · show d'.traces.length ≤ 2 * (n + 1); rw [hd.2.2.2]; have := ht.count.1; omega
  · show t.st.links ≤ 2 * (n + 1); have := ht.count.2; omega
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
      exact hoapp h' e q₁ p₁ h1 h2' (ht.approvals h' q₁ p₁ h1 h2')

theorem LedgerTied.congrV {P : Program G} {s s' : St G} {d d' : Hosts G} {st : State G} {w w' : World P X}
    (hL : LedgerTied k X s d st w) (hr : w'.committees = w.committees) (hk : w'.disk = w.disk)
    (hlo : w'.ledger.opened = w.ledger.opened) (hls : w'.ledger.spent = w.ledger.spent)
    (hvo : ∀ j rep, (j, rep) ∈ d'.vouched → (k.host j, rep) ∈ w'.ledger.vouched) (hlr : w'.ledger.runs = w.ledger.runs) (hlw : w'.ledger.sessions = w.ledger.sessions)
    (hlwr : w'.ledger.wrote = w.ledger.wrote) (hldk : w'.ledger.disks = w.ledger.disks)
    (hs : s'.stored = s.stored) (hdo : d'.opened = d.opened) (hds : d'.spent = d.spent)
    (hdd : d'.disk = d.disk) (hdr : d'.committees = d.committees)
    (hgr : ∀ h, w'.proc h ≠ none → (w'.ledger.grants.filter fun x => x.1 = h ∧ x.2.1 = (w'.started h).1).map (·.2.2) =
      (d'.grants.filter (·.host = h)).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant'))
    (hap : ∀ h p, s'.procs h = some p → ∀ nm m, (nm, m) ∈ p.approved → (h, (w'.started h).1, nm, m) ∈ w'.ledger.approved)
    (hrr : ReadyRuns s' w') :
    LedgerTied k X s' d' st w' := by
  have hrecs : ∀ h a r, w'.HoldsShare k h a r ↔ w.HoldsShare k h a r := by intro h a r; simp only [World.HoldsShare, hk]
  have hseats : ∀ dd j, w'.SignsIn dd j ↔ w.SignsIn dd j := by intro dd j; simp only [World.SignsIn, hr]
  have hplace : ∀ h a, s'.placeOf h a = s.placeOf h a := by intro h a; simp only [St.placeOf, hs]
  refine {
    opened := fun j m hm => ?_
    spent := fun j gr hg => hls ▸ hL.spent j gr (hds ▸ hg)
    vouched := hvo
    recs := ⟨hs ▸ hL.recs.1, fun i e he => hL.recs.2 i e (hs ▸ he)⟩
    shares := fun h a r hw => ?_
    phases := fun y hy => ?_
    committeesOnce := by rw [hr]; exact hL.committeesOnce
    filed := fun h a b e => ?_
    made := fun h a r hw ho x hx hxr => hL.made h a r ((hrecs h a r).1 hw) ho x (hr ▸ hx) hxr
    reshared := fun h a r p y dd hw ho hwr hrn => ?_
    keyGrants := fun j gr hg => hL.keyGrants j gr (hds ▸ hg)
    dutyRec := fun j rep hj => ?_
    storedRep := fun e he => by rw [hdd, hdr]; exact hL.storedRep e (hs ▸ he)
    diskNames := by rw [hdd]; exact hL.diskNames
    oneReport := fun h a r h' a' r' hw hw' => hL.oneReport h a r h' a' r' ((hrecs _ _ _).1 hw) ((hrecs _ _ _).1 hw')
    disks := by rw [hldk, hk]; exact hL.disks
    grants := hgr
    approved := hap
    readyRuns := hrr }
  · obtain ⟨y, hy, e1, e2⟩ := hL.opened j m (hdo ▸ hm); exact ⟨y, hr ▸ hy, e1, hlo ▸ e2⟩
  · obtain ⟨y, e1, e2⟩ := hL.shares h a r ((hrecs h a r).1 hw); exact ⟨y, by rw [hplace]; exact e1, e2⟩
  · obtain ⟨x, hx, dd, hdd', e1, e2, a', rec', hrec, e3, z, e4, e5⟩ := hL.phases y hy
    exact ⟨x, hlw ▸ hx, dd, hlr ▸ hdd', e1, fun j => (hseats dd j).trans (e2 j), a', rec', (hrecs _ _ _).2 hrec, e3, z,
      by rw [hplace]; exact e4, e5⟩
  · rw [hk] at e; rw [hlwr]; exact hL.filed h a b e
  · obtain ⟨e, he, S, key, ρ, e1, e2, e3, e4, ⟨x, hx, e5, e6⟩, ⟨x', hx', e7, e8⟩⟩ :=
      hL.reshared h a r p y dd ((hrecs h a r).1 hw) ho (hlwr ▸ hwr) (hlr ▸ hrn)
    exact ⟨e, he, S, key, ρ, e1, fun j => (e2 j).trans (hseats dd j).symm, e3, e4, ⟨x, hr ▸ hx, e5, e6⟩, ⟨x', hr ▸ hx', e7, e8⟩⟩
  · obtain ⟨a, r, hw, e⟩ := hL.dutyRec j rep (hdd ▸ hj); exact ⟨a, r, (hrecs _ _ _).2 hw, e⟩

theorem aprr_of {P : Program G} {s s' : St G} {d : Hosts G} {st : State G} {w w' : World P X}
    (hL : LedgerTied k X s d st w)
    (hsp : ∀ h p, s'.procs h = some p → ∃ p0, s.procs h = some p0 ∧ (∀ x ∈ p.approved, x ∈ p0.approved) ∧
      (∀ b rd, p.ready.lookup b = some rd → p0.ready.lookup b = some rd) ∧ p.number = p0.number)
    (hla : w'.ledger.approved = w.ledger.approved) (hlr : w'.ledger.runs = w.ledger.runs) (hst : w'.started = w.started)
    (hro : ∀ x ∈ s.committees, x ∈ s'.committees := by intro x hx; exact hx) :
    (∀ h p, s'.procs h = some p → ∀ nm m, (nm, m) ∈ p.approved → (h, (w'.started h).1, nm, m) ∈ w'.ledger.approved) ∧
    ReadyRuns s' w' := by
  refine ⟨fun h p hp nm m hm => ?_, fun h p hp b rd hb => ?_⟩
  · obtain ⟨p0, h0, e1, -, -⟩ := hsp h p hp
    rw [hla, hst]; exact hL.approved h p0 h0 nm m (e1 _ hm)
  · obtain ⟨p0, h0, -, e2, e3⟩ := hsp h p hp
    obtain ⟨d, h1, h2, h3, h4, x, hx, h5, h6⟩ := hL.readyRuns h p0 h0 b rd (e2 b rd hb)
    refine ⟨d, by rw [hlr, hst, e3]; exact h1, h2, fun d' hd' => h3 d' (by rw [hlr, hst, e3] at hd'; exact hd'), h4, x, hro x hx, h5, h6⟩

theorem good_keep {hist : List Point} (hg : ∀ z ∈ hist, ¬ Bad X z) (x : Move G) (u : Fin 3 → Sixty) (asked : List Point)
    (hst : ¬ Stop X x u hist asked) : ∀ z ∈ x.keep hist asked, ¬ Bad X z := by
  intro z hz hb
  unfold Move.keep at hz
  split_ifs at hz with ho
  · exact hg z hz hb
  · rcases List.mem_append.1 hz with hz | hz
    · exact hg z hz hb
    · exact hst ⟨by simpa using ho, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
theorem hsp_put {s : St G} {h : Party G} {p p1 : Proc G} (hp : s.procs h = some p) (e1 : ∀ x ∈ p1.approved, x ∈ p.approved)
    (e2 : ∀ b rd, p1.ready.lookup b = some rd → p.ready.lookup b = some rd) (e3 : p1.number = p.number) :
    ∀ h' p', (s.put h p1).procs h' = some p' → ∃ p0, s.procs h' = some p0 ∧ (∀ x ∈ p'.approved, x ∈ p0.approved) ∧
      (∀ b rd, p'.ready.lookup b = some rd → p0.ready.lookup b = some rd) ∧ p'.number = p0.number := by
  intro h' p' hp'
  by_cases e : h' = h
  · subst e; simp only [St.put, update_self, Option.some_inj] at hp'; subst hp'; exact ⟨p, hp, e1, e2, e3⟩
  · simp only [St.put, update_of_ne e] at hp'; exact ⟨p', hp', fun _ h => h, fun _ _ h => h, rfl⟩

theorem LedgerTied.congr {P : Program G} {s s' : St G} {d d' : Hosts G} {st : State G} {w w' : World P X}
    (hL : LedgerTied k X s d st w) (hr : w'.committees = w.committees) (hk : w'.disk = w.disk)
    (hlo : w'.ledger.opened = w.ledger.opened) (hls : w'.ledger.spent = w.ledger.spent)
    (hlv : w'.ledger.vouched = w.ledger.vouched) (hlr : w'.ledger.runs = w.ledger.runs) (hlw : w'.ledger.sessions = w.ledger.sessions)
    (hlwr : w'.ledger.wrote = w.ledger.wrote) (hldk : w'.ledger.disks = w.ledger.disks)
    (hs : s'.stored = s.stored) (hdo : d'.opened = d.opened) (hds : d'.spent = d.spent) (hdv : d'.vouched = d.vouched)
    (hdd : d'.disk = d.disk) (hdr : d'.committees = d.committees)
    (hgr : ∀ h, w'.proc h ≠ none → (w'.ledger.grants.filter fun x => x.1 = h ∧ x.2.1 = (w'.started h).1).map (·.2.2) =
      (d'.grants.filter (·.host = h)).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant'))
    (hap : ∀ h p, s'.procs h = some p → ∀ nm m, (nm, m) ∈ p.approved → (h, (w'.started h).1, nm, m) ∈ w'.ledger.approved)
    (hrr : ReadyRuns s' w') :
    LedgerTied k X s' d' st w' :=
  hL.congrV hr hk hlo hls (fun j rep hv => hlv ▸ hL.vouched j rep (hdv ▸ hv)) hlr hlw hlwr hldk hs hdo hds hdd hdr hgr hap hrr

theorem grants_congr {P : Program G} {s : St G} {d d' : Hosts G} {st : State G} {w w' : World P X}
    (hL : LedgerTied k X s d st w) (hg : w'.ledger.grants = w.ledger.grants) (hd : d'.grants = d.grants)
    (hst : w'.started = w.started) (hp : ∀ h, w'.proc h ≠ none → w.proc h ≠ none) :
    ∀ h, w'.proc h ≠ none → (w'.ledger.grants.filter fun x => x.1 = h ∧ x.2.1 = (w'.started h).1).map (·.2.2) =
      (d'.grants.filter (·.host = h)).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant') :=
  fun h hh => by rw [hg, hd, hst]; exact hL.grants h (hp h hh)
end Refine.MoulinMajorityFull
