import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartPremisesKey
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartPremisesRun
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartTie
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartTied
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem start_facts (hpq : pq.Sound) (hG : G.Ok) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y)
    (hw64 : System.Platform.numBits = 64) (hR : Reach k M) (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes)
    (f : Fault) (c : ℕ) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (u : Fin 3 → Sixty) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t)
    (hn : n < M) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hok : t.st.Passes k N h p (startCall new dd) ∧ (startCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, startCall new dd ≠ .start e ∧ startCall new dd ≠ .join e))
    (hdead : p.dead = false) (hpass : w.Passes k N h (startCall new dd)) {tk : Asked} {place : ℕ} {need : NeedQ}
    (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
      { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } dd tk new = some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (hjr : new = true → ∃ y ∈ t.wires.stored, y.2.1 = tk.keyShare.getD [] ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).1 = y.2.2.1.rho ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).2 = y.2.2.1.t)
    (hbelow : t.below.1.2.2.1.runs.length ≤ t.st.links ∧
      (∀ c, (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) ≤
        if c = 0 then t.st.keysLed else if c = 2 then t.st.resharingsLed else t.st.links) ∧
      (∀ y ∈ t.wires.stored, ∃ z ∈ t.state.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1) ∧
      (t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ k.m) ∧ t.below.2.1.pk = w.pk) :
    q.party.host.seed = t.2.2.2.2.1 (k.host j) ∧ q.party.host.hedge = p.hedge ∧
      (q.party.host.enter ⟨u, f, w.disk h, c⟩).calls + 5 < 2 ^ 64 ∧
      (∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
        (∀ i ∈ openTargets task j, (needDuty task tk j need).hostKey i = committeeKey t.wires i) ∧
        (∀ i ∈ task.partyList ++ task.receiverList, i ≠ j → j ∈ task.parties → i ∈ task.parties → (∀ ρ, task ≠ .keygen ρ) →
          t.below.2.1.pairs.getD (keys i) [] = (needDuty task tk j need).keys i ∧ keys i < t.below.2.1.pairs.length)) ∧
      (∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
        StartMeets pq (Tables.of k r d) (pq.run (Tables.of k r d) (dutyOf dd place need)) (needDuty task tk j need) task j parts) ∧
      k.host j = h ∧ q.party.started + 1 < 2 ^ 64 ∧
      (∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) → KeysReached k t.wires task j) ∧
      (∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
        RunFacts (Tables.of k r d) (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links) (needDuty task tk j need)
          task j parts) ∧
      q.party.phases (q.party.started + 1) = none ∧
      (∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
        t.below.1.2.2.2.share task j = some (startShare task (needDuty task tk j need))) ∧
      (∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
        (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links).ListedAll t.st.committees task ∧
        (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links).Writes t.st.committees (needDuty task tk j need) task) := by
  refine ⟨?seed, ?hedge, start_count hok.2.1 q.party.host u f (w.disk h), ?duty, ?piece, start_host hk.2.2.1 ht hok.1.1 hj,
    ?started, ?keys, ?runf, ?waves, ?share, ?listed⟩
  case seed =>
    rw [start_host hk.2.2.1 ht hok.1.1 hj]; exact ((ht.procs h).2 q p hq hp).1.seeded.1
  case hedge => exact ((ht.procs h).2 q p hq hp).1.seeded.2
  case duty =>
    intro parts task keys hT
    obtain ⟨hros, hnew⟩ := admit_committees k N fin out last pq r d n hist w t ht h p new dd hpass htk
    obtain ⟨x', j', g, rr, hx', hj', -, -, -, parts0, task0, keys0, hT0, hok0, -⟩ :=
      t1_admit k N fin out last pq r hpq hG hw64 hR d n hn hist w t ht h q p hq hp new dd ⟨u, f, w.disk h, c⟩ rfl hpass
        hk.2.2.1 htk hadm hbelow.1 hbelow.2.1 hbelow.2.2.1 hbelow.2.2.2.1 hbelow.2.2.2.2
    have ej : j' = j := by rw [hj] at hj'; exact (Option.some_inj.1 hj').symm
    subst ej
    have hokT : task.Ok := by rw [hT0] at hT; cases hT; exact hok0
    refine ⟨start_duty_keys ht hq hp rfl htk hadm hros hnew (wire_nums ht) parts task keys hT hokT, ?_⟩
    exact start_duty_pairs ht hq hp rfl htk hadm (start_host hk.2.2.1 ht hok.1.1 hj) ht.recPairs
      (fun parts task keys hT hnw => ((admit_side k N fin out last pq r hG d n hist w t ht h q p hq hp new dd _ rfl hpass
        hk.2.2.1 htk hadm hx hj parts task keys hT).2 hnw).2) parts task keys hT
  case piece =>
    exact start_facts_piece k N fin out last pq r M hpq hG hk hkt hw64 hR d h new dd f c n hist w t u ht hn q p hq hp
      hok.1.1 hpass htk hadm hx hj hbelow (start_join_key hk.2.2.1 ht hq hp htk hadm hx hjr)
  case started => exact start_started hR hn ht hq hp ((ht.procs h).2 q p hq hp).1.startedLe
  case keys =>
    exact admit_keys k N fin out last pq r hG d n hist w t ht h q p hq hp new dd ⟨u, f, w.disk h, c⟩ rfl hpass hk.2.2.1 htk hadm
      hx hj
  case runf =>
    exact start_runf k N fin out last pq r hG hk d h new dd f c n hist w t u ht q p hq hp hpass htk hadm hx hj
      (runf_join_key hk.2.2.1 ht htk hjr)
  case waves =>
    have := (ht.bounded h q hq).2.2.1 (q.party.started + 1)
    cases hw : q.party.phases (q.party.started + 1) <;> simp_all [PartyQ.InRange]
  case share =>
    refine start_share ht hq hp rfl htk hadm (start_host hk.2.2.1 ht hok.1.1 hj) hbelow.2.2.1 ht.recShare ?_
    intro parts task keys hT
    have hs := admit_side k N fin out last pq r hG d n hist w t ht h q p hq hp new dd _ rfl hpass hk.2.2.1 htk hadm hx hj
      parts task keys hT
    exact ⟨hs.1, fun hnw => (hs.2 hnw).2⟩
  case listed =>
    exact fun parts task keys hT => ⟨start_listedAll ht.wire.committees hx parts task keys hT,
      start_writes k N fin out last pq r hG hk d h new dd f c n hist w t u ht q p hq hp hpass htk hadm hx hj
        (runf_join_key hk.2.2.1 ht htk hjr) parts task keys hT⟩

theorem admit_gives_some (hpq : pq.Sound) (hG : G.Ok) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y)
    (hw64 : System.Platform.numBits = 64) (hR : Reach k M) (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes)
    (f : Fault) (c : ℕ) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (u : Fin 3 → Sixty) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t)
    (hn : n < M) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hok : t.st.Passes k N h p (startCall new dd) ∧ (startCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, startCall new dd ≠ .start e ∧ startCall new dd ≠ .join e))
    (hdead : p.dead = false) (hpass : w.Passes k N h (startCall new dd)) {tk : Asked} {place : ℕ} {need : NeedQ}
    (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
      { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } dd tk new = some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (hjr : new = true → ∃ y ∈ t.wires.stored, y.2.1 = tk.keyShare.getD [] ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).1 = y.2.2.1.rho ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).2 = y.2.2.1.t)
    (hbelow : t.below.1.2.2.1.runs.length ≤ t.st.links ∧
      (∀ c, (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) ≤
        if c = 0 then t.st.keysLed else if c = 2 then t.st.resharingsLed else t.st.links) ∧
      (∀ y ∈ t.wires.stored, ∃ z ∈ t.state.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1) ∧
      (t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ k.m) ∧ t.below.2.1.pk = w.pk)
    (hu : ∀ i, u i ≠ 0) {d' : Hosts G} {b' : Lower k last} {l' : List Point} {y : Option Bytes}
    (hs : GateRun k last (Tables.of k r d) (.inl (.inr (.start j dd)))
      (t.held, (feedBelow t u).hedged p.hedge (upTo (if x.kind = 2 ∨ x.kind = 4 then 2 else 0) c), []) y
      (d', b', l')) (hgood : ∀ z ∈ hist ++ l', ¬ Bad (Tables.of k r d) z) : ∃ m, y = some m := by
  obtain ⟨hseed, hhedge, hcc, hduty, hpiece, -, -, hkr, hrf, -, hshare, hlisted⟩ :=
    start_facts k N fin out last pq r M hpq hG hk hkt hw64 hR d h new dd f c n hist w t u ht hn q p hq hp hok hdead hpass htk hadm
      hx hj hjr hbelow
  obtain ⟨m, hm, -⟩ := admitted_step k N fin out last pq r M hpq hG hk hw64 hR d h new dd f c n hist w t u ht hn q p hq hp hok
    hdead hpass htk hadm hx hj hs hgood hseed hhedge hcc hduty hpiece hu hkr hrf hshare hlisted hbelow.1 hbelow.2.1 hbelow.2.2.1
    hbelow.2.2.2.1 hbelow.2.2.2.2
  exact ⟨m, hm⟩

theorem admitted_tie (hpq : pq.Sound) (hG : G.Ok) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64) (hR : Reach k M)
    (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes)
    (f : Fault) (c : ℕ) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (u : Fin 3 → Sixty) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t)
    (hn : n < M) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hok : t.st.Passes k N h p (startCall new dd) ∧ (startCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, startCall new dd ≠ .start e ∧ startCall new dd ≠ .join e))
    (hdead : p.dead = false) (hpass : w.Passes k N h (startCall new dd)) {tk : Asked} {place : ℕ} {need : NeedQ}
    (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
      { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } dd tk new = some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (hjr : new = true → ∃ y ∈ t.wires.stored, y.2.1 = tk.keyShare.getD [] ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).1 = y.2.2.1.rho ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).2 = y.2.2.1.t)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x)
    (hT1 : T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j)
    {d' : Hosts G} {b' : Lower k last} {l' : List Point} {m : Bytes}
    (hs : GateRun k last (Tables.of k r d) (.inl (.inr (.start j dd)))
      (t.held, (feedBelow t u).hedged p.hedge (upTo (if x.kind = 2 ∨ x.kind = 4 then 2 else 0) c), []) (some m)
      (d', b', l')) (hgood : ∀ z ∈ hist ++ l', ¬ Bad (Tables.of k r d) z)
    (hbelow : t.below.1.2.2.1.runs.length ≤ t.st.links ∧
      (∀ c, (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) ≤
        if c = 0 then t.st.keysLed else if c = 2 then t.st.resharingsLed else t.st.links) ∧
      (∀ y ∈ t.wires.stored, ∃ z ∈ t.state.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1) ∧
      (t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ k.m) ∧ t.below.2.1.pk = w.pk)
    (hu : ∀ i, u i ≠ 0) :
    ∃ q'' : SignerQ B W, SignerQ.call pq (Tables.of k r d) (startCall new dd) ⟨u, f, w.disk h, c⟩ q =
        .ok (.started (some (p.number, p.started + 1)) (leaving m), q'') ∧ q''.party.host.files = w.disk h ∧
      Tied k N fin out last (Tables.of k r d) pq (n + 1) (hist ++ l')
        (w.take h (startCall new dd) (.ok (.started (some (p.number, p.started + 1)) (leaving m), q''))).2
        ((St.count k h new dd (.started (some (p.number, p.started + 1)) (leaving m))
            { (t.st.put h { p with calls := p.calls + 1 }).put h
                (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links) with links := t.st.links + 1 },
          d', unfeed b') : Beside k N fin out last) := by
  obtain ⟨hpt, hcalls0, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  let box : Box := ⟨u, f, w.disk h, c⟩
  have hok0 : t.st.Passes k N h p (liveCall new dd) ∧ c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, liveCall new dd ≠ .start e ∧ liveCall new dd ≠ .join e) :=
    ⟨hok.1, lt_of_le_of_lt (Public.le_lastCount _ _) hok.2.1, hok.2.2⟩
  obtain ⟨hseed, hhedge, hcc, hduty, hpiece, hjh, hr, hkr, hrf, hwaves, hshare, hlisted⟩ :=
    start_facts k N fin out last pq r M hpq hG hk hkt hw64 hR d h new dd f c n hist w t u ht hn q p hq hp hok hdead hpass htk hadm
      hx hj hjr hbelow
  obtain ⟨x', j', g0, rr0, hx', hj', -, -, -, parts0, task0, keys0, hT0, hokT, hjin, -⟩ :=
    t1_admit k N fin out last pq r hpq hG hw64 hR d n hn hist w t ht h q p hq hp new dd box rfl hpass hk.2.2.1 htk hadm
      ht.below.runs ht.below.leads ht.below.recs ht.below.ring ht.below.pk
  rw [hx] at hx'
  cases hx'
  have ej : j' = j := Option.some.inj (hj'.symm.trans hj)
  have hT : testsOf (Tables.of k r d) t.wires j dd = some (parts0, task0, keys0) := ej ▸ hT0
  have hjC : j ∉ G.corrupt := (Finset.mem_sdiff.1 (ej ▸ hjin)).2
  have hnewj : new = true → j ∈ task0.receivers := fun hn1 =>
    ((admit_side k N fin out last pq r hG d n hist w t ht h q p hq hp new dd box rfl hpass hk.2.2.1 htk hadm hx hj
      parts0 task0 keys0 hT).2 hn1).1
  have hxk : x.kind ≠ 5 := by
    rcases readTask_kind hx with hk5 | hk5 | hk5 | hk5 <;> rw [hk5] <;> decide
  obtain ⟨m', hy, c', h', g, rr, hchain, hdu, hh', hfh, hek, hsd, hhg, hfit, hN, hd', hgrow, hct⟩ :=
    admitted_step k N fin out last pq r M hpq hG hk hw64 hR d h new dd f c n hist w t u ht hn q p hq hp hok hdead hpass htk
      hadm hx hj hs hgood hseed hhedge hcc hduty hpiece hu hkr hrf hshare hlisted hbelow.1 hbelow.2.1 hbelow.2.2.1 hbelow.2.2.2.1 hbelow.2.2.2.2
  cases hy
  have hsound : (q.party.host.enter box).sound = true := by
    have e := hpt.mem.dead
    rw [hdead] at e
    show q.party.host.sound = true
    cases hs0 : q.party.host.sound
    · rw [hs0] at e; exact absurd e (by decide)
    · rfl
  have hqc : q.calls < 2 ^ 39 := by rw [hpt.qcalls, ← hcalls0]; exact hpass.calls39
  have hcall := call_admitted pq (Tables.of k r d) q box new dd hsound hqc hr htk hadm hchain hh' hfit
  have en : q.number = p.number := hpt.number
  have es : q.party.started = p.started := hpt.started
  have ee : emptyNone m = leaving m := rfl
  rw [en, es, ee] at hcall
  refine ⟨admittedQ q box tk new c' h', hcall, ?_, ?_⟩
  · unfold admittedQ
    split <;> (show h'.files = w.disk h; rw [hfh]; rfl)
  · have htakes := takes_call _ q pq (startCall new dd) box (ht.takes h q hq) _ hcall
    have := tied_started k N fin out last pq r M hpq hG hk hR d h new dd f c n hist w t u ht hn q p hq hp hok hdead htk hadm
      hx hj happ hgood hchain hdu hh' hN hd' hgrow hct.1 hct.2.1 hct.2.2.1 hpass hjh hwaves hr hxk hjC hT hokT hnewj hct.2.2.2.2 hT1 hfh hek ⟨hsd, hhg⟩ htakes
    rw [en, es, ee] at this
    exact this

theorem start_live' (hpq : pq.Sound) (hG : G.Ok) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64) (hR : Reach k M) (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes)
    (f : Fault) (c : ℕ) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (u : Fin 3 → Sixty) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t)
    (hn : n < M) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hok : t.st.Passes k N h p (startCall new dd) ∧ (startCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, startCall new dd ≠ .start e ∧ startCall new dd ≠ .join e))
    (hdead : p.dead = false)
    (res) (hres : res ∈ ((fedQ k N fin out last).step (Tables.of k r d) (.ask h (startCall new dd) f c) u t).support)
    (hst : ¬ Stop (Tables.of k r d) (.ask h (startCall new dd) f c) u hist res.2.2) :
    StartGoal k N fin out last pq r d (.ask h (startCall new dd) f c) n hist w u res := by
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p hq hp
  let box : Box := ⟨u, f, w.disk h, c⟩
  let q1 : SignerQ B W := { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }
  let p1 : Proc G := { p with calls := p.calls + 1 }
  have hw : w.Passes k N h (startCall new dd) ∧ (startCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, startCall new dd ≠ .start e ∧ startCall new dd ≠ .join e) :=
    ⟨(passes_start k N fin out last pq r ht hq hp new dd).2 hok.1, hok.2⟩
  have hqc : q.calls < 2 ^ 39 := by rw [hpt.qcalls, ← hcalls]; exact hw.1.calls39
  have hsound : (q.party.host.enter box).sound = true := by
    have e := hpt.mem.dead
    rw [hdead] at e
    show q.party.host.sound = true
    cases hs : q.party.host.sound
    · rw [hs] at e; exact absurd e (by decide)
    · rfl
  have hkeep : (Move.ask h (startCall new dd) f c : Move G).keep hist res.2.2 = hist ++ res.2.2 := by
    simp [Move.keep, Move.isOra]
  have hgood : ∀ z ∈ hist ++ res.2.2, ¬ Bad (Tables.of k r d) z := by
    rw [← hkeep]; exact good_keep ht.good _ u _ hst
  have hmove : ∀ z q', SignerQ.call pq (Tables.of k r d) (startCall new dd) box q = .ok (z, q') →
      World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (startCall new dd) f c) w = w.take h (startCall new dd) (.ok (z, q')) := by
    intro z q' hc
    simp only [World.move, hq]; rw [if_pos hw]; exact congrArg _ hc
  obtain ⟨s0, d', b', hpath, he⟩ := live_path k N fin out last (Tables.of k r d) h new dd f c t u p hp hok res hres
  have hd1 : p1.dead = false := hdead
  have refuses : (¬ ∃ tk place need, taskIn dd = some tk ∧ PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
      { q.party with host := q.party.host.enter box } dd tk new = some (place, need, true)) →
      (World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (startCall new dd) f c) w).1 = .started none none ∧
      (World.move k N (partyQ pq) (Tables.of k r d) u (.ask h (startCall new dd) f c) w).2 =
        (w.take h (startCall new dd) (.ok (.started none none, q1))).2 := by
    intro hno
    have hc := code_refuses pq (Tables.of k r d) q box new dd hsound hqc hno
    rw [hmove _ _ hc]
    exact ⟨by rw [take_keep' pq w h _ _ q1 rfl (ht.fit h)], rfl⟩
  have hbelow : t.below.1.2.2.1.runs.length ≤ t.st.links ∧
      (∀ c, (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) ≤
        if c = 0 then t.st.keysLed else if c = 2 then t.st.resharingsLed else t.st.links) ∧
      (∀ y ∈ t.wires.stored, ∃ z ∈ t.state.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1) ∧
      (t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ k.m) ∧ t.below.2.1.pk = w.pk := by
    exact ⟨ht.below.runs, ht.below.leads, ht.below.recs, ht.below.ring, ht.below.pk⟩
  rcases start_cases k last (Tables.of k r d) (t.1.put h p1) h p1 hd1 c new dd hpath with
    ⟨ha, hs0, hz, hnof⟩ | ⟨x, j, hx, hj, ⟨happ, hfree⟩, hcar, z1, yh, y, hh1, hh2, hnone, hsome⟩
  ·
    have hno : ¬ ∃ tk place need, taskIn dd = some tk ∧ PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
        { q.party with host := q.party.host.enter box } dd tk new = some (place, need, true) := by
      rintro ⟨tk, place, need, htk, hadm⟩
      obtain ⟨x, j, g, rr, hx, hj, happ, hcar, -⟩ :=
        t1_admit k N fin out last pq r hpq hG hw64 hR d n hn hist w t ht h q p hq hp new dd box rfl hw.1 hk.2.2.1 htk hadm
          hbelow.1 hbelow.2.1 hbelow.2.2.1 hbelow.2.2.2.1 hbelow.2.2.2.2
      exact hnof ⟨x, j, hx, hj, ⟨happ, admit_free ht h q hq p1 box rfl htk hadm hx⟩, hcar⟩
    obtain ⟨e1, e2⟩ := refuses hno
    simp only [Prod.mk.injEq] at hz
    obtain ⟨ed, eb, el⟩ := hz
    unfold StartGoal
    refine ⟨by rw [e1, ha]; rfl, ?_⟩
    rw [e2, he, ha, hs0, ed, eb]
    have hpts : res.2.2 = [] := el
    rw [hkeep, hpts, List.append_nil]
    exact tied_noforward k N fin out last pq r d h new dd f c n hist hist w t u ht q p hq hp hw.1 (fun z hz => hz) ht.good
      (takes_call _ q pq (startCall new dd) box (ht.takes h q hq) _ (code_refuses pq (Tables.of k r d) q box new dd hsound hqc hno))
  · cases y with
    | none =>
      obtain ⟨ea, es0⟩ := hnone rfl
      obtain ⟨d1, b1, l1⟩ := z1
      obtain ⟨rfl, rfl, rfl⟩ := gateRun_hedged hh1
      have hhost : new = true → k.host j = h := by
        intro hnew; subst hnew
        exact newParty_host k N fin out last pq r hk.2.2.1 d n hist w t ht h hok.1.1 p dd hj
      obtain ⟨eb, ed, pts, epts⟩ := start_none_below' k N fin out last pq r hG d n hist w t ht h p new dd _ u
        (fun g rr parts task keys hN hT hokT hjin => forward_keys k N fin out last pq r hpq hG hw64 d n hist w t ht h q p hq hp
          new dd box rfl hw.1 hk.2.2.1 hx hj happ hfree hcar hhost hN hT hokT hjin)
        hw.1 hk.2.2.1 hbelow.2.2.2.1 hh2
      have hno : ¬ ∃ tk place need, taskIn dd = some tk ∧ PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
          { q.party with host := q.party.host.enter box } dd tk new = some (place, need, true) := by
        rintro ⟨tk, place, need, htk, hadm⟩
        obtain ⟨m, hm⟩ := admit_gives_some k N fin out last pq r M hpq hG hk hkt hw64 hR d h new dd f c n hist w t u ht hn q p hq
          hp hok hdead hw.1 htk hadm hx hj
          (start_hjr_path k N fin out last pq r M hpq hG hk hw64 hR d h new dd f c n hist w t u ht hn q p hq hp hw.1 hbelow htk hadm hx hj hh2
            (fun hc => hst ⟨rfl, Or.inr (Or.inr hc)⟩)
                      ht.keysSeen (ht.joinSeen h q hq))
          hbelow (fun i hi => hst ⟨rfl, Or.inl ⟨i, hi⟩⟩) hh2 hgood
        cases hm
      obtain ⟨e1, e2⟩ := refuses hno
      unfold StartGoal
      refine ⟨by rw [e1, ea]; rfl, ?_⟩
      rw [e2, he, ea, es0, eb, ed, hkeep]
      exact tied_refused_below k N fin out last pq r d h new dd f c n hist (hist ++ res.2.2) w t u ht q p hq hp hw.1
        (fun z hz => List.mem_append_left _ hz) hgood
        (takes_call _ q pq (startCall new dd) box (ht.takes h q hq) _ (code_refuses pq (Tables.of k r d) q box new dd hsound hqc hno))
        d'.seen
    | some m =>
      obtain ⟨ea, es0⟩ := hsome m rfl
      have hhost : new = true → k.host j = h := by
        intro hnew; subst hnew
        exact newParty_host k N fin out last pq r hk.2.2.1 d n hist w t ht h hok.1.1 p dd hj
      have hT1 := t1_accept k N fin out last pq r hpq hG hw64 (fun s y => safe_uniform k s y) d n hist w t ht h q p hq hp hdead
        new dd _ u hx hj happ hhost hcar hh1 hh2
      have hmt : PartyTie (Tables.of k r d) (t.st.put h p1) h p1 { q.party with host := q.party.host.enter box } :=
        partyTie_moved_t1 hpt.mem _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl hfiles.symm hpt.mem.keygens ⟨rfl, rfl, rfl⟩
      obtain ⟨tk, place, need, htk, hadm⟩ := forwards_admit (pq.rd (Tables.of k r d)) (Tables.of k r d) hmt dd new hx hj happ hT1
        (free_more hG ht h q p1 box rfl hx hj hfree)
      obtain ⟨d1, b1, l1⟩ := z1
      obtain ⟨rfl, rfl, rfl⟩ := gateRun_hedged hh1
      obtain ⟨q'', hcall, hfq, htie⟩ := admitted_tie k N fin out last pq r M hpq hG hk hkt hw64 hR d h new dd f c n hist w t u ht hn q p
        hq hp hok hdead hw.1 htk hadm hx hj
        (start_hjr_path k N fin out last pq r M hpq hG hk hw64 hR d h new dd f c n hist w t u ht hn q p hq hp hw.1 hbelow htk hadm hx hj hh2
          (fun hc => hst ⟨rfl, Or.inr (Or.inr hc)⟩)
                  ht.keysSeen (ht.joinSeen h q hq))
        happ hT1 hh2 hgood hbelow (fun i hi => hst ⟨rfl, Or.inl ⟨i, hi⟩⟩)
      unfold StartGoal
      refine ⟨by rw [hmove _ _ hcall, take_keep' pq w h _ _ q'' hfq (ht.fit h), ea], ?_⟩
      rw [hmove _ _ hcall, he, ea, es0, hkeep]
      exact htie
theorem keeps_start (hpq : pq.Sound) (hG : G.Ok) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64) (hR : Reach k M) (d : Drawn) (h : Party G) (t : Bytes) (new : Bool) (f : Fault) (c : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h (if new then .join t else .start t) f c) := by
  intro n w b hist u ht hn res hres hst
  show StartGoal k N fin out last pq r d (.ask h (startCall new t) f c) n hist w u res
  cases hwq : w.proc h with
  | none => exact start_none k N fin out last pq r d h new t f c n hist w b u ht hwq res hres
  | some q =>
    obtain ⟨p, hp⟩ : ∃ p, b.st.procs h = some p := by
      cases hsp : b.st.procs h with
      | none => exact absurd ((ht.procs h).1.2 hsp) (by simp [hwq])
      | some p => exact ⟨p, rfl⟩
    by_cases hok : b.st.Passes k N h p (startCall new t) ∧ (startCall new t).lastCount c < 2 ^ 64 ∧
        (f.fails = true → ∀ e, startCall new t ≠ .start e ∧ startCall new t ≠ .join e)
    · cases hdead : p.dead
      · exact start_live' k N fin out last pq r M hpq hG hk hkt hw64 hR d h new t f c n hist w b u ht (hn rfl) q p hwq hp hok hdead res hres hst
      · exact start_dead k N fin out last pq r d h new t f c n hist w b u ht q p hwq hp hok hdead res hres
    · exact start_refused k N fin out last pq r d h new t f c n hist w b u ht q p hwq hp hok res hres
end Refine.MoulinMajorityFull
