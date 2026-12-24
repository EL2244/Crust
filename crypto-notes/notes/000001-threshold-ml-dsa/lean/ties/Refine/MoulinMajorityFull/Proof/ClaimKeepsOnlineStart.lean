import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineChain
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStepCore
import Refine.MoulinMajorityFull.Proof.JoinOnlineWaits
import Refine.MoulinMajorityFull.Proof.JoinPlanStartPacked
import Refine.MoulinMajorityFull.Proof.PartyBoundsAll
import Refine.MoulinMajorityFull.Proof.PartySoundPhases
open Common Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

theorem EndedL.hedge {w : Wires G} {wh : GameState G} {sf : Safe G} {rg : KemState G} {c : ℕ} {H : Here G} {keep : OutputShares}
    {x : Option ReadyBatch} (he : EndedL (((w, ((), wh)), (sf, rg)) : OnState G) c H keep x) (hv : Bytes × ℕ) :
    EndedL (((w, ((), wh)), ({ sf with hedge := hv }, rg)) : OnState G) c H keep x := by
  obtain ⟨l, e, a, h1, h2, hs, h4⟩ := he
  exact ⟨l, e, a, h1, h2, ⟨hs.sent, hs.seeds, hs.seedsIn, hs.audited, hs.keys, hs.runs⟩, h4⟩

theorem length_le_of_rising {l : List ℕ} (hp : l.Pairwise (· < ·)) (hl : ∀ τ ∈ l, τ < 32) : l.length ≤ 32 := by
  have hn : l.Nodup := hp.imp (fun h => ne_of_lt h)
  have hs : l.toFinset ⊆ Finset.range 32 := fun τ hτ => Finset.mem_range.2 (hl τ (List.mem_toFinset.1 hτ))
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ (Finset.range 32).card := Finset.card_le_card hs
    _ = 32 := Finset.card_range 32

theorem onlineOk_of {s : OnState G} {H : Here G} {pool : ReadyBatch} {o rid ts m : Bytes} {tsL : List ℕ}
    (hT : AttemptsOk pool ts tsL) (hdec : decodeParts o = some [rid, ts, m]) (hrid : rid = H.l.sid)
    (him : ∀ τ, 32 ≤ τ → pool.image τ = none) (hmet : s.1.2.2.2.attemptsSpent + 32 ≤ G.maxAttempts) : OnlineOk s H pool o tsL m := by
  obtain ⟨hc, hts, hne, hpw, himg⟩ := hT
  have hlt : ∀ τ ∈ tsL, τ < 32 := fun τ hτ => by
    by_contra hge; exact himg τ hτ (him τ (Nat.le_of_not_lt hge))
  have hlen := length_le_of_rising hpw hlt
  refine ⟨rid, ts, hdec, hrid, hc, hts, hne, hpw, himg, ?_⟩
  split_ifs <;> omega

theorem openOnline_started (ops : ReadyOps B W) (run : RunQ (DutyQ B W) B) (q : SignerQ B W) (b : ℕ × ℕ) (o : Bytes)
    (rid tries msg : Bytes) (rb rb' : B) (wv : W) (hs : q.party.host.sound = true) (hown : q.own b = some b.2)
    (hdec : decodeParts o = some [rid, tries, msg]) (hr : q.party.ready b.2 = some rb) (hrid : ops.sid rb = rid)
    (hap : (q.messages (SignerQ.approval X (ops.keyShare rb) msg)).isSome = true)
    (htake : ops.take rb (q.party.messages (SignerQ.approval X (ops.keyShare rb) msg)) tries msg = some (.ok (wv, rb')))
    (hst : q.party.started + 1 < 2 ^ 64) (ms : Bytes) (c' : Chain (DutyQ B W)) (h' : Host)
    (hstep : Chain.step run { duty := .online rb' tries msg wv } q.party.host none = .ok (.waiting (some ms), c', h'))
    (hfits : ms.length ≤ Aeneas.Std.Usize.max ∧ ∀ w, c'.left = some (some w) → w.length ≤ Aeneas.Std.Usize.max)
    (hs' : h'.sound = true) :
    q.openOnline X ops run b o = .ok (.started (some (q.number, q.party.started + 1)) (msgOf ms),
      startedQ q b.2 rb' c' h' (SignerQ.approval X (ops.keyShare rb) msg)) := by
  unfold SignerQ.openOnline PartyQ.sound
  simp only [hs, if_true]
  have hf : (decodeParts o).filter (·.length = 3) = some [rid, tries, msg] := by rw [hdec]; rfl
  rw [hown, hf]
  simp only [hr, hrid, hap, and_self, if_true]
  unfold SignerQ.online
  simp only [hr, hrid, ne_eq, not_true_eq_false, if_false, htake]
  unfold PartyQ.begin
  rw [if_pos hst]
  unfold PartyQ.advance PartyQ.sound
  simp only [hs, if_true]
  rw [hstep]
  have hF : PartyQ.Fits (B := B) (Stood.waiting (some ms)) c' := ⟨fun m e => by cases e; exact hfits.1, hfits.2⟩
  simp [hF, hs', PartyQ.afterStep, PartyQ.settle, PartyQ.dropIfEnded, startedQ, msgOf]
  rfl

theorem online_agree {β : Type} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {c : ℕ} {o : Bytes}
    {b0 b3 : Lower k last} {l0 l3 : List Point} {y : ByteMove.Reply (G := G) (.sign c o)}
    (hla : LowerAct k last X (.sign c o) (b0, l0) y (b3, l3)) {H : Here G} {keep : OutputShares} {pool : ReadyBatch} {ts : List ℕ}
    {msg : Bytes} (hR : EndedL (onOf b0) c H keep (some pool)) (hW : OnlineOk (onOf b0) H pool o ts msg)
    (hbatch : ∃ S key K, H.l.task = .batch S key K) (hold : H.l.party ∈ H.l.task.parties) (d : Duty G) (h : Host) :
    ∃ (ch : Pick), WaitsAlike (fun s' p' => MirrorL k.K s' (onOf b0).1.1.links.length p' keep (serve d keep) onlineFin pure)
        (wireAt k X ch (.sign c o) (onOf b0).1.1 ((onOf b0).1.2.2, (onOf b0).2) ⟨b0.2.1.2, 0⟩)
        (next X (((onlineRun k.K d keep pool o).run H).run) ⟨[], some h, [], none, none, false⟩) ∧
      y = (wireAt k X ch (.sign c o) (onOf b0).1.1 ((onOf b0).1.2.2, (onOf b0).2) ⟨b0.2.1.2, 0⟩).1 ∧
      (let z := wireAt k X ch (.sign c o) (onOf b0).1.1 ((onOf b0).1.2.2, (onOf b0).2) ⟨b0.2.1.2, 0⟩;
        b3 = ((z.2.1.1, ((), z.2.1.2.1)), ((z.2.1.2.2.1, z.2.2.u), z.2.1.2.2.2))) ∧ ∃ pts, l3 = l0 ++ pts := by
  obtain ⟨ch, -, pts, hby, hl⟩ := lowerAct_by k last X (.sign c o) b0 l0 y b3 l3 hla
  have e := lowerBy_wireAt' k last X ch (.sign c o) b0 0
  simp only [hby] at e
  obtain ⟨e1, e2⟩ := e
  refine ⟨fun n _ p => ch n p, online_join k X (fun n _ p => ch n p) hR hW hbatch hold d h ⟨b0.2.1.2, 0⟩, e1, e2, pts, hl⟩

theorem chain_first_wait {D O E : Type} {β : Type} (run : D → Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result O E × Line))
    (kind : Aeneas.Std.core.result.Result O E → Halt → Prop) (P : Prg (β × Here G))
    (R : Aeneas.Std.core.result.Result O E → Line → β × Here G → Prop)
    (hrun : ∀ d h, Meets X id kind (run d (Line.start [] (some h))) P (Line.start [] (some h)) R)
    (d : D) (M : OnState G → Paused G β → Prop) (h : Host) (g : Option Bytes × (Wires G × GameState G × Safe G × KemState G) × Feed)
    (hA : WaitsAlike M g (next X P.run ⟨[], some h, [], none, none, false⟩))
    (hgood : ∀ z ∈ pointsAsked X P.run (Line.start [] (some h)), Risky z → ¬ Bad X z)
    (m' : Option Bytes) (k' : Got → Common.Prog Query Query.Ans (Except Halt (β × Here G))) (l' : Line)
    (hnx : next X P.run ⟨[], some h, [], none, none, false⟩ = .wait m' k' l') :
    ∃ c', ({ duty := d } : Chain D).step run h none = .ok (.waiting m', c', l'.host.getD h) ∧ c'.duty = d ∧ c'.left = none ∧ c'.tape = l'.made ∧
      g.1 = some (m'.getD []) ∧ ∃ p', k' = p'.prog ∧ ChainAt X P c' p' ∧ M (joined g.2.1) p' := by
  have hm := hrun d h
  unfold Meets at hm
  have hm := hm hgood
  rw [exec_upto] at hm
  have hn := begin_next X P.run h
  unfold begin at hn
  rw [show (Line.start [] (some h)) = (⟨[], some h, [], none, none, false⟩ : Line) from rfl] at hn hm
  rw [hnx] at hn hA
  have hw := hn
  rw [hn] at hm
  obtain ⟨t, L', hc', hL, _⟩ := hm (Option.some_ne_none _)
  simp only [id] at hL
  subst hL
  obtain ⟨hg, p', hk, hM⟩ := hA
  obtain ⟨new, hnew, hrep⟩ := upto_host_replay X P.run h [] none m' k' _ hw
  obtain ⟨l'', h1, -⟩ := hrep []
  have hmade : l'.made = new := by simpa using hnew
  refine ⟨⟨d, l'.made, none⟩, ?_, rfl, rfl, rfl, hg, p', hk, ⟨m', l'', ?_⟩, hM⟩
  · unfold Chain.step
    simp only [Option.map_none, Option.toList_none, List.append_nil]
    erw [hc']
    simp
    rfl
  rw [hmade, ← hk]
  exact h1

theorem call_started (pq : QParts B W) (q : SignerQ B W) (b : ℕ × ℕ) (o : Bytes) (bx : Box) (hcalls : q.calls < 2 ^ 39)
    (rid tries msg : Bytes) (rb rb' : B) (wv : W) (hs : q.party.host.sound = true) (hown : q.own b = some b.2)
    (hdec : decodeParts o = some [rid, tries, msg]) (hr : q.party.ready b.2 = some rb) (hrid : (pq.ops X).sid rb = rid)
    (hap : (q.messages (SignerQ.approval X ((pq.ops X).keyShare rb) msg)).isSome = true)
    (htake : (pq.ops X).take rb (q.party.messages (SignerQ.approval X ((pq.ops X).keyShare rb) msg)) tries msg = some (.ok (wv, rb')))
    (hst : q.party.started + 1 < 2 ^ 64) (ms : Bytes) (c' : Chain (DutyQ B W)) (h' : Host)
    (hstep : Chain.step (pq.run X) { duty := .online rb' tries msg wv } (q.party.host.enter bx) none = .ok (.waiting (some ms), c', h'))
    (hfits : ms.length ≤ Aeneas.Std.Usize.max ∧ ∀ w, c'.left = some (some w) → w.length ≤ Aeneas.Std.Usize.max)
    (hs' : h'.sound = true) :
    SignerQ.call pq X (.openSigning b o) bx q = .ok (.started (some (q.number, q.party.started + 1)) (msgOf ms),
      startedQ { q with party := { q.party with host := q.party.host.enter bx }, calls := q.calls + 1 } b.2 rb' c' h'
        (SignerQ.approval X ((pq.ops X).keyShare rb) msg)) := by
  unfold SignerQ.call
  rw [if_neg (not_not.2 hcalls)]
  exact openOnline_started (pq.ops X) (pq.run X) { q with party := { q.party with host := q.party.host.enter bx }, calls := q.calls + 1 }
    b o rid tries msg rb rb' wv hs hown hdec hr hrid hap htake hst ms c' h' hstep hfits hs'

theorem started_path {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hwq : w.proc h = some q) (hp : t.st.procs h = some p) (b : Handle) (o : Bytes) (c : ℕ) (u : Fin 3 → Sixty)
    {res1 : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {l' : List Point}
    (hpath : Approvals.Path (GateRun k last X) ((t.st.put h { p with calls := p.calls + 1 }).sign h { p with calls := p.calls + 1 } c b o)
      (t.held, feedBelow t u, []) (res1, s') (d', b', l'))
    (rd : ReadyOf G) (rid ts m : Bytes) (hl : p.ready.lookup b.2 = some rd) (hdead : p.dead = false) (hnum : b.1 = p.number)
    (h2 : decodeParts o = some [rid, ts, m]) (h3 : rd.sid = rid ∧ (rd.named, m) ∈ p.approved) (rb : B)
    (hrb : q.party.ready b.2 = some rb) :
    ∃ τ, t.held.traces[rd.c]? = some τ ∧ τ.live = true ∧ τ.joins = false ∧ τ.party = rd.party ∧ τ.r.name = rd.named ∧
      ∃ pts y b3, LowerAct k last X (.sign rd.c o) ((feedBelow t u).hedged p.hedge c, pts) y (b3, l') ∧
        d' = { t.held with opened := (τ.party, m) :: t.held.opened, traces := if Option.isSome y then t.held.traces ++ [τ] else t.held.traces } ∧
        b' = b3 ∧
        (res1, s') = onlineAfter (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } b rd ts m y := by
  obtain ⟨rd', hl', -, -, -, τ, hτ, hlive, hjoin, hseat, hname⟩ := (ht.ready h q p hwq hp).1 b.2 rb hrb
  rw [hl] at hl'; obtain rfl := Option.some_inj.mp hl'
  have hhost : k.host rd.party = h := (ht.hosted h p hp).2 b.2 rd hl
  have hneed : τ.live = true ∧ τ.joins = false ∧ (k.host τ.party, τ.r.name, m) ∈ t.held.approved := by
    refine ⟨hlive, hjoin, ?_⟩
    rw [hseat, hhost, hname]
    exact ((ht.approvals h q p hwq hp).duty rd.named m).1 h3.2
  have h1 : (if ({ p with calls := p.calls + 1 } : Proc G).dead ∨ b.1 ≠ ({ p with calls := p.calls + 1 } : Proc G).number then none
      else ({ p with calls := p.calls + 1 } : Proc G).ready.lookup b.2) = some rd := by
    rw [if_neg (by simp [hdead, hnum])]; exact hl
  obtain ⟨q0, y, b3, l3, hla, hz, hr⟩ := online_wp_open (X := X) (s := t.st.put h { p with calls := p.calls + 1 }) (c := c)
    t.held (feedBelow t u) [] rd rid ts m h1 h2 h3 τ hτ hneed _ _ hpath
  obtain ⟨e1, e2, e3⟩ : d' = _ ∧ b' = b3 ∧ l' = l3 := by simpa only [Prod.mk.injEq] using hz
  subst e3
  exact ⟨τ, hτ, hlive, hjoin, hseat, hname, [] ++ q0, y, b3, hla, e1, e2, hr⟩

theorem online_started' {M n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (hR : Reach k M) (hnM : n < M) (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hwq : w.proc h = some q) (hp : t.st.procs h = some p) (b : Handle) (o : Bytes) (f : Fault) (c : ℕ) (u : Fin 3 → Sixty)
    (hpass : t.st.Passes k N h p (.openSigning b o) ∧ c < 2 ^ 64)
    {res : Shown × Beside k N fin out last × List Point} {s' : St G} {d' : Hosts G} {b' : Lower k last}
    (hpath : Approvals.Path (GateRun k last X) ((t.st.put h { p with calls := p.calls + 1 }).sign h { p with calls := p.calls + 1 } c b o)
      (t.held, feedBelow t u, []) (res.1, s') (d', b', res.2.2))
    (hres2 : res.2.1 = (s', d', unfeed b')) (hst : ¬ Stop X (.ask h (.openSigning b o) f c) u hist res.2.2)
    (rd : ReadyOf G) (rid ts m : Bytes) (hl : p.ready.lookup b.2 = some rd) (hdead : p.dead = false) (hnum : b.1 = p.number)
    (h2 : decodeParts o = some [rid, ts, m]) (h3 : rd.sid = rid ∧ (rd.named, m) ∈ p.approved) (rb : B)
    (hrb : q.party.ready b.2 = some rb)
    (wv : W) (rb' : B) (htake : (pq.ops X).take rb true ts m = some (.ok (wv, rb')))
    (hG : G.Ok) (hK : X.K = k.K) (hle : p.started ≤ t.st.links) (hpq : pq.Sound) (hw64 : System.Platform.numBits = 64) :
    (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).1 = res.1 ∧
      Tied k N fin out last X pq (n + 1) (hist ++ res.2.2) (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).2
        res.2.1 := by
  obtain ⟨hpt, hcw, hkg0, hkg1, hfiles⟩ := (ht.procs h).2 q p hwq hp
  have hA := ht.approvals h q p hwq hp
  obtain ⟨rd', hl', hrid', hnamed, ⟨H, keep, pool, hE, hHseat, hHrid, hAs, hbatch, hpkey, hold, him, dL, hRI⟩, -⟩ :=
    (ht.ready h q p hwq hp).1 b.2 rb hrb
  have erd : rd' = rd := by rw [hl] at hl'; exact (Option.some_inj.mp hl').symm
  subst rd'
  obtain ⟨Inv, hI, hInv⟩ := hAs
  have hU : Aeneas.Std.Usize.max = 2 ^ 64 - 1 := by simp [Aeneas.Std.Usize.max, Aeneas.Std.Usize.numBits, hw64]
  have ho : o.length < 2 ^ 60 := hpass.1.2.1 o (by simp [Public.strings])
  have hm : m.length ≤ Aeneas.Std.Usize.max := by
    have := decodeParts_part_le h2 (x := m) (by simp); rw [hU]; omega
  have hts : ts.length ≤ Aeneas.Std.Usize.max := by
    have := decodeParts_part_le h2 (x := ts) (by simp); rw [hU]; omega
  obtain ⟨tsL, hT⟩ := ((hInv rb pool hI ts m hm hts).2.1).1 ⟨wv, rb', htake⟩
  obtain ⟨τ, hτ, hlive, hjoin, hτseat, hτname, pts, y, b3, hla, hd', hb', hres⟩ :=
    started_path ht hwq hp b o c u hpath rd rid ts m hl hdead hnum h2 h3 rb hrb
  have hhost : k.host rd.party = h := (ht.hosted h p hp).2 b.2 rd hl
  have hE' : EndedL (onOf ((feedBelow t u).hedged p.hedge c)) rd.c H keep (some pool) := EndedL.hedge hE (p.hedge, c)
  have hmet : (onOf ((feedBelow t u).hedged p.hedge c)).1.2.2.2.attemptsSpent + 32 ≤ G.maxAttempts := by
    have e1 : (onOf ((feedBelow t u).hedged p.hedge c)).1.2.2.2.attemptsSpent = t.state.attemptsSpent := rfl
    have e2 := ht.count.2.2
    have e3 := hR.2.2.1
    simp only [sent] at e3
    omega
  have hW : OnlineOk (onOf ((feedBelow t u).hedged p.hedge c)) H pool o tsL m :=
    onlineOk_of hT h2 (h3.1.symm.trans hHrid.symm) him hmet
  obtain ⟨ch, hag, hy, hb3, pts2, hl3⟩ := online_agree (k := k) hla hE' hW hbatch hold dL
    (q.party.host.enter ⟨u, f, w.disk h, c⟩)
  obtain ⟨mw, kk, hnx, hmw⟩ := online_waits k X ch hG hE' hW hbatch hold dL (q.party.host.enter ⟨u, f, w.disk h, c⟩)
    ⟨((feedBelow t u).hedged p.hedge c).2.1.2, 0⟩
  obtain ⟨R, hR', hRv, hmeetsX⟩ := hpq.phases G X rb H keep dL pool o ts m wv rb' hw64 hRI htake
    (by rw [h2, ← h3.1, ← hHrid]) hT.1
  have hmeets := hmeetsX
  rw [hK] at hmeets
  have hpts0 : ∀ L : Line, L.past = [] → ∀ z ∈ pointsAsked X ((onlineRun k.K dL keep pool o).run H).run L, Risky z → False :=
    fun L hL z hz hr => List.not_mem_nil (online_points_of X k.K dL keep pool H hW hold L hL [] z hz hr)
  obtain ⟨c', hstep, hcd, hcl, hct, hg1, p', hkp, hat, hM⟩ := chain_first_wait (X := X)
    (fun _ => pq.run X (.online rb' ts m wv)) endKindQ ((onlineRun k.K dL keep pool o).run H) R (fun _ h => hmeets [] h (shortPast_start (some h)))
    (DutyQ.online rb' ts m wv) _ (q.party.host.enter ⟨u, f, w.disk h, c⟩) _ hag
    (fun z hz hr => (hpts0 _ rfl z hz hr).elim) (some mw) kk _ hnx
  have hy' : y = some mw := hy.trans hg1
  subst hy'
  have hcalls39 : q.calls < 2 ^ 39 := by rw [hpt.qcalls]; exact hpass.1.2.2.2.2.1
  have hs : q.party.host.sound = true := by
    have e := hpt.mem.dead; rw [hdead] at e
    cases e' : q.party.host.sound
    · rw [e'] at e; cases e
    · rfl
  have hown : q.own b = some b.2 := by unfold SignerQ.own; rw [if_pos (hnum.trans hpt.number.symm)]
  have hrid : (pq.ops X).sid rb = rid := hrid'.symm.trans h3.1
  have hap : (q.messages (SignerQ.approval X ((pq.ops X).keyShare rb) m)).isSome = true := by
    have e := hA.pairs (rd.named, m) h3.2
    rw [hnamed] at e; exact e
  have htake' : (pq.ops X).take rb (q.party.messages (SignerQ.approval X ((pq.ops X).keyShare rb) m)) ts m = some (.ok (wv, rb')) := by
    rw [hA.party, hap]; exact htake
  have hstq : q.party.started + 1 < 2 ^ 64 := by
    have e1 := hpt.started
    have e2 := ht.count.2.1
    have e3 := hR.2.2.2
    simp only [sent] at e3
    omega
  have hfits : mw.length ≤ Aeneas.Std.Usize.max ∧ ∀ w, c'.left = some (some w) → w.length ≤ Aeneas.Std.Usize.max :=
    ⟨le_trans hmw (le_trans (by norm_num) Code.usize_big), fun w hw => by rw [hcl] at hw; cases hw⟩
  have hcall := call_started pq q b o ⟨u, f, w.disk h, c⟩ hcalls39 rid ts m rb rb' wv hs hown h2 hrb hrid hap htake' hstq mw c'
    (q.party.host.enter ⟨u, f, w.disk h, c⟩) hstep hfits hs
  rw [hcall]
  have hq'files : (startedQ { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 }
      b.2 rb' c' (q.party.host.enter ⟨u, f, w.disk h, c⟩) (SignerQ.approval X ((pq.ops X).keyShare rb) m)).party.host.files =
      w.disk h := rfl
  obtain ⟨e1, e2⟩ := Prod.mk.inj hres
  simp only [Option.isSome_some, if_true] at hd'
  refine ⟨?_, ?_⟩
  · refine (congrArg Prod.fst (take_keep w h (.openSigning b o) _ _ hq'files (ht.fit h))).trans ?_
    rw [e1]
    simp [onlineAfter, hpt.number, hpt.started, msgOf, leaving]
  · rw [hres2, e2, hd', hb']
    have hgood := good_keep ht.good (.ask h (.openSigning b o) f c) u res.2.2 hst
    have hk' : (Move.ask h (.openSigning b o) f c : Move G).keep hist res.2.2 = hist ++ res.2.2 := by simp [Move.keep, Move.isOra]
    rw [hk'] at hgood
    have hM' : MirrorL k.K (onOf b3) (onOf ((feedBelow t u).hedged p.hedge c)).1.1.links.length p' keep (serve dL keep) onlineFin pure := by
      rw [hb3]; exact hM
    have hat' : ChainAt X ((onlineRun X.K dL keep pool o).run H) c' p' := by rw [hK]; exact hat
    have hrisky : ∀ z ∈ pointsAsked X ((onlineRun X.K dL keep pool o).run H).run (Line.start c'.tape none), Risky z → ¬ Bad X z := by
      rw [hK, hct]; intro z hz hr; exact (hpts0 _ rfl z hz hr).elim
    have hlen : (onOf ((feedBelow t u).hedged p.hedge c)).1.1.links.length = t.st.links := ht.wire.links
    have hbt' := hbatch
    obtain ⟨S, key, Kn, hbt⟩ := hbt'
    have htOk : (Task.batch S key Kn : MoulinMajority.Task G).Ok := hbt ▸ EndedL.tOk hE
    have hKn : Kn = { attempts := Kn.attempts } := size_of_k0 htOk (by have := EndedL.k0 hE; rw [hbt] at this; exact this)
    rw [hKn] at hbt htOk
    have hj : rd.party ∈ S := by
      have := hold; rw [hbt] at this; rw [← hHseat]; simpa [Task.parties] using this
    obtain ⟨lq, eq, aq, hlq, haq_at, haq, hkq, hdtq, hnq⟩ := EndedL.parts hE
    have hRW := ht.readyPhases h p b.2 rd hp hl lq eq aq pool hlq haq_at haq hkq
    have hlow : 3 ≤ H.l.n := by have := hRW.2.1; omega
    have hbare : H.bare = false := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb0, -⟩ := hE; exact hb0
    have hplan : RoundPlan X onlineView dL H.l.task (relayOnlineRun t.st.links rd b ts m) p'.prog := by
      rw [hbt]
      exact online_roundPlan hG k.K dL keep pool o H htOk (relayOnlineRun t.st.links rd b ts m) hj rfl rfl hbt hHseat hbare hlow
        rid ts m h2 ⟨(hHrid.trans h3.1).symm, hT.1⟩ (by simp [relayOnlineRun])
        ⟨by rw [← hT.2.1]; exact hT.2.2.1, by rw [← hT.2.1]; exact hT.2.2.2.1.imp ne_of_lt⟩ (hkp ▸ hnx)
    have hlist : (relayOnlineRun t.st.links rd b ts m).ListedAll t.st.committees H.l.task := by
      have := hRW.2.2; rw [hdtq] at this
      exact this.congr rfl rfl rfl rfl (fun _ => Or.inr rfl)
    have hM2 : MirrorL k.K (onOf b3) (relayOnlineRun t.st.links rd b ts m).c p' keep (serve dL keep) onlineFin pure := by
      show MirrorL k.K (onOf b3) t.st.links p' keep (serve dL keep) onlineFin pure
      rw [← hlen]; exact hM'
    obtain ⟨l0, e0, a0, Kw, hl0, hat0, ha0, -, -, -, -, hw2⟩ :=
      online_state k X ch hE' hW hbatch hold (⟨((feedBelow t u).hedged p.hedge c).2.1.2, 0⟩ : Feed)
    have hAt : (relayOnlineRun t.st.links rd b ts m).At H.l.task p'.H := by
      obtain ⟨l1, -, -, hl1, hS1, -⟩ := hE'
      rw [hl0] at hl1; obtain rfl := Option.some_inj.mp hl1
      have hlink : (onOf b3).1.1.links[t.st.links]? =
          some (onlineOpen X l0 (onOf ((feedBelow t u).hedged p.hedge c)).1.2.2.2.runs.length tsL m) := by
        rw [hb3]
        have e2 := congrArg (fun z => z.1.1.links[t.st.links]?) hw2
        simp only [onOf, lowerOf] at e2 ⊢
        rw [e2, ← hlen]; simp [onOf]
      exact online_at hM2 hlink H.l.task _ (by simpa [onlineOpen, onlineLink] using hS1.t) (by simpa [onlineOpen, onlineLink, relayOnlineRun, hHseat] using hS1.party) rfl
    have hnewT : ReadyOne X pq { t.held with opened := (τ.party, m) :: t.held.opened, traces := t.held.traces ++ [τ] } (onOf b3)
        (relayOnlineProc { p with calls := p.calls + 1 } t.st.links rd b ts m) b.2 rb' := by
      obtain ⟨hRI', hrid2, hrec2⟩ := hpq.onlineKeeps G X rb H keep dL pool ts m wv rb' hRI htake
      have hris : risingIn ts = some tsL :=
        SoundReady.risingIn_of_attemptsOk hT (fun τ0 hs => by by_contra hc; rw [him τ0 (by omega)] at hs; cases hs)
      rw [hris] at hRI'
      have hInv' := (hInv rb pool hI ts m hm hts).2.2 wv rb' tsL htake hT
      have hEn := endedL_afterOnline (X := X) hE' hl0 hat0 ha0 tsL m Kw
        (onlineOpen X l0 (onOf ((feedBelow t u).hedged p.hedge c)).1.2.2.2.runs.length tsL m)
      have hτlt : rd.c < t.held.traces.length := by
        rcases Nat.lt_or_ge rd.c t.held.traces.length with hlt | hge
        · exact hlt
        · rw [List.getElem?_eq_none hge] at hτ; cases hτ
      refine ⟨rd, by simpa [relayOnlineProc] using hl, by rw [hrid2]; exact hrid', by rw [hrec2]; exact hnamed,
        ⟨H, keep, { pool with image := fun x => if x ∈ tsL then none else pool.image x }, ?_, hHseat, hHrid, ⟨Inv, hInv', hInv⟩,
          hbatch, hpkey, hold, fun τ0 h32 => by simp only; split_ifs; rfl; exact him τ0 h32, dL, by simpa using hRI'⟩,
        τ, by show (t.held.traces ++ [τ])[rd.c]? = some τ; rw [List.getElem?_append_left hτlt]; exact hτ,
        hlive, hjoin, hτseat, hτname⟩
      rw [hb3]; simp only [onOf, lowerOf] at hEn ⊢
      have e2 := hw2
      simp only [onOf] at e2
      rw [e2]; exact hEn
    have hctT : ChainTied pq k.K X t.st.committees (onOf b3) (relayOnlineRun t.st.links rd b ts m) c' :=
      chainTied_online hG k.K t.st.committees (onOf b3) _ rfl dL keep pool o H (EndedL.tOk hE) (attempts_short hT him h2) rb' ts m wv c' hcd
        R hR' hRv hmeets p' hat hM2
        (by rw [hct]; intro z hz hr; exact (hpts0 _ rfl z hz hr).elim) (RoundPlan.all (by rw [hbt]; rfl) hplan) hAt hlist (by rw [hct]; exact shortPast_start none)
        (fun hh => Linking.Helper.packed hh (by rw [hAt.1, hbt]; rfl))
    exact tied_after_started_pf hR hnM ht hwq hp b o f c u hpass rd rid ts m hl hdead hnum h2 h3 rb hrb wv rb' htake τ hτ hlive
      hjoin hτseat hτname H keep pool hE hHseat hHrid ⟨Inv, hI, hInv⟩ tsL hT him dL ch mw hmw hg1 b3 hb3
      (online_state k X ch hE' hW hbatch hold _) p' hM' c' hcd hcl hat' hrisky res.2.2 hgood
      (fun hcol => hst ⟨rfl, Or.inr (Or.inr hcol)⟩)
      hctT
      (by have e := ((ht.bounded h q hwq).2.2.2 b.2 (by rw [hrb]; rfl)).2; rw [hpt.started] at e; exact e)
      (bounded_call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q (ht.bounded h q hwq) _ hcall)
      (fun h2 p2 b2 rd2 hp2 hl2 hc => ht.readyOnce h p h2 p2 b.2 rd b2 rd2 hp hp2 hl hl2 hc)
      hnewT
      (by obtain ⟨l, e, a, hlk, hat, ha, hk, hdt, -⟩ := EndedL.parts hE
          have := (ht.readyPhases h p b.2 rd hp hl l e a pool hlk hat ha hk).1
          rw [hdt] at this; exact this)

end Refine.MoulinMajorityFull
