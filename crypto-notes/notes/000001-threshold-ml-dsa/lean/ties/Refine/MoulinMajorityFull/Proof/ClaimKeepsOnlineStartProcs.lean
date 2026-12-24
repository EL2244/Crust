import Refine.MoulinMajorityFull.Proof.ClaimKeepsDrop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartHedge
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup}

theorem getD_prefix_w {α : Type} {l l' : List α} (hp : l <+: l') {i : ℕ} (hi : i < l.length) (d : α) :
    l'.getD i d = l.getD i d := by
  obtain ⟨t, rfl⟩ := hp
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem secrets_framed {s s' : Safe G} {l : Link G} {H : Here G} (h : Secrets s l H) (hk : s.kems <+: s'.kems)
    (hp : s.pairs <+: s'.pairs) (hn : s.names <+: s'.names)
    (hr : 1 ≤ l.n → ∀ j ∈ l.task.partners l.party, l.runs j < s.names.length) : Secrets s' l H := by
  refine ⟨fun j => ?_, ?_, fun c hc => ?_, h.audited, fun j hj hne hn1 => ?_, fun h1 j hj => ?_⟩
  · obtain ⟨e1, e2⟩ := h.sent j
    refine ⟨e1, ?_⟩
    rcases e2 with e2 | e2
    · left
      by_cases hi : (l.sent j).2 < s.kems.length
      · rw [getD_prefix_w hk hi]; exact e2
      · exfalso
        rw [List.getD_eq_default _ _ (by omega)] at e2
        have := congrArg List.length e2
        simp at this
    · exact Or.inr e2
  · rw [← h.seeds]
    refine List.map_congr_left fun c hc => getD_prefix_w hn (h.seedsIn c hc) _
  · exact lt_of_lt_of_le (h.seedsIn c hc) (hn.length_le)
  · obtain ⟨e1, e2⟩ := h.keys j hj hne hn1
    exact ⟨by rw [getD_prefix_w hp e2]; exact e1, lt_of_lt_of_le e2 hp.length_le⟩
  · rw [getD_prefix_w hn (hr h1 j hj)]; exact h.runs h1 j hj

section
variable {o : Option ℕ} {os os' : OnState G} (hF : Framed o os os') (hN : NamesIn os)
include hF hN

theorem mirrorE_framed {K : Kem} {c : ℕ} (hc : o ≠ some c) {β : Type} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (h : MirrorE K os c p rest) : MirrorE K os' c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  obtain ⟨hl', he, -⟩ := hF.links c l hc h1
  refine ⟨l, e, a, kf, lock, hl', h2, secrets_framed h3 hF.kems hF.pairs hF.names (hN c l h1), h4,
    (by rw [he e h4]; exact h5), h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, fun hn j hj => ?_⟩
  have e18 := h18 hn j hj
  by_cases hi : (l.sent j).2 < os.2.1.kems.length
  · rw [getD_prefix_w hF.kems hi]; exact e18
  · exfalso
    rw [List.getD_eq_default _ _ (by omega)] at e18
    have := congrArg List.length e18
    simp at this

theorem mirrorEH_framed {K : Kem} {c : ℕ} (hc : o ≠ some c) {β : Type} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (h : MirrorEH K os c p rest) : MirrorEH K os' c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  obtain ⟨hl', he, -⟩ := hF.links c l hc h1
  refine ⟨l, e, a, kf, lock, hl', h2, secrets_framed h3 hF.kems hF.pairs hF.names (hN c l h1), h4,
    (by rw [he e h4]; exact h5), h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, fun hn j hj => ?_⟩
  have e18 := h18 hn j hj
  by_cases hi : (l.sent j).2 < os.2.1.kems.length
  · rw [getD_prefix_w hF.kems hi]; exact e18
  · exfalso
    rw [List.getD_eq_default _ _ (by omega)] at e18
    have := congrArg List.length e18
    simp at this

theorem mirrorL_framed {K : Kem} {c : ℕ} (hc : o ≠ some c) {β γ : Type} {p : Paused G β} {keep : OutputShares}
    {serve : (x : Ask) → Run G x.Ans} {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β}
    (h : MirrorL K os c p keep serve fin rest) : MirrorL K os' c p keep serve fin rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, hr⟩ := h
  obtain ⟨hl', -, he⟩ := hF.links c l hc h1
  exact ⟨l, e, a, kf, lock, hl', h2, secrets_framed h3 hF.kems hF.pairs hF.names (hN c l h1), h4,
    (by rw [he e h4]; exact h5), hr⟩
end

theorem share_recs {z z' : State G} (hr : z'.stored = z.stored) (t : MoulinMajority.Task G) (j : Party G) : z'.share t j = z.share t j := by
  cases t <;> simp only [State.share, hr]

section
variable {o : Option ℕ} {os os' : OnState G} (hF : Framed o os os') (hN : NamesIn os) (hrecs : os'.1.2.2.2.stored = os.1.2.2.2.stored)
include hF hN hrecs

theorem joined_framed {K : Kem} {β : Type} {view : β → Ending} {d : Duty G} {c : ℕ} (hc : o ≠ some c) {p : Paused G β}
    (h : Joined K view d os c p) : Joined K view d os' c p :=
  Joined.frame h (fun rest m => mirrorE_framed hF hN hc m) (fun _ _ _ _ _ m => mirrorL_framed hF hN hc m)
    (fun v e => by rw [share_recs hrecs]; exact e)

theorem joinedAny_framed {K : Kem} {β : Type} {view : β → Ending} {d : Duty G} {c : ℕ} (hc : o ≠ some c) {p : Paused G β}
    (h : JoinedAny K view d os c p) : JoinedAny K view d os' c p := by
  rcases h with ⟨hh, hj⟩ | ⟨hh, rest, hm, hr⟩
  · exact .inl ⟨hh, joined_framed hF hN hrecs hc hj⟩
  · exact .inr ⟨hh, rest, mirrorEH_framed hF hN hc hm, hr⟩

variable {B W : Type}
theorem chainTied_framed {pq : QParts B W} {K : Kem} {X : Tables} {rs : List (ℕ × Bytes × Bytes)} {r : RunOf G}
    {ch : Chain (DutyQ B W)} (hc : o ≠ some r.c) (h : ChainTied pq K X rs os r ch) : ChainTied pq K X rs os' r ch := by
  obtain ⟨γ, P, p, R, view, d, t, hR, hm, hat, hj, hh, hr, hns, hsw, hfp, hAt, hst, hl, hsp⟩ := h
  exact ⟨γ, P, p, R, view, d, t, hR, hm, hat, joinedAny_framed hF hN hrecs hc hj, hh, hr, hns, hsw, hfp, hAt, hst, hl, hsp⟩

theorem runsTied_framed {pq : QParts B W} {K : Kem} {X : Tables} {rs : List (ℕ × Bytes × Bytes)} {p : Proc G}
    {q : PartyQ (DutyQ B W) B ApprovalsQ} (hc : ∀ e ∈ p.runs, o ≠ some e.2.c) (h : RunsTied pq K X rs os p q) :
    RunsTied pq K X rs os' p q :=
  fun c0 o0 f ch hw => let ⟨r, hr, e1, e2, e3, e4⟩ := h c0 o0 f ch hw
    ⟨r, hr, e1, e2, e3, chainTied_framed hF hN hrecs (hc r hr) e4⟩

theorem procTied_framed {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d : Hosts G} {h : Party G}
    {p : Proc G} {q : SignerQ B W} (hp : ProcTied pq K X s d os h p q) (hc : ∀ e ∈ p.runs, o ≠ some e.2.c)
    (hlt : ∀ e ∈ p.runs, e.2.c < os.1.1.links.length) : ProcTied pq K X s d os' h p q := by
  refine { hp with
    runs := runsTied_framed hF hN hrecs hc hp.runs
    closed := fun e he hw => ⟨fun l hl => ?_, (hp.closed e he hw).2⟩
    seeded := ?_ }
  · have hl0 : os.1.1.links[e.2.c]? = some (os.1.1.links[e.2.c]'(hlt e he)) := List.getElem?_eq_getElem _
    obtain ⟨hl1, -⟩ := hF.links e.2.c _ (hc e he) hl0
    rw [hl1] at hl; obtain rfl := Option.some_inj.mp hl
    exact (hp.closed e he hw).1 _ hl0
  · rw [hF.seeds]; exact hp.seeded
end

section
variable {B W : Type}
theorem procTied_signed {pq : QParts B W} {K : Kem} {X : Tables} {s s' : St G} {d d' : Hosts G}
    {os : OnState G} {h : Party G} {p pS : Proc G} {q q'' : SignerQ B W} (hpt : ProcTied pq K X s d os h p q)
    (rN : RunOf G) (c' : Chain (DutyQ B W)) (ob : ℕ)
    (hruns : pS.runs = (p.started + 1, rN) :: p.runs) (hstarted : pS.started = p.started + 1) (hnum : pS.number = p.number)
    (hcalls : pS.calls = p.calls + 1) (hrNo : rN.owner = ob) (hrNf : rN.round = 1) (hrNc : rN.c = d.traces.length) (hrNk : rN.kind = 5)
    (hqw : q''.party.waiting = Function.update q.party.waiting (q.party.started + 1) (some (ob, 1, c')))
    (hqs : q''.party.started = q.party.started + 1) (hqn : q''.number = q.number) (hqc : q''.calls = q.calls + 1)
    (hqr : ∀ x, x ≠ ob → q''.party.ready x = q.party.ready x) (hqob : (q.party.ready ob).isSome)
    (hqsound : q''.party.host.sound = true) (hrs : s'.committees = s.committees)
    (hct : ChainTied pq K X s'.committees os rN c')
    (hob : ob ≤ p.started) (hc : ∀ e ∈ p.runs, e.2.c < d.traces.length)
    (τ : Trace G) (htr : d'.traces = d.traces ++ [τ]) (hτ : TraceOf τ rN)
    (hmem : PartyTie X s' h pS q''.party) (hgr : ∃ n ≤ pS.calls, GrantsAre X h d'.grants n q''.party.approvals)
    (hkeyed : (d'.grants.filter fun g => g.host = h ∧ g.r.name = []).length = pS.keygens ∧
      ∀ g ∈ d'.grants, g.host = h → g.r.name = [] → g.joins = true ∧ g.new = hashOf X pS.committee ∧ g.apart ∧
        g.r = ⟨[], [], 0, 0, []⟩)
    (hseeded : q''.party.host.seed = os.2.2.1 h ∧ q''.party.host.hedge = pS.hedge)
    (hpj : pS.joining = p.joining) (hdg : d'.grants = d.grants) (hsl : s.links + 1 ≤ s'.links) :
    ProcTied pq K X s' d' os h pS q'' := by
  have hsta := hpt.started
  have hfr := hpt.fresh
  have hown := hpt.owners
  have hnew : ∀ e ∈ p.runs, e.1 ≠ q.party.started + 1 := fun e he => by have := hfr e he; omega
  refine ⟨hmem, hgr, ?_, by rw [hqn, hnum]; exact hpt.number, by rw [hqs, hstarted, hsta], ?_, ?_, ?_, ?_,
    by rw [hqc, hcalls, hpt.qcalls], ?_, hkeyed, hseeded, ?_, ?_, ?_, ?_⟩
  ·
    intro c0 o f ch hw
    rw [hqw] at hw
    by_cases e : c0 = q.party.started + 1
    · subst e; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl, rfl⟩ := hw
      exact ⟨(p.started + 1, rN), by rw [hruns]; exact List.mem_cons_self, by rw [hsta], hrNo,
        by simp [RunOf.wire, hrNk, hrNf], hct⟩
    · rw [Function.update_of_ne e] at hw
      obtain ⟨r0, hr0, e1, e2, e3, e4⟩ := hpt.runs c0 o f ch hw
      exact ⟨r0, by rw [hruns]; exact List.mem_cons_of_mem _ hr0, e1, e2, e3, by rw [hrs]; exact e4⟩
  ·
    intro e he hw
    rw [hruns] at he
    rcases List.mem_cons.1 he with rfl | he
    · rw [hqw] at hw; simp only [hsta, Function.update_self] at hw; cases hw
    · rw [hqw, Function.update_of_ne (hnew e he)] at hw
      obtain ⟨c1, c2, c3⟩ := hpt.closed e he hw
      have hob : e.2.owner ≠ ob := fun eo => by rw [eo] at c3; rw [c3] at hqob; cases hqob
      refine ⟨c1, fun c0 o f ch hw' => ?_, by rw [hqr _ hob]; exact c3⟩
      rw [hqw] at hw'
      by_cases e2 : c0 = q.party.started + 1
      · subst e2; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hw'
        obtain ⟨rfl, -, -⟩ := hw'
        have := hown e he; rw [hsta]; exact ⟨by omega, fun h' => hob h'.symm⟩
      · rw [Function.update_of_ne e2] at hw'; exact c2 c0 o f ch hw'
  ·
    intro hs; rw [hqsound] at hs; cases hs
  ·
    rw [hruns, List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by obtain ⟨e, he, he1⟩ := List.mem_map.1 hm; have := hfr e he; simp at he1; omega, hpt.nodup⟩
  ·
    intro e he; rw [hruns] at he; rw [hstarted]
    rcases List.mem_cons.1 he with rfl | he
    · exact le_rfl
    · have := hfr e he; omega
  ·
    intro e he hw
    rw [hruns] at he
    rcases List.mem_cons.1 he with rfl | he
    · refine ⟨τ, ?_, hτ⟩
      rw [htr, hrNc]; simp
    · rw [hqw, Function.update_of_ne (hnew e he)] at hw
      obtain ⟨τ0, hτ0, h0⟩ := hpt.traced e he hw
      refine ⟨τ0, ?_, h0⟩
      rw [htr, List.getElem?_append_left (hc e he)]; exact hτ0
  ·
    have := hpt.startedLe; rw [hstarted]; omega
  ·
    intro e he; rw [hruns] at he; rw [hstarted]
    rcases List.mem_cons.1 he with rfl | he
    · rw [hrNo]; omega
    · have := hown e he; omega
  ·
    intro e he; rw [hruns] at he; rw [hcalls]
    rcases List.mem_cons.1 he with rfl | he
    · rw [hrNf]; omega
    · have := hpt.rounds e he; omega
  ·
    intro nm y e hn he g hg; rw [hpj] at he; rw [hdg] at hg; exact hpt.joinRep nm y e hn he g hg
end

section
variable {B W : Type}
theorem procTied_heldApp {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d d' : Hosts G} {os : OnState G}
    {h : Party G} {p : Proc G} {q : SignerQ B W} (hpt : ProcTied pq K X s d os h p q) (hg : d'.grants = d.grants)
    (tr : List (Trace G)) (htr : d'.traces = d.traces ++ tr) (hc : ∀ e ∈ p.runs, e.2.c < d.traces.length) :
    ProcTied pq K X s d' os h p q := by
  refine { hpt with
    grants := by rw [hg]; exact hpt.grants
    keyed := by rw [hg]; exact hpt.keyed
    joinRep := by rw [hg]; exact hpt.joinRep
    traced := fun e he hw => ?_ }
  obtain ⟨τ0, hτ0, h0⟩ := hpt.traced e he hw
  refine ⟨τ0, ?_, h0⟩
  rw [htr, List.getElem?_append_left (hc e he)]; exact hτ0
end

section
variable {α β B W : Type} {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

theorem procs_after_online {n : ℕ} {hist : List Point} {w w' : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q qS : SignerQ B W} {p pN : Proc G}
    (hwq : w.proc h = some q) (hp : t.st.procs h = some p) (rN : RunOf G) (c' : Chain (DutyQ B W)) (ob cb : ℕ)
    (sN : St G) (dN : Hosts G) (os' : OnState G) (y0 : Bytes) (n0 : ℕ) (τ : Trace G)
    (hwp : ∀ h2, w'.proc h2 = Function.update w.proc h (some qS) h2)
    (hwc : ∀ h2, w'.calls h2 = Function.update w.calls h (w.calls h + 1) h2) (hwd : w'.disk = w.disk)
    (hsN : ∀ h2, sN.procs h2 = Function.update t.st.procs h (some pN) h2)
    (hsNs : sN.committees = t.st.committees ∧ sN.stored = t.st.stored ∧ sN.pk = t.st.pk)
    (hpN : pN.runs = (p.started + 1, rN) :: p.runs ∧ pN.started = p.started + 1 ∧ pN.number = p.number ∧
      pN.calls = p.calls + 1 ∧ pN.committee = p.committee ∧ pN.dead = p.dead ∧ pN.keygens = p.keygens ∧ pN.resharing = p.resharing ∧
      pN.joining = p.joining ∧ pN.hedge = p.hedge)
    (hrN : rN.owner = ob ∧ rN.round = 1 ∧ rN.c = t.held.traces.length ∧ rN.kind = 5)
    (hqS : qS.party.waiting = Function.update q.party.waiting (q.party.started + 1) (some (ob, 1, c')) ∧
      qS.party.started = q.party.started + 1 ∧ qS.number = q.number ∧ qS.calls = q.calls + 1 ∧
      ∀ x, x ≠ ob → qS.party.ready x = q.party.ready x)
    (hqS2 : qS.party.committee = q.party.committee ∧ qS.party.host.sound = q.party.host.sound ∧
      qS.party.host.seed = q.party.host.seed ∧ qS.party.host.hedge = q.party.host.hedge ∧
      qS.party.host.files = w.disk h ∧ qS.party.keyGens = q.party.keyGens ∧ qS.keyGens = q.keyGens ∧
      qS.party.approvals = q.party.approvals)
    (hqob : (q.party.ready ob).isSome) (hsound : q.party.host.sound = true)
    (hdN : dN.grants = t.held.grants ∧ dN.traces = t.held.traces ++ [τ]) (hτ : TraceOf τ rN)
    (hF : Framed (some cb) (t.below.hedged y0 n0) os') (hN : NamesIn (t.below.hedged y0 n0))
    (hrecs : os'.1.2.2.2.stored = (t.below.hedged y0 n0).1.2.2.2.stored)
    (hcb : ∀ h2 p2, t.st.procs h2 = some p2 → ∀ e ∈ p2.runs, e.2.c ≠ cb)
    (hct : ChainTied pq k.K X t.st.committees os' rN c') (hob : ob ≤ p.started) (hsl : t.st.links + 1 ≤ sN.links) :
    ∀ h2, (w'.proc h2 = none ↔ sN.procs h2 = none) ∧
      ∀ q₁ p₁, w'.proc h2 = some q₁ → sN.procs h2 = some p₁ → ProcTied pq k.K X sN dN os' h2 p₁ q₁ ∧
        w'.calls h2 = p₁.calls ∧ q₁.keyGens ≤ n + 1 ∧ q₁.party.keyGens ≤ n + 1 ∧ q₁.party.host.files = w'.disk h2 := by
  have hlt : ∀ h2 p2, t.st.procs h2 = some p2 → ∀ e ∈ p2.runs, e.2.c < t.below.1.1.links.length := by
    intro h2 p2 hp2 e he
    show e.2.c < t.wires.links.length
    rw [ht.wire.links]; exact (ht.linksOnce.1 h2 p2 hp2).1 e he
  have hlt' : ∀ h2 p2, t.st.procs h2 = some p2 → ∀ e ∈ p2.runs, e.2.c < t.held.traces.length := by
    intro h2 p2 hp2 e he
    rw [ht.wire.traces]; exact (ht.linksOnce.1 h2 p2 hp2).1 e he
  have frame : ∀ h2 p2 q2, t.st.procs h2 = some p2 → ProcTied pq k.K X t.st t.held t.below h2 p2 q2 →
      ProcTied pq k.K X t.st t.held os' h2 p2 q2 := fun h2 p2 q2 hp2 hP =>
    procTied_framed hF hN hrecs (procTied_hedged hP y0 n0) (fun e he c => hcb h2 p2 hp2 e he (Option.some_inj.mp c).symm)
      (hlt h2 p2 hp2)
  intro h2
  by_cases e : h2 = h
  · subst e
    refine ⟨by rw [hwp, hsN]; simp, fun q₁ p₁ h1 h2p => ?_⟩
    rw [hwp, Function.update_self] at h1
    rw [hsN, Function.update_self] at h2p
    obtain rfl := Option.some_inj.mp h1; obtain rfl := Option.some_inj.mp h2p
    obtain ⟨hpt, hcalls, hkg0, hkg1, hfiles⟩ := (ht.procs h2).2 q p hwq hp
    obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10⟩ := hpN
    obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := hqS
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hqS2
    have hmem : PartyTie X sN h2 pN qS.party :=
      PartyTie.moved' hpt.mem sN hsNs ⟨hs1, hr5⟩ ⟨hs2, hr6⟩ hs3 (by rw [hs5, hfiles]) (by rw [hs6, hr7, hpt.mem.keygens])
        ⟨hs8, hr8, hr9⟩
    refine ⟨procTied_signed (frame h2 p q hp hpt) rN c' ob hr1 hr2 hr3 hr4 hrN.1 hrN.2.1 hrN.2.2.1 hrN.2.2.2 hq1 hq2 hq3 hq4 hq5 hqob
        (by rw [hs2]; exact hsound) hsNs.1 (by rw [hsNs.1]; exact hct) hob (hlt' h2 p hp) τ hdN.2 hτ hmem
        (by obtain ⟨m0, hm0, hg0⟩ := hpt.grants; exact ⟨m0, by rw [hr4]; omega, by rw [hdN.1, hs8]; exact hg0⟩)
        (by rw [hdN.1, hr7, hr5]; exact hpt.keyed)
        ⟨by rw [hs3, hF.seeds]; exact hpt.seeded.1, by rw [hs4, hr10]; exact hpt.seeded.2⟩ hr9 hdN.1 hsl, ?_, ?_, ?_, ?_⟩
    · rw [hwc, Function.update_self, hcalls, hr4]
    · rw [hs7]; exact Nat.le_succ_of_le hkg0
    · rw [hs6]; exact Nat.le_succ_of_le hkg1
    · rw [hs5, hwd]
  · refine ⟨by rw [hwp, hsN, Function.update_of_ne e, Function.update_of_ne e]; exact (ht.procs h2).1, fun q₁ p₁ h1 h2p => ?_⟩
    rw [hwp, Function.update_of_ne e] at h1
    rw [hsN, Function.update_of_ne e] at h2p
    obtain ⟨hpt, hcalls, hkg0, hkg1, hfiles⟩ := (ht.procs h2).2 q₁ p₁ h1 h2p
    refine ⟨procTied_heldApp (procTied_congr (frame h2 p₁ q₁ h2p hpt) hsNs (Nat.le_of_succ_le hsl)) hdN.1 [τ] hdN.2 (hlt' h2 p₁ h2p),
      by rw [hwc, Function.update_of_ne e]; exact hcalls, Nat.le_succ_of_le hkg0, Nat.le_succ_of_le hkg1, by rw [hwd]; exact hfiles⟩
end

section
variable {o : Option ℕ} {os os' : OnState G} (hF : Framed o os os') (hN : NamesIn os)
include hF hN
theorem endedL_framed {c : ℕ} (hc : o ≠ some c) {H : Here G} {keep : OutputShares} {x : Option ReadyBatch} (h : EndedL os c H keep x) :
    EndedL os' c H keep x := by
  obtain ⟨l, e, a, h1, h2, h3, h4, h5, hr⟩ := h
  obtain ⟨hl', -, he⟩ := hF.links c l hc h1
  exact ⟨l, e, a, hl', h2, secrets_framed h3 hF.kems hF.pairs hF.names (hN c l h1), h4, (by rw [he e h4]; exact h5), hr⟩
end

section
variable {B W : Type}
theorem readyTied_framed {X : Tables} {pq : QParts B W} {d d' : Hosts G} {o : Option ℕ} {os os' : OnState G}
    (hF : Framed o os os') (hN : NamesIn os) {p : Proc G} {q : SignerQ B W} (h : ReadyTied X pq d os p q)
    (tr : List (Trace G)) (htr : d'.traces = d.traces ++ tr) (hc : ∀ b rd, p.ready.lookup b = some rd → o ≠ some rd.c)
    (hlt : ∀ b rd, p.ready.lookup b = some rd → rd.c < d.traces.length) : ReadyTied X pq d' os' p q := by
  refine ⟨fun b rb hb => ?_, h.2⟩
  obtain ⟨rd, h1, h2, h3, ⟨H, keep, pool, h4, rest⟩, τ, hτ, h5⟩ := h.1 b rb hb
  refine ⟨rd, h1, h2, h3, ⟨H, keep, pool, endedL_framed hF hN (hc b rd h1) h4, rest⟩, τ, ?_, h5⟩
  rw [htr, List.getElem?_append_left (hlt b rd h1)]; exact hτ
end

section
variable {α β B W : Type} {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

def ReadyOne (X : Tables) (pq : QParts B W) (d : Hosts G) (os : OnState G) (p : Proc G) (b : ℕ) (rb : B) : Prop :=
  ∃ rd, p.ready.lookup b = some rd ∧ rd.sid = (pq.ops X).sid rb ∧
    rd.named = List.ofFn ((pq.ops X).keyShare rb) ∧ (∃ H keep pool, EndedL os rd.c H keep (some pool) ∧ H.l.party = rd.party ∧
      H.l.sid = rd.sid ∧ ReadyAs (pq.ops X) rb pool ∧ (∃ S key K, H.l.task = .batch S key K) ∧
      (∀ S key K, H.l.task = .batch S key K → key = pool.key) ∧ H.l.party ∈ H.l.task.parties ∧
      (∀ τ, 32 ≤ τ → pool.image τ = none) ∧ ∃ dL : Duty G, pq.readyIs X rb H keep dL pool) ∧
    ∃ τ ∈ d.traces[rd.c]?, τ.live = true ∧ τ.joins = false ∧ τ.party = rd.party ∧ τ.r.name = rd.named

theorem ready_after_online {n : ℕ} {hist : List Point} {w w' : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q qS : SignerQ B W} {p pN : Proc G}
    (hwq : w.proc h = some q) (hp : t.st.procs h = some p) (ob cb : ℕ) (rb' : B)
    (sN : St G) (dN : Hosts G) (os' : OnState G) (y0 : Bytes) (n0 : ℕ) (τ : Trace G)
    (hwp : ∀ h2, w'.proc h2 = Function.update w.proc h (some qS) h2)
    (hsN : ∀ h2, sN.procs h2 = Function.update t.st.procs h (some pN) h2)
    (hpN : pN.ready = p.ready ∧ pN.dead = p.dead)
    (hqr : qS.party.ready = Function.update q.party.ready ob (some rb'))
    (hdN : dN.traces = t.held.traces ++ [τ])
    (hF : Framed (some cb) (t.below.hedged y0 n0) os') (hN : NamesIn (t.below.hedged y0 n0))
    (hcbr : ∀ h2 p2 b2 rd2, t.st.procs h2 = some p2 → p2.ready.lookup b2 = some rd2 → rd2.c = cb → h2 = h ∧ b2 = ob)
    (hnew : ReadyOne X pq dN os' pN ob rb') :
    ∀ h2 q₁ p₁, w'.proc h2 = some q₁ → sN.procs h2 = some p₁ → ReadyTied X pq dN os' p₁ q₁ := by
  have hlt : ∀ h2 p2, t.st.procs h2 = some p2 → ∀ b rd, p2.ready.lookup b = some rd → rd.c < t.held.traces.length := by
    intro h2 p2 hp2 b rd hb
    rw [ht.wire.traces]; exact (ht.linksOnce.1 h2 p2 hp2).2 b rd hb
  have frame : ∀ h2 p2 q2, t.st.procs h2 = some p2 → (∀ b rd, p2.ready.lookup b = some rd → rd.c ≠ cb) →
      ReadyTied X pq t.held t.below p2 q2 → ReadyTied X pq dN os' p2 q2 := fun h2 p2 q2 hp2 hne hR =>
    readyTied_framed hF hN (readyTied_hedged hR y0 n0) [τ] hdN
      (fun b rd hb c => hne b rd hb (Option.some_inj.mp c).symm) (hlt h2 p2 hp2)
  intro h2 q₁ p₁ h1 h2p
  by_cases e : h2 = h
  · subst e
    rw [hwp, Function.update_self] at h1
    rw [hsN, Function.update_self] at h2p
    obtain rfl := Option.some_inj.mp h1; obtain rfl := Option.some_inj.mp h2p
    have hR0 := readyTied_hedged (ht.ready h2 q p hwq hp) y0 n0
    refine ⟨fun b rb hb => ?_, fun b rd hd hb => ?_⟩
    · rw [hqr] at hb
      by_cases eb : b = ob
      · rw [eb, Function.update_self] at hb; rw [eb, ← Option.some_inj.mp hb]
        exact hnew
      · rw [Function.update_of_ne eb] at hb
        obtain ⟨rd, h1', h2', h3', ⟨H, keep, pool, h4, rest⟩, τ0, hτ0, h5⟩ := hR0.1 b rb hb
        have hne : some cb ≠ some rd.c := fun c => eb (hcbr h2 p b rd hp h1' (Option.some_inj.mp c).symm).2
        refine ⟨rd, by rw [hpN.1]; exact h1', h2', h3', ⟨H, keep, pool, endedL_framed hF hN hne h4, rest⟩, τ0, ?_, h5⟩
        rw [hdN, List.getElem?_append_left (hlt h2 p hp b rd h1')]; exact hτ0
    · rw [hqr]
      by_cases eb : b = ob
      · rw [eb]; simp
      · rw [Function.update_of_ne eb]; rw [hpN.1] at hb; rw [hpN.2] at hd; exact hR0.2 b rd hd hb
  · rw [hwp, Function.update_of_ne e] at h1
    rw [hsN, Function.update_of_ne e] at h2p
    exact frame h2 p₁ q₁ h2p (fun b rd hb hc => e (hcbr h2 p₁ b rd h2p hb hc).1) (ht.ready h2 q₁ p₁ h1 h2p)
end
end Refine.MoulinMajorityFull
