import Refine.MoulinMajorityFull.Proof.ClaimKeepsDrop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartSpend
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1Admit
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartTiedB
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup}

theorem getD_prefix {α : Type} {l l' : List α} (hp : l <+: l') {i : ℕ} (hi : i < l.length) (d : α) :
    l'.getD i d = l.getD i d := by
  obtain ⟨t, rfl⟩ := hp
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem secrets_grows {s s' : Safe G} {l : Link G} {H : Here G} (h : Secrets s l H) (hk : s.kems <+: s'.kems)
    (hp : s.pairs <+: s'.pairs) (hn : s.names <+: s'.names)
    (hr : 1 ≤ l.n → ∀ j ∈ l.task.partners l.party, l.runs j < s.names.length) : Secrets s' l H := by
  refine ⟨fun j => ?_, ?_, fun c hc => ?_, h.audited, fun j hj hne hn1 => ?_, fun h1 j hj => ?_⟩
  · obtain ⟨e1, e2⟩ := h.sent j
    refine ⟨e1, ?_⟩
    rcases e2 with e2 | e2
    · left
      by_cases hi : (l.sent j).2 < s.kems.length
      · rw [getD_prefix hk hi]; exact e2
      · exfalso
        rw [List.getD_eq_default _ _ (by omega)] at e2
        have := congrArg List.length e2
        simp at this
    · exact Or.inr e2
  · rw [← h.seeds]
    refine List.map_congr_left fun c hc => getD_prefix hn (h.seedsIn c hc) _
  · exact lt_of_lt_of_le (h.seedsIn c hc) (hn.length_le)
  · obtain ⟨e1, e2⟩ := h.keys j hj hne hn1
    exact ⟨by rw [getD_prefix hp e2]; exact e1, lt_of_lt_of_le e2 hp.length_le⟩
  · rw [getD_prefix hn (hr h1 j hj)]; exact h.runs h1 j hj

theorem mirrorE_grows {K : Kem} {os os' : OnState G} (hg : Grows os os') (hri : RunsIn os) {c : ℕ} {γ : Type}
    {p : Paused G γ} {rest : Last (PrepResult G) → Run G γ} (h : MirrorE K os c p rest) : MirrorE K os' c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  refine ⟨l, e, a, kf, lock, hg.linksAt c l h1, h2,
    secrets_grows h3 hg.kems (by rw [hg.pairs]) hg.names (hri c l h1), h4, hg.early e a h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, fun hn j hj => ?_⟩
  have e18 := h18 hn j hj
  by_cases hi : (l.sent j).2 < os.2.1.kems.length
  · rw [getD_prefix hg.kems hi]; exact e18
  · exfalso
    rw [List.getD_eq_default _ _ (by omega)] at e18
    have := congrArg List.length e18
    simp at this

theorem mirrorEH_grows {K : Kem} {os os' : OnState G} (hg : Grows os os') (hri : RunsIn os) {c : ℕ} {γ : Type}
    {p : Paused G γ} {rest : Last (PrepResult G) → Run G γ} (h : MirrorEH K os c p rest) : MirrorEH K os' c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  refine ⟨l, e, a, kf, lock, hg.linksAt c l h1, h2,
    secrets_grows h3 hg.kems (by rw [hg.pairs]) hg.names (hri c l h1), h4, hg.early e a h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, fun hn j hj => ?_⟩
  have e18 := h18 hn j hj
  by_cases hi : (l.sent j).2 < os.2.1.kems.length
  · rw [getD_prefix hg.kems hi]; exact e18
  · exfalso
    rw [List.getD_eq_default _ _ (by omega)] at e18
    have := congrArg List.length e18
    simp at this

theorem joinedH_grows {K : Kem} {os os' : OnState G} (hg : Grows os os') (hri : RunsIn os) {c : ℕ} {γ : Type}
    {p : Paused G γ} {o : γ → Option Bytes} (h : JoinedH K o os c p) : JoinedH K o os' c p :=
  let ⟨rest, m, hr⟩ := h; ⟨rest, mirrorEH_grows hg hri m, hr⟩

theorem mirrorL_grows {K : Kem} {os os' : OnState G} (hg : Grows os os') (hri : RunsIn os) {c : ℕ} {γ δ : Type}
    {p : Paused G γ} {keep : OutputShares} {serve : (x : Ask) → Run G x.Ans} {fin : δ → PostCommit G (Option ReadyBatch)}
    {rest : Last δ → Run G γ} (h : MirrorL K os c p keep serve fin rest) : MirrorL K os' c p keep serve fin rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, hr⟩ := h
  exact ⟨l, e, a, kf, lock, hg.linksAt c l h1, h2, secrets_grows h3 hg.kems (by rw [hg.pairs]) hg.names (hri c l h1), h4, (by rw [hg.late]; exact h5), hr⟩

theorem endedL_grows {os os' : OnState G} (hg : Grows os os') (hri : RunsIn os) {c : ℕ} {H : Here G} {keep : OutputShares}
    {x : Option ReadyBatch} (h : EndedL os c H keep x) : EndedL os' c H keep x := by
  obtain ⟨l, e, a, h1, h2, h3, h4, h5, hr⟩ := h
  exact ⟨l, e, a, hg.linksAt c l h1, h2, secrets_grows h3 hg.kems (by rw [hg.pairs]) hg.names (by
    intro hn j hj
    exact hri c l h1 hn j hj), h4, (by rw [hg.late]; exact h5), hr⟩

section
variable {B W : Type}
theorem joined_grows {K : Kem} {os os' : OnState G} (hg : Grows os os') (hri : RunsIn os) {β : Type} {view : β → Ending}
    {dt : Duty G} {c : ℕ} {p : Paused G β} (h : Joined K view dt os c p) : Joined K view dt os' c p := by
  rcases h with ⟨rest, share, hE, hsh, hseam⟩ | ⟨γ, keep, fin, rest, hL, hend⟩
  · exact Or.inl ⟨rest, share, mirrorE_grows hg hri hE, by rw [hg.late]; exact hsh, hseam⟩
  · exact Or.inr ⟨γ, keep, fin, rest, mirrorL_grows hg hri hL, hend⟩

theorem chainTied_grows {pq : QParts B W} {K : Kem} {X : Tables} {rs : List (ℕ × Bytes × Bytes)} {os os' : OnState G}
    (hg : Grows os os') (hri : RunsIn os) {r : RunOf G} {ch : Chain (DutyQ B W)} (h : ChainTied pq K X rs os r ch) :
    ChainTied pq K X rs os' r ch := by
  obtain ⟨γ, P, p, R, view, dt, t, hR, hm, hc, hj, rest⟩ := h
  exact ⟨γ, P, p, R, view, dt, t, hR, hm, hc, hj.imp (.imp_right (joined_grows hg hri))
    (.imp_right fun a => joinedH_grows (o := fun v => some (view v).shown) hg hri a), rest⟩

theorem runsTied_grows {pq : QParts B W} {K : Kem} {X : Tables} {rs : List (ℕ × Bytes × Bytes)} {os os' : OnState G}
    (hg : Grows os os') (hri : RunsIn os) {p : Proc G} {q : PartyQ (DutyQ B W) B ApprovalsQ} (h : RunsTied pq K X rs os p q) :
    RunsTied pq K X rs os' p q :=
  fun c o f ch hw => let ⟨r, hr, e1, e2, e3, e4⟩ := h c o f ch hw; ⟨r, hr, e1, e2, e3, chainTied_grows hg hri e4⟩

theorem procTied_grows {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d : Hosts G} {os os' : OnState G}
    (hg : Grows os os') (hri : RunsIn os) {h : Party G} {p : Proc G} {q : SignerQ B W} (hp : ProcTied pq K X s d os h p q)
    (hc : ∀ e ∈ p.runs, e.2.c < os.1.1.links.length) (hseed : os'.2.2.1 = os.2.2.1) : ProcTied pq K X s d os' h p q := by
  refine { hp with
    runs := runsTied_grows hg hri hp.runs
    closed := fun e he hw => ⟨fun l hl => ?_, (hp.closed e he hw).2⟩
    seeded := by rw [hseed]; exact hp.seeded }
  have hl0 : os.1.1.links[e.2.c]? = some l := by
    have hlt := hc e he
    rw [List.getElem?_eq_getElem hlt] at *
    have := hg.linksAt e.2.c _ (List.getElem?_eq_getElem hlt)
    rw [this] at hl
    exact hl
  exact (hp.closed e he hw).1 l hl0

end

section
variable {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem approvalBytes_spendQ {X : Tables} {hist : List Point} {a : ApprovalsQ} (h : ApprovalBytes X hist a) (t : Asked)
    (new : Bool) : ApprovalBytes X hist (a.spend t new) := by
  refine h.sub (fun key d0 n e => ?_) (fun key jq n e => ?_)
  · unfold ApprovalsQ.spend at e
    split at e
    · next p _ =>
      split at e
      · exact ⟨n, e⟩
      · by_cases hk : key = p
        · subst hk; simp only [Function.update_self, Option.map_eq_some_iff] at e
          obtain ⟨e0, h0, he⟩ := e; exact ⟨e0.2, by rw [h0]; cases e0; simp at he; rw [he.1]⟩
        · simp only [Function.update_of_ne hk] at e; exact ⟨n, e⟩
    · exact ⟨n, e⟩
  · unfold ApprovalsQ.spend at e
    split at e
    · next p _ =>
      split at e
      · by_cases hk : key = p
        · subst hk; simp only [Function.update_self, Option.map_eq_some_iff] at e
          obtain ⟨e0, h0, he⟩ := e; exact ⟨e0.2, by rw [h0]; cases e0; simp at he; rw [he.1]⟩
        · simp only [Function.update_of_ne hk] at e; exact ⟨n, e⟩
      · exact ⟨n, e⟩
    · exact ⟨n, e⟩

section
variable {B W : Type}
theorem admittedQ_committee (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').party.committee = q.party.committee := by
  unfold admittedQ PartyQ.spend; split_ifs <;> rfl
theorem admittedQ_approvals (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').party.approvals = q.party.approvals ∨
      (admittedQ q box tk new c' h').party.approvals = q.party.approvals.spend tk new := by
  unfold admittedQ PartyQ.spend; split_ifs <;> simp
end

theorem startedProc_ready (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).ready = p.ready := by unfold startedProc Proc.spend; split_ifs <;> rfl
theorem startedProc_number (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).number = p.number := by unfold startedProc Proc.spend; split_ifs <;> rfl
theorem startedProc_started (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).started = p.started + 1 := by unfold startedProc Proc.spend; split_ifs <;> rfl
theorem startedProc_calls (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).calls = p.calls := by unfold startedProc Proc.spend; split_ifs <;> rfl
theorem startedProc_dead (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).dead = p.dead := by unfold startedProc Proc.spend; split_ifs <;> rfl
theorem startedProc_approved (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).approved = p.approved := by unfold startedProc Proc.spend; split_ifs <;> rfl
theorem startedProc_hedge (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).hedge = p.hedge := by unfold startedProc Proc.spend; split_ifs <;> rfl

section
variable {B W : Type}
theorem readyTied_start {X : Tables} {pq : QParts B W} {d d' : Hosts G} {os os' : OnState G} {p p' : Proc G}
    {q q' : SignerQ B W} (hr : ReadyTied X pq d os p q) (hg : Grows os os') (hri : RunsIn os) (τ : Trace G)
    (htr : d'.traces = d.traces ++ [τ]) (hc : ∀ b rd, p.ready.lookup b = some rd → rd.c < d.traces.length)
    (hpr : p'.ready = p.ready) (hpd : p'.dead = p.dead) (hqr : q'.party.ready = q.party.ready) :
    ReadyTied X pq d' os' p' q' := by
  refine ⟨fun b rb hb => ?_, fun b rd hd hb => ?_⟩
  · rw [hqr] at hb
    obtain ⟨rd, h1, h2, h3, ⟨H, keep, pool, h4, h5⟩, τ0, hτ0, h6⟩ := hr.1 b rb hb
    refine ⟨rd, by rw [hpr]; exact h1, h2, h3, ⟨H, keep, pool, endedL_grows hg hri h4, h5⟩, τ0, ?_, h6⟩
    rw [htr, List.getElem?_append_left (hc b rd h1)]; exact hτ0
  · rw [hqr]; rw [hpr] at hb; rw [hpd] at hd; exact hr.2 b rd hd hb
theorem admittedQ_messages (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').messages = q.messages := by
  unfold admittedQ; split_ifs <;> rfl
theorem admittedQ_memmessages (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').party.messages = q.party.messages := by
  unfold admittedQ PartyQ.spend; split_ifs <;> rfl
theorem admittedQ_phases (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').party.phases = q.party.phases := by
  unfold admittedQ PartyQ.spend; split_ifs <;> rfl
theorem admittedQ_waiting (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').party.waiting =
      Function.update q.party.waiting (q.party.started + 1) (some (q.party.started + 1, 1, c')) := by
  unfold admittedQ PartyQ.spend; split_ifs <;> rfl
theorem admittedQ_host (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').party.host = h' := by
  unfold admittedQ PartyQ.spend; split_ifs <;> rfl
theorem admittedQ_started (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').party.started = q.party.started + 1 := by
  unfold admittedQ PartyQ.spend; split_ifs <;> rfl
theorem admittedQ_number (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').number = q.number := by
  unfold admittedQ; split_ifs <;> rfl
theorem admittedQ_calls (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').calls = q.calls + 1 := by
  unfold admittedQ; split_ifs <;> rfl
theorem admittedQ_keyGens (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').keyGens ≤ q.keyGens ∧ (admittedQ q box tk new c' h').party.keyGens ≤ q.party.keyGens := by
  unfold admittedQ PartyQ.spend; split_ifs <;> simp
theorem admittedQ_ready (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host) :
    (admittedQ q box tk new c' h').party.ready = q.party.ready := by
  unfold admittedQ PartyQ.spend; split_ifs <;> rfl
end

section
variable {B W : Type}
theorem procTied_started {pq : QParts B W} {K : Kem} {X : Tables} {s s' : St G} {d d' : Hosts G}
    {os os' : OnState G} {h : Party G} {p pS : Proc G} {q q'' : SignerQ B W} (hpt : ProcTied pq K X s d os h p q)
    (hg : Grows os os') (hri : RunsIn os) (rN : RunOf G) (c' : Chain (DutyQ B W))
    (hruns : pS.runs = (p.started + 1, rN) :: p.runs) (hstarted : pS.started = p.started + 1) (hnum : pS.number = p.number)
    (hcalls : pS.calls = p.calls + 1) (hrN : rN.c = os.1.1.links.length) (hrNo : rN.owner = p.started + 1)
    (hrNf : rN.round = 1) (hrNp : rN.passed = false)
    (hqw : q''.party.waiting = Function.update q.party.waiting (q.party.started + 1) (some (q.party.started + 1, 1, c')))
    (hqs : q''.party.started = q.party.started + 1) (hqn : q''.number = q.number) (hqc : q''.calls = q.calls + 1)
    (hqr : q''.party.ready = q.party.ready) (hqsound : q''.party.host.sound = true)
    (hct : ChainTied pq K X s'.committees os' rN c') (hsr : s'.committees = s.committees)
    (hc : ∀ e ∈ p.runs, e.2.c < os.1.1.links.length) (hown : ∀ e ∈ p.runs, e.2.owner ≤ p.started)
    (τ : Trace G) (htr : d'.traces = d.traces ++ [τ]) (hlen : d.traces.length = os.1.1.links.length)
    (hτ : TraceOf τ rN)
    (hmem : PartyTie X s' h pS q''.party) (hgr : ∃ n ≤ pS.calls, GrantsAre X h d'.grants n q''.party.approvals)
    (hkeyed : (d'.grants.filter fun g => g.host = h ∧ g.r.name = []).length = pS.keygens ∧
      ∀ g ∈ d'.grants, g.host = h → g.r.name = [] → g.joins = true ∧ g.new = hashOf X pS.committee ∧ g.apart ∧
        g.r = ⟨[], [], 0, 0, []⟩)
    (hsl : pS.started ≤ s'.links)
    (hjoin : ∀ nm y e, nm.length = 64 → pS.joining.lookup (nm, y) = some e → ∀ g ∈ d'.grants, g.host = h → g.joins = true →
      g.r.name = nm → g.new = y → g.r.committee = e.2.2.committee ∧ g.r.name = e.2.2.name ∧ g.r.rho = e.2.2.rho ∧ g.r.t = e.2.2.t)
    (hseeded : q''.party.host.seed = os'.2.2.1 h ∧ q''.party.host.hedge = pS.hedge) :
    ProcTied pq K X s' d' os' h pS q'' := by
  have hsta := hpt.started
  have hfr := hpt.fresh
  have hnew : ∀ e ∈ p.runs, e.1 ≠ q.party.started + 1 := fun e he => by have := hfr e he; omega
  refine ⟨hmem, hgr, ?_, by rw [hqn, hnum]; exact hpt.number, by rw [hqs, hstarted, hsta], ?_, ?_, ?_, ?_, by rw [hqc, hcalls, hpt.qcalls], ?_, hkeyed, hseeded, hsl, ?_, ?_, hjoin⟩
  ·
    intro c0 o f ch hw
    rw [hqw] at hw
    by_cases e : c0 = q.party.started + 1
    · subst e; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl, rfl⟩ := hw
      refine ⟨(p.started + 1, rN), by rw [hruns]; exact List.mem_cons_self, by rw [hsta], by rw [hrNo, hsta],
        (if_neg fun a => Bool.false_ne_true (hrNp ▸ a.2)).trans hrNf, hct⟩
    · rw [Function.update_of_ne e] at hw
      obtain ⟨r0, hr0, e1, e2, e3, e4⟩ := hpt.runs c0 o f ch hw
      exact ⟨r0, by rw [hruns]; exact List.mem_cons_of_mem _ hr0, e1, e2, e3, by rw [hsr]; exact chainTied_grows hg hri e4⟩
  ·
    intro e he hw
    rw [hruns] at he
    rcases List.mem_cons.1 he with rfl | he
    · rw [hqw] at hw; simp only [hsta, Function.update_self] at hw; cases hw
    · rw [hqw, Function.update_of_ne (hnew e he)] at hw
      obtain ⟨c1, c2, c3⟩ := hpt.closed e he hw
      refine ⟨fun l hl => ?_, fun c0 o f ch hw' => ?_, by rw [hqr]; exact c3⟩
      · have hlt := hc e he
        have hl1 : os.1.1.links[e.2.c]? = some (os.1.1.links[e.2.c]'hlt) := List.getElem?_eq_getElem hlt
        rw [hg.linksAt _ _ hl1] at hl; obtain rfl := Option.some_inj.mp hl
        exact c1 _ hl1
      · rw [hqw] at hw'
        by_cases e2 : c0 = q.party.started + 1
        · subst e2; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hw'
          obtain ⟨rfl, -, -⟩ := hw'
          have := hown e he; rw [hsta]; omega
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
      rw [htr, hrN, ← hlen]; simp
    · rw [hqw, Function.update_of_ne (hnew e he)] at hw
      obtain ⟨τ0, hτ0, h0⟩ := hpt.traced e he hw
      refine ⟨τ0, ?_, h0⟩
      rw [htr, List.getElem?_append_left (by rw [hlen]; exact hc e he)]; exact hτ0
  ·
    intro e he; rw [hruns] at he; rw [hstarted]
    rcases List.mem_cons.1 he with rfl | he
    · exact le_of_eq hrNo
    · have := hpt.owners e he; omega
  ·
    intro e he; rw [hruns] at he; rw [hcalls]
    rcases List.mem_cons.1 he with rfl | he
    · show rN.round ≤ p.calls + 1; rw [hrNf]; omega
    · have := hpt.rounds e he; omega
end

section
variable {B W : Type}
theorem procTied_other {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d d' : Hosts G}
    {os os' : OnState G} {h2 : Party G} {p2 : Proc G} {q2 : SignerQ B W} (hpt : ProcTied pq K X s d os h2 p2 q2)
    (hg : Grows os os') (hri : RunsIn os) (hgr : d'.grants.filter (·.host = h2) = d.grants.filter (·.host = h2))
    (τ : Trace G) (htr : d'.traces = d.traces ++ [τ]) (hlen : d.traces.length = os.1.1.links.length)
    (hc : ∀ e ∈ p2.runs, e.2.c < os.1.1.links.length) (hseed : os'.2.2.1 = os.2.2.1) : ProcTied pq K X s d' os' h2 p2 q2 := by
  have hmem : ∀ g0, g0 ∈ d'.grants ∧ g0.host = h2 ↔ g0 ∈ d.grants ∧ g0.host = h2 := by
    intro g0
    have := congrArg (g0 ∈ ·) hgr
    simpa [List.mem_filter] using this
  have hp := procTied_grows hg hri hpt hc hseed
  refine { hp with
    grants := ?_
    traced := ?_
    keyed := ?_
    joinRep := fun nm y e hl he g hg hh hj hn hnw => hpt.joinRep nm y e hl he g ((hmem g).1 ⟨hg, hh⟩).1 hh hj hn hnw }
  · obtain ⟨n0, hn0, hG0⟩ := hpt.grants
    refine ⟨n0, hn0, hG0.congr ?_⟩
    have e1 : ∀ l : List (Grant G), l.filter (fun g => g.host = h2 ∧ g.r.name.length = 64) =
        (l.filter (·.host = h2)).filter (fun g => g.r.name.length = 64) := by
      intro l; rw [List.filter_filter]; exact List.filter_congr fun g _ => by rw [Bool.and_comm, Bool.decide_and]
    rw [e1, e1, hgr]
  · intro e he hw
    obtain ⟨τ0, hτ0, h0⟩ := hpt.traced e he hw
    refine ⟨τ0, ?_, h0⟩
    rw [htr, List.getElem?_append_left (by rw [hlen]; exact hc e he)]; exact hτ0
  · have e1 : ∀ l : List (Grant G), l.filter (fun g => g.host = h2 ∧ g.r.name = []) =
        (l.filter (·.host = h2)).filter (fun g => g.r.name = []) := by
      intro l; rw [List.filter_filter]; exact List.filter_congr fun g _ => by rw [Bool.and_comm, Bool.decide_and]
    refine ⟨by rw [e1, hgr, ← e1]; exact hpt.keyed.1, fun g0 hg0 hh0 hn0 => hpt.keyed.2 g0 ((hmem g0).1 ⟨hg0, hh0⟩).1 hh0 hn0⟩
end

theorem filter_erase_not {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) (l : List α) (a : α) (ha : p a = false) :
    (l.erase a).filter p = l.filter p := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb; simp [ha]
    · rw [List.erase_cons_tail (by simpa using hb)]; simp only [List.filter_cons, ih]

theorem ledgerTied_started {P : Program G} {X : Tables} (k : Kit G) {s s' : St G} {d d' : Hosts G} {st : State G}
    {w : World P X} (hL : LedgerTied k X s d st w) (h : Party G) (e : Logged G) (new : Bool) (dd : Bytes) (y : Handle)
    (v : Option Bytes) (qs : List Bytes) (hcall : e.call = liveCall new dd) (hsh : e.shown = .started (some y) v)
    (hhost : e.host = h) (hdisk : e.disk = w.disk h) (hproc : e.proc = (w.started h).1) (hq : decodeParts dd = some qs)
    (hlive : w.proc h ≠ none)
    (w' : World P X) (hl : w'.log = e :: w.log) (hr : w'.committees = w.committees) (hk : w'.disk = w.disk)
    (hstarted : w'.started = w.started) (hprocs : ∀ h2, w'.proc h2 ≠ none → w.proc h2 ≠ none)
    (hs : s'.stored = s.stored) (hsr : s'.committees = s.committees)
    (hsp : ∀ h2 p2, s'.procs h2 = some p2 → ∃ p0, s.procs h2 = some p0 ∧ p2.approved = p0.approved ∧ p2.ready = p0.ready ∧
      p2.number = p0.number)
    (hdo : d'.opened = d.opened) (hdv : d'.vouched = d.vouched) (hdd : d'.disk = d.disk) (hdr : d'.committees = d.committees)
    (g : Option (Grant G)) (j : Party G) (hjh : k.host j = h)
    (hdg : d'.grants = g.elim d.grants d.grants.erase) (hds : d'.spent = g.toList.map (j, ·) ++ d.spent)
    (hargs : (spendArgs new qs = none ∧ g = none) ∨ ∃ a, spendArgs new qs = some a ∧
      g = d.grants.find? (fun g0 => g0.host = h ∧ g0.joins = a.1 ∧ g0.r.name = a.2.1 ∧ g0.new = a.2.2))
    (hkey : ∀ g1, g = some g1 → g1.r.name = [] → g1.joins = true)
    (hfw : ∀ a y', w.ledger.wrote h a = some ((w.started h).1, some y') → y' ≠ y)
    (hfr : ∀ p0, s.procs h = some p0 → ∀ b rd, p0.ready.lookup b = some rd → (p0.number, b) ≠ y) :
    LedgerTied k X s' d' st w' := by
  have hL' : w'.ledger = Ledger.step X w.ledger e := ledger_cons w w' e hl
  have hdisks : w.ledger.disks e.host = e.disk := by rw [hhost, hdisk, hL.disks]
  rw [ledger_started X w.ledger e new dd y v qs hcall hsh hdisks hq, hhost, hproc] at hL'
  have hpart : w'.ledger.opened = w.ledger.opened ∧ w'.ledger.vouched = w.ledger.vouched ∧
      w'.ledger.approved = w.ledger.approved ∧ w'.ledger.sessions = w.ledger.sessions ∧ w'.ledger.wrote = w.ledger.wrote ∧
      w'.ledger.disks = w.ledger.disks ∧ w'.ledger.runs = (h, (w.started h).1, y, dd) :: w.ledger.runs := by
    rw [hL']
    split
    · unfold Ledger.spend; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hlo, hlv, hla, hlw, hlwr, hldk, hlr⟩ := hpart
  have hgr0 := hL.grants h hlive
  have hsp2 : (w'.ledger.spent = w.ledger.spent ∧ w'.ledger.grants = w.ledger.grants ∧ g = none) ∨
      ∃ a, w'.ledger.spent = (g.map fun g1 => (h, g1.toG)).toList ++ w.ledger.spent ∧
        ((w'.ledger.grants.filter fun x => x.1 = h ∧ x.2.1 = (w.started h).1).map (·.2.2) =
          ((g.elim d.grants d.grants.erase).filter (·.host = h)).map Grant.toG) ∧
        (∀ x ∈ w'.ledger.grants, x ∈ w.ledger.grants) ∧ (∀ x ∈ w.ledger.grants, x.1 ≠ h → x ∈ w'.ledger.grants) ∧
        spendArgs new qs = some a := by
    rcases hargs with ⟨ha, hg⟩ | ⟨a, ha, hg⟩
    · left; refine ⟨?_, ?_, hg⟩ <;> rw [hL'] <;> simp only [ha]
    · right
      have hag := spend_agrees ({ w.ledger with runs := (h, (w.started h).1, y, dd) :: w.ledger.runs } : Ledger G) d.grants h
        (w.started h).1 a.1 a.2.1 a.2.2 hgr0
      rw [← hg] at hag
      refine ⟨a, ?_, ?_, ?_, ?_, ha⟩
      · rw [hL']; simp only [ha]; exact hag.1
      · rw [hL']; simp only [ha]; exact hag.2
      · intro x hx; rw [hL'] at hx; simp only [ha] at hx; unfold Ledger.spend at hx
        split at hx
        · exact List.mem_of_mem_erase hx
        · exact hx
      · intro x hx hxh; rw [hL']; simp only [ha]; unfold Ledger.spend
        split
        · next x0 hx0 =>
          have : x0.1 = h := by have := List.find?_some hx0; simp at this; exact this.1
          exact (List.mem_erase_of_ne (fun e0 => hxh (by rw [e0]; exact this))).2 hx
        · exact hx
  have hrecs : ∀ h2 a r, w'.HoldsShare k h2 a r ↔ w.HoldsShare k h2 a r := by intro h2 a r; simp only [World.HoldsShare, hk]
  have hseats : ∀ dd2 j2, w'.SignsIn dd2 j2 ↔ w.SignsIn dd2 j2 := by intro dd2 j2; simp only [World.SignsIn, hr]
  have hplace : ∀ h2 a, s'.placeOf h2 a = s.placeOf h2 a := by intro h2 a; simp only [St.placeOf, hs]
  have hspent_sub : ∀ x ∈ w.ledger.spent, x ∈ w'.ledger.spent := by
    intro x hx
    rcases hsp2 with ⟨e1, -, -⟩ | ⟨a, e1, -⟩ <;> rw [e1]
    · exact hx
    · exact List.mem_append_right _ hx
  refine {
    opened := fun j2 m hm => ?_
    spent := fun j2 gr hg2 => ?_
    vouched := fun j2 rep hv => hlv ▸ hL.vouched j2 rep (hdv ▸ hv)
    recs := ⟨hs ▸ hL.recs.1, fun i e0 he => hL.recs.2 i e0 (hs ▸ he)⟩
    shares := fun h2 a r hw => ?_
    phases := fun y2 hy => ?_
    committeesOnce := by rw [hr]; exact hL.committeesOnce
    filed := fun h2 a b e0 => ?_
    made := fun h2 a r hw ho x hx hxr => hL.made h2 a r ((hrecs h2 a r).1 hw) ho x (hr ▸ hx) hxr
    reshared := fun h2 a r p2 y2 dd2 hw ho hwr hrn => ?_
    keyGrants := fun j2 gr hg2 hn => ?_
    dutyRec := fun j2 rep hj => ?_
    storedRep := fun e0 he => by rw [hdd, hdr]; exact hL.storedRep e0 (hs ▸ he)
    diskNames := by rw [hdd]; exact hL.diskNames
    oneReport := fun h2 a r h' a' r' hw hw' => hL.oneReport h2 a r h' a' r' ((hrecs _ _ _).1 hw) ((hrecs _ _ _).1 hw')
    disks := by rw [hldk, hk]; exact hL.disks
    grants := fun h2 hh2 => ?_
    approved := fun h2 p2 hp2 nm m hm => ?_
    readyRuns := fun h2 p2 hp2 b rd hb => ?_ }
  · obtain ⟨y0, hy0, e1, e2⟩ := hL.opened j2 m (hdo ▸ hm); exact ⟨y0, hr ▸ hy0, e1, hlo ▸ e2⟩
  · rw [hds] at hg2
    rcases List.mem_append.1 hg2 with hg2 | hg2
    · cases hgc : g with
      | none => rw [hgc] at hg2; cases hg2
      | some g1 =>
        rw [hgc] at hg2
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hg2
        obtain ⟨rfl, rfl⟩ := hg2
        rcases hsp2 with ⟨-, -, hn⟩ | ⟨a, e1, -⟩
        · rw [hgc] at hn; cases hn
        · rw [e1, hgc, hjh]; simp [Grant.toG]
    · exact hspent_sub _ (hL.spent j2 gr hg2)
  · obtain ⟨y0, e1, e2⟩ := hL.shares h2 a r ((hrecs h2 a r).1 hw); exact ⟨y0, by rw [hplace]; exact e1, e2⟩
  · obtain ⟨x, hx, dd0, hdd', e1, e2, a', rec', hrec, e3, z, e4, e5⟩ := hL.phases y2 hy
    exact ⟨x, hlw ▸ hx, dd0, by rw [hlr]; exact List.mem_cons_of_mem _ hdd', e1, fun j2 => (hseats dd0 j2).trans (e2 j2),
      a', rec', (hrecs _ _ _).2 hrec, e3, z, by rw [hplace]; exact e4, e5⟩
  · rw [hk] at e0; rw [hlwr]; exact hL.filed h2 a b e0
  · rw [hlr] at hrn
    rcases List.mem_cons.1 hrn with e0 | hrn
    · simp only [Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e0
      exact absurd rfl (hfw a y2 (hlwr ▸ hwr))
    · obtain ⟨e1, he1, S, key, ρ, f1, f2, f3, f4, ⟨x, hx, f5, f6⟩, ⟨x', hx', f7, f8⟩⟩ :=
        hL.reshared h2 a r p2 y2 dd2 ((hrecs h2 a r).1 hw) ho (hlwr ▸ hwr) hrn
      exact ⟨e1, he1, S, key, ρ, f1, fun j2 => (f2 j2).trans (hseats dd2 j2).symm, f3, f4, ⟨x, hr ▸ hx, f5, f6⟩,
        ⟨x', hr ▸ hx', f7, f8⟩⟩
  · rw [hds] at hg2
    rcases List.mem_append.1 hg2 with hg2 | hg2
    · cases hgc : g with
      | none => rw [hgc] at hg2; cases hg2
      | some g1 =>
        rw [hgc] at hg2
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hg2
        obtain ⟨rfl, rfl⟩ := hg2
        exact hkey _ hgc hn
    · exact hL.keyGrants j2 gr hg2 hn
  · obtain ⟨a, r, hw, e1⟩ := hL.dutyRec j2 rep (hdd ▸ hj); exact ⟨a, r, (hrecs _ _ _).2 hw, e1⟩
  · obtain ⟨p0, h0, e1, -, -⟩ := hsp h2 p2 hp2
    rw [hla, hstarted]; exact hL.approved h2 p0 h0 nm m (e1 ▸ hm)
  · obtain ⟨p0, h0, e1, e2, e3⟩ := hsp h2 p2 hp2
    rw [e2] at hb
    obtain ⟨d0, h1, h2', h3, h4, x, hx, h5, h6⟩ := hL.readyRuns h2 p0 h0 b rd hb
    refine ⟨d0, by rw [hlr, hstarted, e3]; exact List.mem_cons_of_mem _ h1, h2', fun d1 hd1 => ?_, h4, x, ?_, h5, h6⟩
    · rw [hlr, hstarted, e3] at hd1
      rcases List.mem_cons.1 hd1 with e0 | hd1
      · simp only [Prod.mk.injEq] at e0
        obtain ⟨rfl, -, e4, -⟩ := e0
        exact absurd e4 (hfr p0 h0 b rd hb)
      · exact h3 d1 hd1
    · rw [hsr]; exact hx
  · rw [hstarted, hL']
    rcases hargs with ⟨ha, hg⟩ | ⟨a, ha, hg⟩
    · simp only [ha]; rw [hdg, hg]; exact hL.grants h2 (hprocs h2 hh2)
    · simp only [ha]
      by_cases e2 : h2 = h
      · subst e2
        have hag := spend_agrees ({ w.ledger with runs := (h2, (w.started h2).1, y, dd) :: w.ledger.runs } : Ledger G) d.grants h2
          (w.started h2).1 a.1 a.2.1 a.2.2 hgr0
        rw [hdg, hg]; exact hag.2
      · have hL1 : (({ w.ledger with runs := (h, (w.started h).1, y, dd) :: w.ledger.runs } : Ledger G).spend h
            (w.started h).1 a.1 a.2.1 a.2.2).grants.filter (fun x => x.1 = h2 ∧ x.2.1 = (w.started h2).1) =
            w.ledger.grants.filter (fun x => x.1 = h2 ∧ x.2.1 = (w.started h2).1) := by
          unfold Ledger.spend
          split
          · next x0 hx0 =>
            have hx0h : x0.1 = h := by have := List.find?_some hx0; simp at this; exact this.1
            exact filter_erase_not _ _ _ (by simp [hx0h, Ne.symm e2])
          · rfl
        have hd1 : d'.grants.filter (·.host = h2) = d.grants.filter (·.host = h2) := by
          rw [hdg]
          cases hgc : g with
          | none => rfl
          | some g1 =>
            rw [hgc] at hg
            have hg1h : g1.host = h := by have := List.find?_some hg.symm; simp at this; exact this.1
            exact filter_erase_not _ _ _ (by simp [hg1h, Ne.symm e2])
        rw [hL1, hd1]; exact hL.grants h2 (hprocs h2 hh2)

theorem startedProc_joining (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) (key : Bytes × Bytes)
    {e : ℕ × Bytes × Report} (he : (startedProc p new x j dd c).joining.lookup key = some e) :
    ∃ e0, p.joining.lookup key = some e0 ∧ e.2.2 = e0.2.2 := by
  unfold startedProc Proc.spend at he
  simp only at he
  split_ifs at he <;> first
    | exact ⟨e, he, rfl⟩
    | (cases hl : p.joining.lookup (x.keyShare, x.new) with
        | none => rw [hl] at he; exact ⟨e, he, rfl⟩
        | some e1 =>
          rw [hl] at he; simp only [Option.elim] at he
          rw [lookup_assoc_spend] at he
          by_cases hk : key = (x.keyShare, x.new)
          · rw [if_pos hk] at he; subst hk; obtain rfl := Option.some_inj.mp he; exact ⟨e1, hl, rfl⟩
          · rw [if_neg hk] at he; exact ⟨e, he, rfl⟩)

section
variable {B W : Type}
theorem bounded_admittedQ (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W)) (h' : Host)
    (hb : q.party.Bounded) (hr : q.party.started + 1 < 2 ^ 64) : (admittedQ q box tk new c' h').party.Bounded := by
  obtain ⟨b0, b1, b2, b3⟩ := hb
  unfold PartyQ.Bounded PartyQ.InRange
  rw [admittedQ_started, admittedQ_waiting, admittedQ_phases, admittedQ_ready]
  refine ⟨hr, fun r0 h0 => ?_, fun r0 h0 => ?_, fun r0 h0 => ?_⟩
  · by_cases e : r0 = q.party.started + 1
    · subst e; omega
    · rw [Function.update_of_ne e] at h0; have := b1 r0 h0; unfold PartyQ.InRange at this; omega
  · have := b2 r0 h0; unfold PartyQ.InRange at this; omega
  · have := b3 r0 h0; unfold PartyQ.InRange at this; omega
end

theorem spend_new_of {a : ApprovalsQ} {t : Asked} {new : Bool} {p0 : Dig × Dig} {e : JoinQ × ℕ}
    (he : (a.spend t new).new p0 = some e) : ∃ m, a.new p0 = some (e.1, m) := by
  unfold ApprovalsQ.spend at he
  split at he
  · next p _ =>
    split at he
    · by_cases hk : p0 = p
      · subst hk; simp only [Function.update_self, Option.map_eq_some_iff] at he
        obtain ⟨e0, h0, rfl⟩ := he; exact ⟨e0.2, by rw [h0]⟩
      · simp only [Function.update_of_ne hk] at he; exact ⟨e.2, he⟩
    · exact ⟨e.2, he⟩
  · exact ⟨e.2, he⟩

theorem tied_started (hpq : pq.Sound) (hG : G.Ok) (hk : k.Ok) (hR : Reach k M) (d : Drawn) (h : Party G) (new : Bool)
    (dd : Bytes) (f : Fault) (c : ℕ) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (u : Fin 3 → Sixty) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t)
    (hn : n < M) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hok : t.st.Passes k N h p (liveCall new dd) ∧ (liveCall new dd).lastCount c < 2 ^ 64 ∧
      (f.fails = true → ∀ e, liveCall new dd ≠ .start e ∧ liveCall new dd ≠ .join e))
    (hdead : p.dead = false) {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
      { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } dd tk new = some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x)
    {d' : Hosts G} {b' : Lower k last} {l' : List Point} {m : Bytes}
    (hgood : ∀ z ∈ hist ++ l', ¬ Bad (Tables.of k r d) z)
    {c' : Chain (DutyQ B W)} {h' : Host} {g : Option (Grant G)} {rr : Report}
    (hchain : Chain.step (pq.run (Tables.of k r d)) ({ duty := dutyOf dd place need } : Chain (DutyQ B W))
      (q.party.host.enter ⟨u, f, w.disk h, c⟩) none = .ok (.waiting (some m), c', h'))
    (hduty : c'.duty = dutyOf dd place need) (hh' : h'.sound = true) (hN : StartNeeds k (Tables.of k r d) t.held j dd g rr)
    (hd' : d' = { afterStart t.held j dd g rr with seen := d'.seen }) (hgrow : Grows t.below b'.os)
    (hct : ChainTied pq k.K (Tables.of k r d) t.st.committees b'.os
      (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links) c')
    (hcb : CoreBare b'.os) (hapt : Apart b'.os)
    (hw : w.Passes k N h (liveCall new dd)) (hjh : k.host j = h) (hwaves : q.party.phases (q.party.started + 1) = none)
    (hr64 : q.party.started + 1 < 2 ^ 64)
    (hxk : x.kind ≠ 5) (hjC : j ∉ G.corrupt)
    {parts0 : List Bytes} {task0 : MoulinMajority.Task G} {keys0 : Party G → ℕ}
    (hT : testsOf (Tables.of k r d) t.wires j dd = some (parts0, task0, keys0)) (hokT : task0.Ok)
    (hnewj : new = true → j ∈ task0.receivers)
    (hopen : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      (∃ l, b'.os.1.1.links[t.below.1.1.links.length]? = some l ∧ l.task = task) ∧
      b'.os.1.2.2.1.runs = t.below.1.2.2.1.runs ++ [firstRun task j] ∧
      (∃ L, b'.os.2.2.2 = t.below.2.2.2 ++ L ∧ L.length = ((openTargets task j).filter (· ∉ G.corrupt)).length) ∧
      b'.os.2.1.pk = t.below.2.1.pk)
    (hT1 : T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j) (hfh : h'.files = (q.party.host.enter ⟨u, f, w.disk h, c⟩).files)
    (hek : h'.ek (Tables.of k r d) = (q.party.host.enter ⟨u, f, w.disk h, c⟩).ek (Tables.of k r d))
    (hsh' : h'.seed = (q.party.host.enter ⟨u, f, w.disk h, c⟩).seed ∧ h'.hedge = (q.party.host.enter ⟨u, f, w.disk h, c⟩).hedge)
    (htakes : (admittedQ q ⟨u, f, w.disk h, c⟩ tk new c' h').Takes (Tables.of k r d)) :
    Tied k N fin out last (Tables.of k r d) pq (n + 1) (hist ++ l')
      (w.take h (liveCall new dd) (.ok (.started (some (q.number, q.party.started + 1)) (emptyNone m),
        admittedQ q ⟨u, f, w.disk h, c⟩ tk new c' h'))).2
      ((St.count k h new dd (.started (some (p.number, p.started + 1)) (leaving m))
          { (t.st.put h { p with calls := p.calls + 1 }).put h
              (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links) with links := t.st.links + 1 },
        d', unfeed b') : Beside k N fin out last) := by
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hnum : q.number = p.number := hpt.number
  have hsta : q.party.started = p.started := hpt.started
  have hzq : (.started (some (q.number, q.party.started + 1)) (emptyNone m) : Shown) =
      .started (some (p.number, p.started + 1)) (leaving m) := by rw [hnum, hsta]; rfl
  rw [hzq]
  have hf'' : (admittedQ q ⟨u, f, w.disk h, c⟩ tk new c' h').party.host.files = w.disk h := by
    rw [admittedQ_host, hfh]; simp [Host.enter]
  rw [take_keep w h _ _ _ hf'' (ht.fit h)]
  obtain ⟨v0, kind0, K0, roster0, sts0, nm0, more0, hdec, -⟩ := id hN
  have hdd : d'.disk = t.held.disk := by rw [hd']; simp only [afterStart, hdec]
  have hdp : d'.pk = t.held.pk := by rw [hd']; simp only [afterStart, hdec]
  have hdr : d'.committees = t.held.committees := by rw [hd']; simp only [afterStart, hdec]
  have hdap : d'.approved = t.held.approved := by rw [hd']; simp only [afterStart, hdec]
  have hdop : d'.opened = t.held.opened := by rw [hd']; simp only [afterStart, hdec]
  have hdvo : d'.vouched = t.held.vouched := by rw [hd']; simp only [afterStart, hdec]
  have hdg : d'.grants = g.elim t.held.grants t.held.grants.erase := by rw [hd']; simp only [afterStart, hdec]
  have hds : d'.spent = g.toList.map (j, ·) ++ t.held.spent := by rw [hd']; simp only [afterStart, hdec]
  have hdt : ∃ τ : Trace G, d'.traces = t.held.traces ++ [τ] := by
    rw [hd']; simp only [afterStart, hdec]; exact ⟨_, rfl⟩
  have hsub : ∀ g0 ∈ d'.grants, g0 ∈ t.held.grants := by
    intro g0 hg0
    rw [hdg] at hg0
    cases g with
    | none => simpa using hg0
    | some g1 => exact List.mem_of_mem_erase (by simpa using hg0)
  have hh : ∀ z ∈ hist, z ∈ hist ++ l' := fun z hz => List.mem_append_left _ hz
  have hgseed : b'.os.2.2.1 = t.below.2.2.1 := hgrow.seeds
  have hgh : ∀ g1, g = some g1 → g1 ∈ t.held.grants ∧ g1.host = h := by
    intro g1 hg1
    obtain ⟨v1, kind1, K1, roster1, sts1, nm1, more1, hdec1, hgdef, -⟩ := id hN
    rw [hgdef] at hg1
    by_cases hk2 : kind1 = 2 ∨ kind1 = 4
    · rw [if_pos hk2] at hg1; cases hg1
    · rw [if_neg hk2] at hg1
      have hm := List.mem_of_find?_eq_some hg1
      have hp1 := List.find?_some hg1
      simp only [decide_eq_true_eq] at hp1
      exact ⟨hm, hp1.1.trans hjh⟩
  have hstate : ∀ (s0 : St G) (d0 : Hosts G), Beside.state ((s0, d0, unfeed b') : Beside k N fin out last) = t.state :=
    fun _ _ => hgrow.late
  obtain ⟨τ, hτ⟩ := hdt
  refine ⟨?pk, ?rosters, ?procs, ?ready, ?disks, ?made, ?broke, ?count, ?ledger, ?stored, ?wire, ?titles, ?grantFacts, ?recPairs, ?recShare, ?keysSeen, ?joinSeen, ?rosterKeys, ?noClash, ?caps, ?fit, ?reports, ?named, ?numbered, ?hosted, ?honestSeats, ?wired, ?startsHeld, ?takes, ?grantBytes, ?approvalBytes, ?started, ?approvals, ?good, ?below, ?coreBare, ?apart, ?linksOnce, ?readyOnce, ?readyWaves, ?runsIn, ?ringSeeds, ?bounded, ?wroteFresh, ?homes⟩
  case pk =>
    exact ⟨ht.pk.1, hdp.trans ht.pk.2.1, ht.pk.2.2⟩
  case rosters =>
    exact ht.committees.congr rfl hdr hh
  case procs =>
    intro h2
    have hps : ∀ h3, (Beside.st ((St.count k h new dd (.started (some (p.number, p.started + 1)) (leaving m))
        { (t.st.put h { p with calls := p.calls + 1 }).put h
            (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links) with links := t.st.links + 1 },
        d', unfeed b') : Beside k N fin out last)).procs h3 =
        update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links)) h3 := by
      intro h3; simp only [Beside.st, St.count, St.put, Function.update_idem]
    have hlen : t.held.traces.length = t.below.1.1.links.length := ht.wire.traces.trans ht.wire.links.symm
    by_cases e : h2 = h
    · subst e
      refine ⟨by rw [hps, update_self]; simp, fun q₁ p₁ h1 h2p => ?_⟩
      rw [hps, update_self, Option.some.injEq] at h2p
      simp only [update_self] at h1
      obtain rfl := Option.some_inj.mp h1
      subst h2p
      refine ⟨?_, by simp only [update_self]; rw [hcalls, startedProc_calls], ?_, ?_, hf''⟩
      · refine procTied_started hpt hgrow ht.runsIn (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links) c'
          (startedProc_runs _ _ _ _ _ _) (startedProc_started _ _ _ _ _ _) (startedProc_number _ _ _ _ _ _)
          (startedProc_calls _ _ _ _ _ _) ht.wire.links.symm rfl rfl rfl (admittedQ_waiting _ _ _ _ _ _)
          (admittedQ_started _ _ _ _ _ _) (admittedQ_number _ _ _ _ _ _) (admittedQ_calls _ _ _ _ _ _)
          (admittedQ_ready _ _ _ _ _ _) (by rw [admittedQ_host]; exact hh') hct rfl
          (fun e0 he0 => by show e0.2.c < t.wires.links.length; rw [ht.wire.links]; exact (ht.linksOnce.1 h2 p hp).1 e0 he0) ?_ τ hτ hlen ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact hpt.owners
        · exact startSpend_traceOf k N fin out last pq r d n hist w t ht h2 q p hq hp new dd ⟨u, f, w.disk h2, c⟩ rfl htk hadm hx hj happ hjh hN hT1 d' hd' τ hτ (fun g hg hh hn => (hpt.keyed.2 g hg hh hn).2.2.2) hpt.joinRep
        · exact startSpend_partyTie k N fin out last pq r d n hist w t ht h2 q p hq hp new dd ⟨u, f, w.disk h2, c⟩ rfl htk hadm hx hj happ hjh hN hT1 c' h' hh' hek hfh _ ⟨rfl, rfl, rfl⟩ hdead
        · exact startSpend_grants k N fin out last pq r d n hist w t ht h2 q p hq hp new dd ⟨u, f, w.disk h2, c⟩ rfl htk hadm hx hj happ hjh hN hT1 c' h' d' hd'
        · exact startSpend_keyed k N fin out last pq r d n hist w t ht h2 q p hq hp new dd ⟨u, f, w.disk h2, c⟩ rfl htk hadm hx hj happ hjh hN hT1 d' hd'
        · rw [startedProc_started]; show p.started + 1 ≤ t.st.links + 1; have := hpt.startedLe; omega
        · intro nm y e0 hl0 he0 g0 hg0 hh0 hj0 hn0 hnw0
          obtain ⟨e1, he1, hr1⟩ := startedProc_joining _ _ _ _ _ _ _ he0
          rw [hr1]; exact hpt.joinRep nm y e1 hl0 he1 g0 (hsub g0 hg0) hh0 hj0 hn0 hnw0
        · simp only [admittedQ_host]
          refine ⟨?_, ?_⟩
          · rw [hsh'.1]; show _ = b'.os.2.2.1 h2; rw [hgseed]; simpa [Host.enter] using hpt.seeded.1
          · rw [hsh'.2, startedProc_hedge]; simpa [Host.enter] using hpt.seeded.2
      · exact (admittedQ_keyGens q _ tk new c' h').1.trans (Nat.le_succ_of_le hkg1)
      · exact (admittedQ_keyGens q _ tk new c' h').2.trans (Nat.le_succ_of_le hkg2)
    · refine ⟨?_, fun q₁ p₁ h1 h2p => ?_⟩
      · rw [hps, update_of_ne e]; simp only [update_of_ne e]; exact (ht.procs h2).1
      · rw [hps, update_of_ne e] at h2p
        simp only [update_of_ne e] at h1
        obtain ⟨a, b, c0, d0, f0⟩ := (ht.procs h2).2 q₁ p₁ h1 h2p
        refine ⟨?_, by simp only [update_of_ne e]; exact b, by omega, by omega, f0⟩
        have hgr2 : d'.grants.filter (·.host = h2) = t.held.grants.filter (·.host = h2) := by
          rw [hdg]
          cases hgc : g with
          | none => rfl
          | some g1 =>
            obtain ⟨-, hg1⟩ := hgh g1 hgc
            simp only [Option.elim]
            exact filter_erase_not _ _ _ (by simp [hg1, Ne.symm e])
        exact procTied_other (procTied_congr a ⟨rfl, rfl, rfl⟩ (Nat.le_succ _)) hgrow ht.runsIn hgr2 τ hτ hlen
          (fun e0 he0 => by show e0.2.c < t.wires.links.length; rw [ht.wire.links]; exact (ht.linksOnce.1 h2 p₁ h2p).1 e0 he0) hgseed
  case ready =>
    intro h2 q₁ p₁ h1 h2p
    have hp2 : update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links)) h2 = some p₁ := by
      simpa only [Beside.st, St.count, St.put, Function.update_idem] using h2p
    have hcl : ∀ p3, t.st.procs h2 = some p3 → ∀ b rd, p3.ready.lookup b = some rd → rd.c < t.held.traces.length := by
      intro p3 hp3 b rd hb; rw [ht.wire.traces]; exact (ht.linksOnce.1 h2 p3 hp3).2 b rd hb
    by_cases e : h2 = h
    · subst e
      simp only [update_self] at h1; obtain rfl := Option.some_inj.mp h1
      simp only [update_self, Option.some.injEq] at hp2; subst hp2
      exact readyTied_start (ht.ready h2 q p hq hp) hgrow ht.runsIn τ hτ (hcl p hp) (startedProc_ready _ _ _ _ _ _)
        (by rw [startedProc_dead]) (admittedQ_ready _ _ _ _ _ _)
    · simp only [update_of_ne e] at h1 hp2
      exact readyTied_start (ht.ready h2 q₁ p₁ h1 hp2) hgrow ht.runsIn τ hτ (hcl p₁ hp2) rfl rfl rfl
  case disks =>
    exact fun h' => (ht.disks h').congr rfl rfl rfl hdd
  case made => exact ht.made
  case broke => exact ht.broke
  case count =>
    refine ⟨?_, ?_, ?_⟩
    · show d'.traces.length ≤ 2 * (n + 1); rw [hτ, List.length_append]; have := ht.count.1; simp; omega
    · show t.st.links + 1 ≤ 2 * (n + 1); have := ht.count.2.1; omega
    · rw [hstate]; have := ht.count.2.2; omega
  case ledger =>
    rw [hstate]
    refine ledgerTied_started k ht.ledger h
      ⟨h, (w.started h).1, (w.started h).2, liveCall new dd, .started (some (p.number, p.started + 1)) (leaving m), w.disk h⟩
      new dd (p.number, p.started + 1) (leaving m) _ rfl rfl rfl rfl rfl hdec (by rw [hq]; exact Option.some_ne_none _) _ rfl rfl rfl rfl ?_ rfl rfl ?_
      hdop hdvo hdd hdr g j hjh hdg hds ?_ ?_ ?_ ?_
    · intro h2 hh2
      by_cases e : h2 = h
      · subst e; rw [hq]; exact Option.some_ne_none _
      · simpa [update_of_ne e] using hh2
    · intro h2 p2 hp2
      have hp2' : update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links)) h2 = some p2 := by
        simpa only [Beside.st, St.count, St.put, Function.update_idem] using hp2
      by_cases e : h2 = h
      · subst e
        simp only [update_self, Option.some.injEq] at hp2'; subst hp2'
        exact ⟨p, hp, startedProc_approved _ _ _ _ _ _, startedProc_ready _ _ _ _ _ _, startedProc_number _ _ _ _ _ _⟩
      · simp only [update_of_ne e] at hp2'; exact ⟨p2, hp2', rfl, rfl, rfl⟩
    · exact admit_spend k N fin out last pq r d n hist w t ht h q p hq hp new dd ⟨u, f, w.disk h, c⟩ rfl hw htk hadm hx hj hN hdec hjh
    · intro g1 hgc hn
      obtain ⟨hm1, hh1⟩ := hgh g1 hgc
      exact (hpt.keyed.2 g1 hm1 hh1 hn).1
    · intro a y' hwr e0
      have := ht.wroteFresh h q a _ y' hq hwr rfl
      rw [e0, hsta] at this; simp at this
    · intro p0 hp0 b rd hb e0
      rw [hp] at hp0; obtain rfl := Option.some_inj.mp hp0
      have hrq := (ht.ready h q p hq hp).2 b rd hdead hb
      have := (ht.bounded h q hq).2.2.2 b hrq
      unfold PartyQ.InRange at this
      simp only [Prod.mk.injEq] at e0
      rw [hsta] at this; omega
  case stored => exact { ht.stored with }
  case wire =>
    exact ⟨hgrow.committees.trans ht.wire.committees, by show b'.os.1.1.links.length = t.st.links + 1; rw [hgrow.links]; exact congrArg (· + 1) ht.wire.links,
      by show d'.traces.length = t.st.links + 1; rw [hτ, List.length_append, ht.wire.traces]; rfl,
      by show ∀ e ∈ t.st.stored, ∃ y ∈ b'.os.1.1.stored, _; rw [hgrow.recs]; exact ht.wire.recs,
      by show ∀ y ∈ b'.os.1.1.stored, ∃ e ∈ t.st.stored, _; rw [hgrow.recs]; exact ht.wire.recsOf⟩
  case titles => exact fun g0 hg0 => ht.titles g0 (hsub g0 hg0)
  case grantFacts => show GrantFacts k t.st.committees d'.grants d'.disk; rw [hdd]; exact ht.grantFacts.mono fun g0 hg0 _ => hsub g0 hg0
  case rosterKeys => exact ht.committeeKeys
  case noClash => exact ht.noClash
  case caps =>
    exact St.count_caps k w _ (lists_iff ht.committees) ht.caps.1 ht.caps.2.1 ht.caps.2.2 h new dd
      (.started (some (p.number, p.started + 1)) (leaving m))
      ⟨h, (w.started h).1, (w.started h).2, liveCall new dd, .started (some (p.number, p.started + 1)) (leaving m), w.disk h⟩ rfl rfl
  case fit => exact ht.fit
  case reports =>
    refine ht.reports.mono (fun y hy => ?_) (fun x hx => ?_) (fun y hy => by change y ∈ d'.disk; rw [hdd]; exact hy) (fun e he => ?_)
    · change y ∈ b'.os.1.1.stored; rw [hgrow.recs]; exact hy
    · change x ∈ b'.os.1.2.2.2.reports; rw [hgrow.late]; exact hx
    · rcases List.mem_cons.1 he with rfl | he
      · right; intro rb hb; cases hb
      · left; exact he
  case numbered =>
    refine ⟨fun e he => ?_, fun h' hh' => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ht.numbered.2 h (by rw [hq]; exact Option.some_ne_none _)
      · exact ht.numbered.1 e he
    · by_cases e : h' = h
      · subst e; exact ht.numbered.2 h' (by rw [hq]; exact Option.some_ne_none _)
      · exact ht.numbered.2 h' (by simpa [update_of_ne e] using hh')
  case hosted =>
    intro h2 p2 hp2
    simp only [Beside.st, St.count, St.put, Function.update_idem] at hp2
    by_cases e : h2 = h
    · subst e
      simp only [update_self, Option.some.injEq] at hp2
      subst hp2
      refine ⟨fun e0 he0 => ?_, fun b rd hb => (ht.hosted h2 p hp).2 b rd (by rwa [startedProc_ready] at hb)⟩
      rw [startedProc_runs] at he0
      rcases List.mem_cons.1 he0 with rfl | he0
      · exact hjh
      · exact (ht.hosted h2 p hp).1 e0 he0
    · simp only [update_of_ne e] at hp2
      exact ht.hosted h2 p2 hp2
  case honestSeats =>
    intro h2 p2 hp2
    have hp2' : update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links)) h2 = some p2 := by
      simpa only [Beside.st, St.count, St.put, Function.update_idem] using hp2
    by_cases e : h2 = h
    · subst e
      simp only [update_self, Option.some.injEq] at hp2'; subst hp2'
      refine ⟨fun e0 he0 => ?_, fun b rd hb => (ht.honestParties h2 p hp).2 b rd (by rwa [startedProc_ready] at hb)⟩
      rw [startedProc_runs] at he0
      rcases List.mem_cons.1 he0 with rfl | he0
      · exact hjC
      · exact (ht.honestParties h2 p hp).1 e0 he0
    · simp only [update_of_ne e] at hp2'; exact ht.honestParties h2 p2 hp2'
  case below =>
    obtain ⟨-, hruns, hringL, hpkS⟩ := hopen _ _ _ hT
    rw [hstate]
    refine below_started ht.below hgrow hG hokT hruns hringL hpkS rfl ?_ ?_ ?_ ?_ ?_
    · intro hL
      obtain ⟨c0, c2⟩ := start_leads k N fin out last pq r d n hist w t ht h new dd hT hokT hjh hnewj hL
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · obtain ⟨hn, hk1, hle⟩ := c0 hc
        show t.st.keysLed + 1 ≤ t.st.keysLed + _
        rw [if_pos ⟨hn, hk1, hle⟩]
      · obtain ⟨hn, hk1, hle⟩ := c2 hc
        show t.st.resharingsLed + 1 ≤ t.st.resharingsLed + _
        rw [if_pos ⟨hn, hk1, hle⟩]
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · show t.st.keygen + _ = t.st.keygen + 1 ∨ t.st.keygen + _ = t.st.keygen ∧ _
      by_cases hkd : taskKind dd = [1] ∨ taskKind dd = [3]
      · left; rw [if_pos hkd]
      · right; refine ⟨by rw [if_neg hkd]; rfl, ?_⟩
        obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec0, -, -, hcase⟩ := testsOf_some hT
        have htk0 : taskKind dd = [kd] := by simp [taskKind, hdec0]
        rw [htk0] at hkd
        rcases hcase with ⟨hk1, -⟩ | ⟨y, x0, hk2, -, -, -, -, htask, -⟩ | ⟨_, _, _, _, -, -, -, -, -, -, htask, -⟩ |
          ⟨-, -, -, -, hk3, -⟩
        · exfalso; apply hkd; left; congr 1; exact Fin.ext hk1
        · exact ⟨_, _, _, htask⟩
        · exact ⟨_, _, _, htask⟩
        · exfalso; apply hkd; right; congr 1; exact Fin.ext hk3
    · show 256 * (t.st.keygen + _) ≤ k.m
      by_cases hkd : taskKind dd = [1] ∨ taskKind dd = [3]
      · rw [if_pos hkd]
        have hcap := hw.2.2.2.2.2.2.2 dd (by cases new <;> simp [liveCall])
        have := hcap.1 hkd
        rw [ht.caps.1]; exact this
      · rw [if_neg hkd, Nat.add_zero]; exact ht.below.ring.2
  case wired => exact ⟨hgrow.pk.trans ht.wired.1, hgrow.barred.trans ht.wired.2⟩
  case startsHeld =>
    intro e he d0 hc
    rcases List.mem_cons.1 he with rfl | he
    · have hAd := hw.2.2.2.2.2.1
      cases new
      · simp only [liveCall, Bool.false_eq_true, if_false, Public.start.injEq] at hc
        subst hc
        obtain ⟨p0, hp0, hr0⟩ := hAd
        exact ⟨p0, hp0, by tauto⟩
      · simp only [liveCall, if_true] at hc; cases hc
    · exact ht.startsHeld e he d0 hc
  case takes =>
    intro h' q₁ hq₁
    by_cases e : h' = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁; exact htakes
    · simp only [update_of_ne e] at hq₁; exact ht.takes h' q₁ hq₁
  case grantBytes => exact fun g0 hg0 hn => (ht.grantBytes g0 (hsub g0 hg0) hn).mono hh
  case approvalBytes =>
    intro h2 q₁ hq₁
    by_cases e : h2 = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
      rcases admittedQ_approvals q ⟨u, f, w.disk h2, c⟩ tk new c' h' with e1 | e1 <;> rw [e1]
      · exact (ht.approvalBytes h2 q hq).mono hh
      · exact approvalBytes_spendQ ((ht.approvalBytes h2 q hq).mono hh) tk new
    · simp only [update_of_ne e] at hq₁; exact (ht.approvalBytes h2 q₁ hq₁).mono hh
  case started =>
    intro h2 q₁ hq₁
    by_cases e : h2 = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
      rw [admittedQ_committee]; exact ht.started h2 q hq
    · simp only [update_of_ne e] at hq₁; exact ht.started h2 q₁ hq₁
  case approvals =>
    intro h2 q₁ p₁ h1 h2p
    have hp2 : update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links)) h2 = some p₁ := by
      simpa only [Beside.st, St.count, St.put, Function.update_idem] using h2p
    by_cases e : h2 = h
    · subst e
      simp only [update_self] at h1; obtain rfl := Option.some_inj.mp h1
      simp only [update_self, Option.some.injEq] at hp2; subst hp2
      have hA := ht.approvals h2 q p hq hp
      have hfr : ∀ e0 ∈ p.runs, e0.1 ≤ p.started := hpt.fresh
      have hkind : (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links).kind ≠ 5 := by
        simp only [startedRun]; split_ifs <;> omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [startedProc_approved, admittedQ_messages, admittedQ_memmessages, admittedQ_phases, admittedQ_waiting,
          startedProc_runs, startedProc_calls]
      · exact hA.names
      · exact hA.pairs
      · exact hA.held
      · exact hA.party
      · intro nm m0; show _ ↔ (h2, nm, m0) ∈ d'.approved; rw [hdap]; exact hA.duty nm m0
      · exact fun x0 hx0 => hh _ (hA.seen x0 hx0)
      · exact hA.inj
      · intro r0 a0 hw0 hwt
        by_cases er : r0 = q.party.started + 1
        · subst er; rw [hwaves] at hw0; cases hw0
        · rw [Function.update_of_ne er] at hwt
          obtain ⟨e0, he0, h3⟩ := hA.phases r0 a0 hw0 hwt
          exact ⟨e0, List.mem_cons_of_mem _ he0, h3⟩
      · exact hA.lens
      · exact hA.size.trans (Nat.le_succ _)
      · intro r0 a0 hw0 hwt e0 he0 her hek
        by_cases er : r0 = q.party.started + 1
        · subst er; rw [hwaves] at hw0; cases hw0
        · rw [Function.update_of_ne er] at hwt
          rcases List.mem_cons.1 he0 with rfl | he0
          · exact absurd hek hkind
          · exact hA.phasesHeld r0 a0 hw0 hwt e0 he0 her hek
      · intro e0 he0 hek hwt
        rcases List.mem_cons.1 he0 with rfl | he0
        · exact absurd hek hkind
        · have hne : e0.1 ≠ q.party.started + 1 := by have := hfr e0 he0; rw [hsta]; omega
          rw [Function.update_of_ne hne] at hwt
          exact hA.runsOnline e0 he0 hek hwt
    · simp only [update_of_ne e] at h1 hp2
      exact (ht.approvals h2 q₁ p₁ h1 hp2).mono hh hdap
  case good => exact hgood
  case recPairs =>
    intro y hy e he hs hc a b rc hd hh hsv i hi hne
    have hy' : y ∈ t.wires.stored := by have e := hgrow.recs; change y ∈ b'.os.1.1.stored at hy; rw [e] at hy; exact hy
    have := ht.recPairs y hy' e he hs hc a b rc hd hh hsv i hi hne
    show b'.os.2.1.pairs.getD _ [] = _ ∧ _ < b'.os.2.1.pairs.length
    rw [hgrow.pairs]; exact this
  case recShare =>
    intro y hy z hz e1 e2 e he hs hc a b rc hd hh hsv
    have hy' : y ∈ t.wires.stored := by have e := hgrow.recs; change y ∈ b'.os.1.1.stored at hy; rw [e] at hy; exact hy
    rw [hstate] at hz
    exact ht.recShare y hy' z hz e1 e2 e he hs hc a b rc hd hh hsv
  case keysSeen => exact fun e he => hh _ (ht.keysSeen e he)
  case joinSeen =>
    intro h2 q₁ hq₁ a e he
    by_cases e0 : h2 = h
    · subst e0; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
      rcases admittedQ_approvals q ⟨u, f, w.disk h2, c⟩ tk new c' h' with e1 | e1 <;> rw [e1] at he
      · obtain ⟨rho, T, k1, k2⟩ := ht.joinSeen h2 q hq a e he; exact ⟨rho, T, k1, hh _ k2⟩
      · obtain ⟨m0, hm0⟩ := spend_new_of he
        obtain ⟨rho, T, k1, k2⟩ := ht.joinSeen h2 q hq a _ hm0; exact ⟨rho, T, k1, hh _ k2⟩
    · simp only [update_of_ne e0] at hq₁
      obtain ⟨rho, T, k1, k2⟩ := ht.joinSeen h2 q₁ hq₁ a e he; exact ⟨rho, T, k1, hh _ k2⟩
  case named =>
    intro h2 q₁ p₁ hq₁ hp₁ e0 he0 hw0
    have hp₁' : update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links)) h2 = some p₁ := by
      simpa only [Beside.st, St.count, St.put, Function.update_idem] using hp₁
    have hcl : ∀ p3, t.st.procs h2 = some p3 → ∀ e1 ∈ p3.runs, e1.2.c < t.below.1.1.links.length := by
      intro p3 hp3 e1 he1; show e1.2.c < t.wires.links.length; rw [ht.wire.links]; exact (ht.linksOnce.1 h2 p3 hp3).1 e1 he1
    have hdd' : d'.disk = t.held.disk := hdd
    by_cases e : h2 = h
    · subst e
      simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
      simp only [update_self, Option.some.injEq] at hp₁'; subst hp₁'
      rw [startedProc_runs] at he0
      rcases List.mem_cons.1 he0 with rfl | he0
      · refine runNamed_new rfl (fun hk1 => ?_) (fun hk4 l hl => ?_)
        · cases new
          · rfl
          · exact absurd hk1 (by simp [startedRun])
        · cases new
          · exfalso; simp only [startedRun, Bool.false_eq_true, if_false] at hk4
            split_ifs at hk4 <;> omega
          · have hx3 : x.kind = 3 := by
              have hxe := readTask_of_taskIn htk; rw [hx] at hxe; obtain rfl := Option.some_inj.1 hxe
              rcases admit_kinds htk hadm with ⟨-, hn', -⟩ | ⟨-, hn', -⟩ | ⟨-, hn', -⟩ | ⟨hk, -⟩
              · exact absurd hn' (by decide)
              · exact absurd hn' (by decide)
              · exact absurd hn' (by decide)
              · exact hk
            obtain ⟨hlink, -, -, -⟩ := hopen _ _ _ hT
            have hc : t.st.links = t.below.1.1.links.length := ht.wire.links.symm
            have hl' : b'.os.1.1.links[t.below.1.1.links.length]? = some l := by rw [← hc]; exact hl
            obtain ⟨S, key, ρ, hS, y, hy, hy1, hy2⟩ := newLink_reshare hgrow hT hlink hx hx3 l hl'
            exact ⟨S, key, ρ, hS, y, hy, hy1, hy2⟩
      · have hne : e0.1 ≠ q.party.started + 1 := by have := hpt.fresh e0 he0; rw [hsta]; omega
        rw [admittedQ_waiting, Function.update_of_ne hne] at hw0
        exact runNamed_grows hgrow hdd' (hcl p hp e0 he0) (ht.named h2 q p hq hp e0 he0 hw0)
    · simp only [update_of_ne e] at hq₁ hp₁'
      exact runNamed_grows hgrow hdd' (hcl p₁ hp₁' e0 he0) (ht.named h2 q₁ p₁ hq₁ hp₁' e0 he0 hw0)
  case readyOnce =>
    intro h2 p2 h3 p3 b rd b' rd' hp2 hp3 hb hb' hc
    have hps2 : ∀ h4 p4, update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links)) h4 = some p4 →
        ∃ p5, t.st.procs h4 = some p5 ∧ p4.ready = p5.ready := by
      intro h4 p4 hp4
      by_cases e : h4 = h
      · subst e; simp only [update_self, Option.some.injEq] at hp4; subst hp4; exact ⟨p, hp, startedProc_ready _ _ _ _ _ _⟩
      · simp only [update_of_ne e] at hp4; exact ⟨p4, hp4, rfl⟩
    simp only [Beside.st, St.count, St.put, Function.update_idem] at hp2 hp3
    obtain ⟨p5, hp5, e5⟩ := hps2 h2 p2 hp2
    obtain ⟨p6, hp6, e6⟩ := hps2 h3 p3 hp3
    rw [e5] at hb; rw [e6] at hb'
    exact ht.readyOnce h2 p5 h3 p6 b rd b' rd' hp5 hp6 hb hb' hc
  case readyWaves =>
    intro h2 p2 b rd hp2 hb l e a pool hl he ha hk
    have hp2' : update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links)) h2 = some p2 := by
      simpa only [Beside.st, St.count, St.put, Function.update_idem] using hp2
    obtain ⟨p0, hp0, hr0, hn0⟩ : ∃ p0, t.st.procs h2 = some p0 ∧ p2.ready = p0.ready ∧ p2.number = p0.number := by
      by_cases e2 : h2 = h
      · subst e2; simp only [update_self, Option.some.injEq] at hp2'; subst hp2'
        exact ⟨p, hp, startedProc_ready _ _ _ _ _ _, startedProc_number _ _ _ _ _ _⟩
      · simp only [update_of_ne e2] at hp2'; exact ⟨p2, hp2', rfl, rfl⟩
    rw [hr0] at hb
    have hc : rd.c < t.below.1.1.links.length := by
      show rd.c < t.wires.links.length; rw [ht.wire.links]; exact (ht.linksOnce.1 h2 p0 hp0).2 b rd hb
    have hl0 := links_back hgrow hc hl
    have ha0 : t.below.1.2.2.2.runs[e]? = some a := by rw [← hgrow.late]; exact ha
    obtain ⟨⟨d0, hr, hs, a', rec, hrec, e3, e5, z0, hz0, hkz⟩, hn, hL⟩ := ht.readyPhases h2 p0 b rd hp0 hb l e a pool hl0 he ha0 hk
    refine ⟨⟨d0, ?_, hs, a', rec, hrec, e3, e5, z0, ?_, hkz⟩, hn, hL⟩
    · rw [ledger_cons w _ _ rfl, hn0]; exact step_runs_mono _ _ _ hr
    · rw [hstate]; exact hz0
  case ringSeeds => exact hgseed.trans ht.ringSeeds
  case bounded =>
    intro h2 q₁ hq₁
    by_cases e : h2 = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
      exact bounded_admittedQ q _ tk new c' h' (ht.bounded h2 q hq) hr64
    · simp only [update_of_ne e] at hq₁; exact ht.bounded h2 q₁ hq₁
  case wroteFresh =>
    intro h2 q₁ a P y hq₁ hwr hP
    rw [ledger_cons w _ _ rfl, step_wrote _ _ (by show w.ledger.disks h = w.disk h; rw [ht.ledger.disks])] at hwr
    by_cases e : h2 = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
      rw [admittedQ_started]; exact Nat.le_succ_of_le (ht.wroteFresh h2 q a P y hq hwr hP)
    · simp only [update_of_ne e] at hq₁; exact ht.wroteFresh h2 q₁ a P y hq₁ hwr hP
  case homes =>
    intro h2 p2 hp2 e0 he0 hk0
    have hp2' : update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links)) h2 = some p2 := by
      simpa only [Beside.st, St.count, St.put, Function.update_idem] using hp2
    by_cases e : h2 = h
    · subst e
      simp only [update_self, Option.some.injEq] at hp2'; subst hp2'
      rw [startedProc_runs] at he0
      rcases List.mem_cons.1 he0 with rfl | he0
      · have fits := (taskIn_eq_some.1 htk).1
        have hxe := readTask_of_taskIn htk
        rw [hx] at hxe; obtain rfl := Option.some_inj.1 hxe
        simp only [startedRun, RunOf.storedUnder] at hk0 ⊢
        cases new
        · simp only [Bool.false_eq_true, if_false] at hk0 ⊢
          rcases hk0 with hk0 | hk0
          · rw [if_pos hk0]; exact fits.committee
          · exfalso; split_ifs at hk0 <;> omega
        · simp only [if_true, show ¬ (4 = 1) from by decide, if_false]
          rcases fits.kind with ⟨h1, -, hn, -⟩ | ⟨h1, -, hn, -⟩ | ⟨h1, -, hn, -⟩ | ⟨h1, -⟩
          · exfalso
            rcases admit_kinds htk hadm with ⟨-, hn', -⟩ | ⟨-, hn', -⟩ | ⟨-, hn', -⟩ | ⟨hk, -⟩
            · exact absurd hn' (by decide)
            · exact absurd hn' (by decide)
            · exact absurd hn' (by decide)
            · rw [h1] at hk; exact absurd hk (by decide)
          · exfalso
            rcases admit_kinds htk hadm with ⟨-, hn', -⟩ | ⟨-, hn', -⟩ | ⟨-, hn', -⟩ | ⟨hk, -⟩
            · exact absurd hn' (by decide)
            · exact absurd hn' (by decide)
            · exact absurd hn' (by decide)
            · rw [h1] at hk; exact absurd hk (by decide)
          · rw [h1, if_pos (by decide)]
            obtain ⟨nw, hnw⟩ := Option.isSome_iff_exists.1 hn
            rw [hnw]; exact fits.long nw (by simp [hnw])
          · exfalso
            rcases admit_kinds htk hadm with ⟨-, hn', -⟩ | ⟨-, hn', -⟩ | ⟨-, hn', -⟩ | ⟨hk, -⟩
            · exact absurd hn' (by decide)
            · exact absurd hn' (by decide)
            · exact absurd hn' (by decide)
            · rw [h1] at hk; exact absurd hk (by decide)
      · exact ht.homes h2 p hp e0 he0 hk0
    · simp only [update_of_ne e] at hp2'; exact ht.homes h2 p2 hp2' e0 he0 hk0
  case coreBare => exact hcb
  case apart => exact hapt
  case linksOnce =>
    have hps : ∀ h2, (Beside.st ((St.count k h new dd (.started (some (p.number, p.started + 1)) (leaving m))
        { (t.st.put h { p with calls := p.calls + 1 }).put h
            (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links) with links := t.st.links + 1 },
        d', unfeed b') : Beside k N fin out last)).procs h2 =
        update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links)) h2 := by
      intro h2; simp only [Beside.st, St.count, St.put, Function.update_idem]
    have hlk : (Beside.st ((St.count k h new dd (.started (some (p.number, p.started + 1)) (leaving m))
        { (t.st.put h { p with calls := p.calls + 1 }).put h
            (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links) with links := t.st.links + 1 },
        d', unfeed b') : Beside k N fin out last)).links = t.st.links + 1 := by
      simp only [Beside.st, St.count]
    have hrun : ∀ h2 p2 (e : ℕ × RunOf G),
        (update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links))) h2 = some p2 →
        e ∈ p2.runs → (h2 = h ∧ e = (p.started + 1, startedRun { p with calls := p.calls + 1 } new x j dd t.st.links)) ∨
          ∃ p3, t.st.procs h2 = some p3 ∧ e ∈ p3.runs := by
      intro h2 p2 e hp2 he
      by_cases e2 : h2 = h
      · subst e2; simp only [update_self, Option.some.injEq] at hp2; subst hp2
        rw [startedProc_runs] at he
        rcases List.mem_cons.1 he with rfl | he
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨p, hp, he⟩
      · simp only [update_of_ne e2] at hp2; exact Or.inr ⟨p2, hp2, he⟩
    have hrdy : ∀ h2 p2 b (rd : ReadyOf G),
        (update t.st.procs h (some (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links))) h2 = some p2 →
        p2.ready.lookup b = some rd → ∃ p3, t.st.procs h2 = some p3 ∧ p3.ready.lookup b = some rd := by
      intro h2 p2 b rd hp2 hb
      by_cases e2 : h2 = h
      · subst e2; simp only [update_self, Option.some.injEq] at hp2; subst hp2
        rw [startedProc_ready] at hb; exact ⟨p, hp, hb⟩
      · simp only [update_of_ne e2] at hp2; exact ⟨p2, hp2, hb⟩
    obtain ⟨L1, L2, L3⟩ := ht.linksOnce
    refine ⟨fun h2 p2 hp2 => ?_, fun h2 p2 h3 p3 hp2 hp3 e he e' he' hc => ?_, fun h2 p2 h3 p3 hp2 hp3 e he b rd hb => ?_⟩
    · rw [hps] at hp2; rw [hlk]
      refine ⟨fun e he => ?_, fun b rd hb => ?_⟩
      · rcases hrun h2 p2 e hp2 he with ⟨-, rfl⟩ | ⟨p3, hp3, he3⟩
        · show t.st.links < t.st.links + 1; omega
        · have := (L1 h2 p3 hp3).1 e he3; omega
      · obtain ⟨p3, hp3, hb3⟩ := hrdy h2 p2 b rd hp2 hb
        have := (L1 h2 p3 hp3).2 b rd hb3; omega
    · rw [hps] at hp2 hp3
      rcases hrun h2 p2 e hp2 he with ⟨e2, rfl⟩ | ⟨q2, hq2, he2⟩ <;>
        rcases hrun h3 p3 e' hp3 he' with ⟨e3, rfl⟩ | ⟨q3, hq3, he3⟩
      · exact ⟨e2.trans e3.symm, rfl⟩
      · have := (L1 h3 q3 hq3).1 e' he3; simp only [startedRun] at hc; omega
      · have := (L1 h2 q2 hq2).1 e he2; simp only [startedRun] at hc; omega
      · exact L2 h2 q2 h3 q3 hq2 hq3 e he2 e' he3 hc
    · rw [hps] at hp2 hp3
      obtain ⟨q3, hq3, hb3⟩ := hrdy h3 p3 b rd hp3 hb
      rcases hrun h2 p2 e hp2 he with ⟨-, rfl⟩ | ⟨q2, hq2, he2⟩
      · have := (L1 h3 q3 hq3).2 b rd hb3; simp only [startedRun]; omega
      · exact L3 h2 q2 h3 q3 hq2 hq3 e he2 b rd hb3
  case runsIn =>
    show RunsIn b'.os
    intro c0 l0 hl0 hn0 j0 hj0
    have hlen := hgrow.links
    by_cases hc : c0 < t.below.1.1.links.length
    · have hl1 : t.below.1.1.links[c0]? = some (t.below.1.1.links[c0]'hc) := List.getElem?_eq_getElem hc
      have e1 := hgrow.linksAt c0 _ hl1
      rw [e1] at hl0; obtain rfl := Option.some_inj.mp hl0
      exact lt_of_lt_of_le (ht.runsIn c0 _ hl1 hn0 j0 hj0) hgrow.names.length_le
    · by_cases hc2 : c0 = t.below.1.1.links.length
      · subst hc2; obtain ⟨l2, hl2, hn2⟩ := hgrow.fresh; rw [hl2] at hl0; obtain rfl := Option.some_inj.mp hl0; omega
      · have hnone : b'.os.1.1.links[c0]? = none := List.getElem?_eq_none (by omega)
        rw [hnone] at hl0; cases hl0
end
end Refine.MoulinMajorityFull
