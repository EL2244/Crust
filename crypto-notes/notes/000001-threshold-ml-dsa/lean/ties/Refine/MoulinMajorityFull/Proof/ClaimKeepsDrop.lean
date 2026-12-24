import Refine.MoulinMajorityFull.Proof.ClaimStep
import Refine.MoulinMajorityFull.Proof.ClaimTie
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.StreamHash
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ)
  (pq : QParts B W)

section
variable {X : Tables}
theorem take_keep' (w : World (partyQ (G := G) pq) X) (h : Party G) (x : Public) (z : Shown) (q' : SignerQ B W)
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

theorem put_put' (s : St G) (h : Party G) (p p' : Proc G) : (s.put h p).put h p' = s.put h p' := by
  simp [St.put, Function.update_idem]

theorem PartyTie.moved' {X : Tables} {D B' : Type} {s : St G} {h : Party G} {p p' : Proc G} {q q' : PartyQ D B' ApprovalsQ}
    (hm : PartyTie X s h p q) (s' : St G) (hs : s'.committees = s.committees ∧ s'.stored = s.stored ∧ s'.pk = s.pk)
    (hr : q'.committee = q.committee ∧ p'.committee = p.committee) (hd : q'.host.sound = q.host.sound ∧ p'.dead = p.dead)
    (he : q'.host.seed = q.host.seed) (hf : q'.host.files = q.host.files) (hk : q'.keyGens = p'.keygens)
    (ha : q'.approvals = q.approvals ∧ p'.resharing = p.resharing ∧ p'.joining = p.joining) : PartyTie X s' h p' q' := by
  have hby : ∀ y, s'.committeeBy y = s.committeeBy y := fun y => by simp only [St.committeeBy, hs.1]
  have hek : q'.host.ek X = q.host.ek X := by simp only [Host.ek, he]
  have hrec : ∀ y nm, q'.keyShareOf X y nm = q.keyShareOf X y nm := fun y nm => by
    simp only [PartyQ.keyShareOf, PartyQ.partyIn, hf, hek]
  obtain ⟨r1, d1, o1, -, hh, hj, rc, ro, hm1, la⟩ := hm
  refine ⟨hr.1.trans (r1.trans hr.2.symm), by rw [hd.2, d1, hd.1], by rw [hek, o1, hs.2.2], hk, fun nm y l1 l2 => ?_,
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

end

theorem runsTied_drop {pq : QParts B W} {rs : List (ℕ × Bytes × Bytes)} {K : Kem} {X : Tables} {os : OnState G} {p : Proc G} {m : PartyQ (DutyQ B W) B ApprovalsQ} (o : ℕ)
    (hr : RunsTied pq K X rs os p m) : RunsTied pq K X rs os (p.dropOwner o) (m.dropSteps o) := by
  intro c o' f ch hc
  simp only [PartyQ.dropSteps] at hc
  cases e : m.waiting c with
  | none => simp [e] at hc
  | some x =>
    simp only [e] at hc
    split_ifs at hc with hco
    obtain rfl := Option.some_inj.1 hc
    obtain ⟨rr, hrr, e1, e2, e3, e4⟩ := hr c o' f ch e
    refine ⟨rr, ?_, e1, e2, e3, e4⟩
    simp only [Proc.dropOwner, List.mem_filter]
    refine ⟨hrr, ?_⟩
    simp only [not_or] at hco
    simp [e1, e2, hco.1, hco.2]

theorem lookup_drop' {κ ν : Type} [DecidableEq κ] (l : List (κ × ν)) (o b : κ) :
    (drop' l o).lookup b = if b = o then none else l.lookup b := by
  induction l with
  | nil => simp [drop']
  | cons x l ih =>
    obtain ⟨a, v⟩ := x
    simp only [drop'] at ih ⊢
    rw [List.filter_cons]
    by_cases ha : a = o
    · subst ha
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      rw [ih]
      by_cases hb : b = a
      · simp [hb]
      · have hb' : (b == a) = false := by simp [hb]
        simp only [hb, if_false, List.lookup_cons, hb']
    · simp only [ne_eq, ha, not_false_eq_true, decide_true, if_true, List.lookup_cons]
      by_cases hb : b = a
      · subst hb; simp [ha]
      · have hb' : (b == a) = false := by simp [hb]
        simp only [hb', ih]

theorem procTied_enter {pq : QParts B W} {K : Kem} {X : Tables} {s s' : St G} {d : Hosts G} {os : OnState G} {h : Party G} {p : Proc G}
    {q : SignerQ B W} (hpt : ProcTied pq K X s d os h p q) (box : Box) (hbox : box.disk = q.party.host.files)
    (hs : s'.committees = s.committees ∧ s'.stored = s.stored ∧ s'.pk = s.pk) (c' : ℕ) (hc : c' = p.calls + 1 := by omega)
    (hl : s.links ≤ s'.links := by exact le_rfl) :
    ProcTied pq K X s' d os h { p with calls := c' }
      { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 } :=
  ⟨PartyTie.moved' hpt.mem s' hs ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl (by simp [Host.enter, hbox]) hpt.mem.keygens ⟨rfl, rfl, rfl⟩,
    (let ⟨n, hn, hg⟩ := hpt.grants; ⟨n, by show n ≤ c'; omega, hg⟩), hs.1 ▸ hpt.runs, hpt.number, hpt.started, hpt.closed,
    hpt.cleared, hpt.nodup, hpt.fresh, by show q.calls + 1 = c'; rw [hc, hpt.qcalls], hpt.traced, hpt.keyed, hpt.seeded,
    hpt.startedLe.trans hl, hpt.owners, fun e he => (hpt.rounds e he).trans (by show p.calls ≤ c'; omega), hpt.joinRep⟩

theorem World.Passes.calls39 {P : Program G} {g : Tables} {w : World P g} {k : Kit G} {N : ℕ} {h : Party G} {x : Public}
    (hw : w.Passes k N h x) : w.calls h < 2 ^ 39 := hw.2.2.2.2.1

theorem eq_of_fst_nodup {κ ν : Type} {l : List (κ × ν)} (hn : (l.map Prod.fst).Nodup) {a b : κ × ν} (ha : a ∈ l)
    (hb : b ∈ l) (e : a.1 = b.1) : a = b :=
  List.inj_on_of_nodup_map hn ha hb e

theorem procTied_drop {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d : Hosts G} {os : OnState G} {h : Party G} {p : Proc G}
    {q : SignerQ B W} (hpt : ProcTied pq K X s d os h p q) (o : ℕ) :
    ProcTied pq K X s d os h (p.dropOwner o) { q with party := q.party.dropSteps o } := by
  refine ⟨PartyTie.moved' hpt.mem s ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl hpt.mem.keygens ⟨rfl, rfl, rfl⟩,
    hpt.grants, runsTied_drop o hpt.runs, hpt.number, hpt.started, ?_, ?_, ?_, ?_, hpt.qcalls, ?_, hpt.keyed, hpt.seeded,
    hpt.startedLe, fun e he => hpt.owners e (List.mem_filter.1 he).1, fun e he => hpt.rounds e (List.mem_filter.1 he).1, hpt.joinRep⟩
  · intro e he hw
    simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨he, h1, h2⟩ := he
    have back : ∀ c x, (q.party.dropSteps o).waiting c = some x → q.party.waiting c = some x := by
      intro c x hc'
      simp only [PartyQ.dropSteps] at hc'
      cases e2 : q.party.waiting c with
      | none => rw [e2] at hc'; simp at hc'
      | some x' =>
        rw [e2] at hc'; simp only at hc'
        split_ifs at hc' with hx <;> simp_all
    cases hq : q.party.waiting e.1 with
    | none =>
      obtain ⟨hl, hc, hr⟩ := hpt.closed e he hq
      refine ⟨hl, fun c o' f ch hc' => hc c o' f ch (back c _ hc'), ?_⟩
      simp only [PartyQ.dropSteps]
      by_cases hb : e.2.owner = o
      · rw [hb]; simp
      · rw [Function.update_of_ne hb]; exact hr
    | some x =>
      simp only [PartyQ.dropSteps] at hw
      rw [hq] at hw
      simp only at hw
      split_ifs at hw with hx
      rcases hx with hx | hx
      · exact absurd hx h1
      · obtain ⟨rr, hrr, e1, e2, -, -⟩ := hpt.runs e.1 x.1 x.2.1 x.2.2 hq
        have := eq_of_fst_nodup hpt.nodup hrr he e1
        subst this; exact absurd (e2.trans hx) h2
  · intro hs
    obtain ⟨hw, hr⟩ := hpt.cleared hs
    refine ⟨fun c => ?_, fun b => ?_⟩
    · simp only [PartyQ.dropSteps, hw c]
    · simp only [PartyQ.dropSteps]; by_cases hb : b = o
      · subst hb; simp
      · simp [hb, hr b]
  · exact hpt.nodup.sublist (List.Sublist.map _ List.filter_sublist)
  · intro e he
    simp only [Proc.dropOwner, List.mem_filter] at he
    exact hpt.fresh e he.1
  · intro e he hw
    simp only [Proc.dropOwner, List.mem_filter] at he
    refine hpt.traced e he.1 ?_
    simp only [PartyQ.dropSteps] at hw
    cases e2 : q.party.waiting e.1 with
    | none => rw [e2] at hw; simp at hw
    | some x => rfl

theorem procTied_congr {pq : QParts B W} {K : Kem} {X : Tables} {s s' : St G} {d : Hosts G} {os : OnState G} {h : Party G} {p : Proc G}
    {q : SignerQ B W} (hpt : ProcTied pq K X s d os h p q) (hs : s'.committees = s.committees ∧ s'.stored = s.stored ∧ s'.pk = s.pk)
    (hl : s.links ≤ s'.links := by exact le_rfl) :
    ProcTied pq K X s' d os h p q :=
  ⟨PartyTie.moved' hpt.mem s' hs ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl hpt.mem.keygens ⟨rfl, rfl, rfl⟩,
    hpt.grants, hs.1 ▸ hpt.runs, hpt.number, hpt.started, hpt.closed, hpt.cleared, hpt.nodup, hpt.fresh, hpt.qcalls, hpt.traced, hpt.keyed,
    hpt.seeded, hpt.startedLe.trans hl, hpt.owners, hpt.rounds, hpt.joinRep⟩

theorem readyTied_drop {X : Tables} {d : Hosts G} {os : OnState G} {p : Proc G} {q : SignerQ B W}
    (hr : ReadyTied X pq d os p q) (o : ℕ) :
    ReadyTied X pq d os (p.dropOwner o) { q with party := q.party.dropSteps o } := by
  refine ⟨fun b rb hb => ?_, fun b rd hd hb => ?_⟩
  · simp only [PartyQ.dropSteps] at hb
    by_cases e : b = o
    · subst e; simp at hb
    · rw [Function.update_of_ne e] at hb
      obtain ⟨rd, h1, h2⟩ := hr.1 b rb hb
      refine ⟨rd, ?_, h2⟩
      simp only [Proc.dropOwner]; rw [lookup_drop', if_neg e]; exact h1
  · simp only [Proc.dropOwner] at hb
    rw [lookup_drop'] at hb
    by_cases e : b = o
    · simp [e] at hb
    · rw [if_neg e] at hb
      simp only [PartyQ.dropSteps]; rw [Function.update_of_ne e]
      exact hr.2 b rd hd hb

theorem approvedTied_enter {X : Tables} {hist : List Point} {d : Hosts G} {h : Party G} {p : Proc G} {q : SignerQ B W}
    (ha : ApprovedTied X hist d h p q) (box : Box) (c' : ℕ) (hc : p.calls ≤ c' := by omega) :
    ApprovedTied X hist d h { p with calls := c' }
      { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 } :=
  ⟨ha.names, ha.pairs, ha.held, ha.party, ha.duty, ha.seen, ha.inj, ha.phases, ha.lens, ha.size.trans hc, ha.phasesHeld,
    ha.runsOnline⟩

theorem approvedTied_drop {pq : QParts B W} {rs : List (ℕ × Bytes × Bytes)} {K : Kem} {X : Tables} {os : OnState G} {hist : List Point} {d : Hosts G} {h : Party G}
    {p : Proc G} {q : SignerQ B W} (ha : ApprovedTied X hist d h p q) (hr : RunsTied pq K X rs os p q.party)
    (hn : (p.runs.map Prod.fst).Nodup) (o : ℕ) :
    ApprovedTied X hist d h (p.dropOwner o) { q with party := q.party.dropSteps o } := by
  refine ⟨ha.names, ha.pairs, ha.held, ha.party, ha.duty, ha.seen, ha.inj, fun r a hw hs => ?_, ha.lens, ha.size,
    fun r a hw hs e he e1 e2 => ?_, fun e he e1 e2 => ?_⟩
  · simp only [PartyQ.dropSteps] at hs
    cases hq : q.party.waiting r with
    | none => simp [hq] at hs
    | some x =>
      rw [hq] at hs
      simp only at hs
      split_ifs at hs with hx
      · simp at hs
      · simp only [not_or] at hx
        obtain ⟨e, he, e1, e2, e3⟩ := ha.phases r a hw (by simp [hq])
        obtain ⟨rr, hrr, r1, r2, -, -⟩ := hr r x.1 x.2.1 x.2.2 hq
        have := eq_of_fst_nodup hn hrr he (r1.trans e1.symm)
        subst this
        refine ⟨rr, ?_, e1, e2, e3⟩
        simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq]
        exact ⟨hrr, by rw [r1]; exact hx.1, by rw [r2]; exact hx.2⟩
  · have hs' : (q.party.waiting r).isSome := by
      simp only [PartyQ.dropSteps] at hs
      cases hq : q.party.waiting r with
      | none => simp [hq] at hs
      | some x => rfl
    simp only [Proc.dropOwner, List.mem_filter] at he
    exact ha.phasesHeld r a hw hs' e he.1 e1 e2
  · simp only [Proc.dropOwner, List.mem_filter] at he
    refine ha.runsOnline e he.1 e1 ?_
    simp only [PartyQ.dropSteps] at e2
    cases hq : q.party.waiting e.1 with
    | none => rw [hq] at e2; simp at e2
    | some x => rfl

theorem hosted_drop {k : Kit G} {h : Party G} {p : Proc G}
    (hh : (∀ e ∈ p.runs, k.host e.2.party = h) ∧ ∀ b rd, p.ready.lookup b = some rd → k.host rd.party = h) (o : ℕ) :
    (∀ e ∈ (p.dropOwner o).runs, k.host e.2.party = h) ∧ ∀ b rd, (p.dropOwner o).ready.lookup b = some rd → k.host rd.party = h := by
  refine ⟨fun e he => hh.1 e (by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1), fun b rd hb => ?_⟩
  rw [show (p.dropOwner o).ready = drop' p.ready o from rfl, lookup_drop'] at hb
  split_ifs at hb
  exact hh.2 b rd hb
theorem files_same' (L : Ledger G) (e : Logged G) (hd : L.disks e.host = e.disk) : L.files e = L := by
  obtain ⟨ap, gr, ru, sp, op, wa, vo, di, wr⟩ := L
  simp only [Ledger.files] at hd ⊢
  simp only [Ledger.mk.injEq, true_and]
  refine ⟨by rw [← hd]; exact Function.update_eq_self _ _, ?_⟩
  funext h' a
  by_cases e1 : h' = e.host
  · rw [e1, Function.update_self, hd]; cases e.disk a <;> simp
  · simp only [Function.update_of_ne e1]
end Refine.MoulinMajorityFull
