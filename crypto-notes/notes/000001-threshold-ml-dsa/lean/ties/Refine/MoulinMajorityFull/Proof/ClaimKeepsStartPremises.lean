import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStep
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1Admit
open Shared.Gauss Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W}

theorem wire_committees {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) :
    (∀ x ∈ t.wires.committees, x.2.2 = X.hashed "cohort" [x.2.1] ∧ Laid G x.1 x.2.1) ∧
      (∀ x ∈ t.wires.committees, ∀ x' ∈ t.wires.committees, x.2.2 = x'.2.2 → x = x') := by
  rw [ht.wire.committees]
  exact ⟨fun x hx => ⟨ht.committees.hashes x hx, ht.committees.bytes x hx⟩, ht.committees.inj⟩

theorem wire_of_committeeBy {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {y : Bytes} {ρ : ℕ} {b : Bytes}
    (hb : t.st.committeeBy y = some (ρ, b)) : ∃ x ∈ t.wires.committees, x.1 = ρ ∧ x.2.1 = b ∧ x.2.2 = y := by
  unfold St.committeeBy at hb
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  refine ⟨x, ht.wire.committees ▸ List.mem_of_find?_eq_some hx, e1, e2, ?_⟩
  simpa using List.find?_some hx

theorem wire_home {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) : ∃ x ∈ t.wires.committees, x.2.1 = q.party.committee := by
  obtain ⟨ρ, hρ⟩ := ((ht.procs h).2 q p hq hp).1.mem.home
  obtain ⟨x, hx, -, e2, -⟩ := wire_of_committeeBy ht hρ
  exact ⟨x, hx, e2⟩

theorem theOne_spec' {γ : Type} {p : γ → Prop} {a : γ} (h : theOne p = some a) : p a := by
  unfold theOne at h; split at h
  · next e => cases h; exact e.choose_spec
  · cases h

theorem wire_names {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) : ∀ e ∈ t.wires.stored, e.2.1.length = 64 := by
  intro y hy
  obtain ⟨e, he, -, hc, -⟩ := ht.wire.recsOf y hy
  obtain ⟨a, b, ha, hb⟩ := (ht.disks e.host).ofStored e he rfl
  obtain ⟨e', he', hh', -, hho', r, hr, -⟩ := (ht.disks e.host).toStored a b hb
  have ee : e = e' := ht.stored.once e he e' he' hh'.symm (by rw [hho', ha])
  subst ee
  have hs := theOne_spec' hr
  rw [hc, ← hs.2.2.1]
  exact hs.1.called

theorem stored_host {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) : ∀ e ∈ t.st.stored, k.host e.party = e.host := by
  intro e he
  obtain ⟨a, b, ha, hb⟩ := (ht.disks e.host).ofStored e he rfl
  obtain ⟨e', he', hh', hk', hho', -⟩ := (ht.disks e.host).toStored a b hb
  have ee : e = e' := ht.stored.once e he e' he' hh'.symm (by rw [hho', ha])
  subst ee
  exact hk'

theorem stored_unique {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) :
    ∀ e ∈ t.st.stored, ∀ e' ∈ t.st.stored, e.host = e'.host → e.called = e'.called → e = e' := by
  intro e he e' he' hh hc
  obtain ⟨rep, hrep, hr1, hr2, -⟩ := ht.ledger.storedRep e he
  obtain ⟨rep', hrep', hr1', hr2', -⟩ := ht.ledger.storedRep e' he'
  have hk : k.host (e.party, rep).1 = k.host (e'.party, rep').1 := by
    show k.host e.party = k.host e'.party
    rw [stored_host ht e he, stored_host ht e' he', hh]
  have er := ht.grantFacts.names _ hrep _ hrep' hk (by show rep.name = rep'.name; rw [hr2, hr2', hc])
  have : rep = rep' := er
  exact ht.stored.once e he e' he' hh (by rw [← hr1, ← hr1', this])

theorem needOf_keyShare {D B' : Type} {X : Tables} {q : PartyQ D B' ApprovalsQ} {tk : Asked} {new : Bool} {need : NeedQ}
    (hn : q.needOf X tk new = some need) {r : Saved} {b : Bytes} (hr : need = .batch r b ∨ ∃ nr, need = .reshare r b nr) :
    ∃ nm, tk.keyShare = some nm ∧ q.keyShareOf X tk.committee nm = some (r, b) := by
  unfold PartyQ.needOf at hn
  split at hn
  · rcases hr with rfl | ⟨nr, rfl⟩ <;> simp at hn
  · obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 hn
    obtain ⟨nm, hnm, hrec⟩ := Option.bind_eq_some_iff.1 hx
    rcases hr with rfl | ⟨nr, rfl⟩
    · simp only [NeedQ.batch.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨nm, hnm, hrec⟩
    · cases e
  · obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨nm, hnm, hrec⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨nr', -, e'⟩ := Option.map_eq_some_iff.1 e
    rcases hr with rfl | ⟨nr, rfl⟩
    · cases e'
    · simp only [NeedQ.reshare.injEq] at e'
      obtain ⟨rfl, rfl, -⟩ := e'
      exact ⟨nm, hnm, hrec⟩
  · obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 hn
    rcases hr with rfl | ⟨nr, rfl⟩ <;> cases e
  · cases hn

theorem admit_need {D B' : Type} {rd : AdmitReads} {X : Tables} {q : PartyQ D B' ApprovalsQ} {tk : Asked} {new : Bool}
    {place : ℕ} {need : NeedQ} {ok : Bool} (h : q.admit rd X tk new = some (place, need, ok)) : q.needOf X tk new = some need := by
  unfold PartyQ.admit at h
  obtain ⟨need', hn, h1⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x, -, h2⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨pl, -, h3⟩ := Option.bind_eq_some_iff.1 h2
  split_ifs at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  rw [hn, h3.2.1]

theorem any_plain {D B' : Type} {rd : AdmitReads} {X : Tables} {q : PartyQ D B' ApprovalsQ} {dd : Bytes} {tk : Asked} {new : Bool}
    {place : ℕ} {need : NeedQ} (h : q.admitAny rd X dd tk new = some (place, need, true)) (hn : ∀ r b, need ≠ .batch r b) :
    q.admit rd X tk new = some (place, need, true) := by
  unfold PartyQ.admitAny at h
  split_ifs at h
  · obtain ⟨-, _, r, b, -, -, e, -⟩ := admitPacked_iff.1 h
    exact absurd e (hn r b)
  · exact h
theorem any_keyShare {D B' : Type} {rd : AdmitReads} {X : Tables} {q : PartyQ D B' ApprovalsQ} {dd : Bytes} {tk : Asked} {new : Bool}
    {place : ℕ} {need : NeedQ} (h : q.admitAny rd X dd tk new = some (place, need, true)) {r b}
    (hn : need = .batch r b ∨ ∃ nr, need = .reshare r b nr) : ∃ nm, tk.keyShare = some nm ∧ q.keyShareOf X tk.committee nm = some (r, b) := by
  unfold PartyQ.admitAny at h
  split_ifs at h
  · obtain ⟨-, nm, r', b', a, c, rfl, -⟩ := admitPacked_iff.1 h
    rcases hn with ⟨⟨⟩⟩ | ⟨_, ⟨⟩⟩
    exact ⟨nm, a, c⟩
  · exact needOf_keyShare (admit_need h) hn
theorem testsOf_three {X : Tables} {ws : Wires G} {j : Party G} {dd : Bytes} {parts : List Bytes} {task : MoulinMajority.Task G}
    {keys : Party G → ℕ} (hT : testsOf X ws j dd = some (parts, task, keys)) :
    ∃ (sz : Size), ∃ kd kb ros sts nm more ρ, decodeParts dd = some (text "moulin-m-1" :: [kd] :: [kb] :: ros :: sts :: nm :: more) ∧
      parts = text "moulin-m-1" :: [kd] :: [kb] :: ros :: sts :: nm :: more ∧
      (ws.committees.find? (·.2.2 = ros)).map (·.1) = some ρ ∧
      let S := (G.members ρ).filter fun i => sts.tail.contains (.ofNat 256 (G.point i))
      let numbers := (S.sort (· ≤ ·)).map G.point
      let held := ws.stored.find? fun y => y.2.1 = nm ∧ y.2.2.1.committee = ρ ∧ (j ∈ S → y.1 = j)
      (kd.val = 1 ∧ more = [] ∧ kb = 0 ∧ nm = [] ∧ S = G.members ρ ∧ sts = MoulinMajority.counted numbers ∧ task = .keygen ρ ∧ keys = 0) ∨
      (∃ y x, (kd.val = 2 ∨ kd.val = 4) ∧ more.getLast? = some y ∧ held = some x ∧ sts = MoulinMajority.counted numbers ∧ y = startKeyHash X x.2.2.1 ∧
        task = .batch S x.2.2.1 sz ∧ keys = x.2.2.2) ∨
      (∃ new y x ρ', kd.val = 3 ∧ more = [new, y] ∧ held = some x ∧ (ws.committees.find? (·.2.2 = new)).map (·.1) = some ρ' ∧
        kb = 0 ∧ sts = le 1 S.card ++ numbers.flatMap (le 2) ∧ y = startKeyHash X x.2.2.1 ∧ task = .reshare S x.2.2.1 ρ' ∧
        keys = if j ∈ S then x.2.2.2 else 0) := by
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, a, b, c, e | ⟨y, x, e, rfl, u⟩ | ⟨_, _, y, x, e, rfl, -, u⟩ | e⟩ := testsOf_some hT
  · exact ⟨0, kd, kb, ros, sts, nm, more, ρ, a, b, c, .inl e⟩
  · exact ⟨_, kd, kb, ros, sts, nm, _, ρ, a, b, c, .inr (.inl ⟨y, x, .inl e, rfl, u⟩)⟩
  · exact ⟨_, kd, kb, ros, sts, nm, _, ρ, a, b, c, .inr (.inl ⟨y, x, .inr e, rfl, u⟩)⟩
  · exact ⟨0, kd, kb, ros, sts, nm, more, ρ, a, b, c, .inr (.inr e)⟩

theorem keyShareOf_enter {D B' : Type} {X : Tables} {q : PartyQ D B' ApprovalsQ} {box : Box} (hb : box.disk = q.host.files)
    (y nm : Bytes) : ({ q with host := q.host.enter box } : PartyQ D B' ApprovalsQ).keyShareOf X y nm = q.keyShareOf X y nm := by
  unfold PartyQ.keyShareOf PartyQ.partyIn
  simp only [Host.enter, hb]
  rfl

theorem start_held {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {box : Box} (hbox : box.disk = w.disk h) {dd : Bytes} {tk : Asked}
    {new : Bool} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk) {rd : AdmitReads}
    (hadm : PartyQ.admitAny rd X { q.party with host := q.party.host.enter box } dd tk new = some (place, need, true))
    {j : Party G} (hj : k.host j = h) :
    ∀ r b, (need = .batch r b ∨ ∃ nr, need = .reshare r b nr) → ∀ e ∈ t.wires.stored, e.2.1 = tk.keyShare.getD [] → e.1 = j →
      r.rho = e.2.2.1.rho ∧ r.t = e.2.2.1.t ∧ (∃ x ∈ t.wires.committees, x.1 = e.2.2.1.committee ∧ x.2.1 = r.committee) ∧
        r.party = G.point j ∧ savedIn X (tk.keyShare.getD []) b = some r := by
  intro r b hneed e he hnm hs
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  have fits := (taskIn_eq_some.1 htk).1
  obtain ⟨nm, hrn, hrec⟩ := any_keyShare hadm hneed
  rw [keyShareOf_enter (hbox.trans hfiles.symm)] at hrec
  have hy : tk.committee.length = 64 := fits.committee
  have hnml : nm.length = 64 := fits.long nm (by simp [hrn])
  have hm := hpt.mem.keyShares tk.committee nm hy hnml
  rw [hrec] at hm
  simp only [Option.map_some] at hm
  obtain ⟨es, hes, ees⟩ := Option.map_eq_some_iff.1 hm.symm
  have hes' := List.find?_some hes
  simp only [decide_eq_true_eq] at hes'
  obtain ⟨eh, ec, eho⟩ := hes'
  have hesm := List.mem_of_find?_eq_some hes
  simp only [Prod.mk.injEq] at ees
  obtain ⟨e1, e2, e3⟩ := ees
  obtain ⟨es', hes'm, f1, f2, f3, f4, x, hx, fx1, fx2⟩ := ht.wire.recsOf e he
  have ehost : es'.host = es.host := by rw [← stored_host ht es' hes'm, ← f1, hs, hj, eho]
  have eq : es' = es := stored_unique ht es' hes'm es hesm ehost (by rw [← f2, hnm, hrn, ec]; rfl)
  subst eq
  obtain ⟨ρ, hρ⟩ := hpt.mem.committees tk.committee nm r b fits.committee hrec
  obtain ⟨x', hx', -, hx'1, hx'2⟩ := wire_of_committeeBy ht hρ
  rw [ht.wire.committees] at hx'
  have exx : x = x' := ht.committees.inj x hx x' hx' (by rw [fx1, eh, hx'2])
  subst exx
  refine ⟨by rw [f3, e2], by rw [f4, e3], ⟨x, ht.wire.committees ▸ hx, fx2.symm, hx'1⟩, by rw [← e1, ← f1, hs], ?_⟩
  rw [hrn]
  simp only [Option.getD_some]
  unfold PartyQ.keyShareOf at hrec
  split at hrec
  · cases hrec
  · split at hrec
    · cases hrec
    · rename_i b0 _ r0 hr0
      split at hrec
      · split_ifs at hrec
        simp only [Option.some.injEq, Prod.mk.injEq] at hrec
        obtain ⟨rfl, rfl⟩ := hrec
        exact hr0
      · simp only [Option.some.injEq, Prod.mk.injEq] at hrec
        obtain ⟨rfl, rfl⟩ := hrec
        exact hr0

theorem digOf_ofFn (a : Common.Dig) : digOf (List.ofFn a) = a := by
  funext i
  simp only [digOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Option.getD_some, i.isLt, dite_true]

theorem keyed_of_tie {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) :
    ∀ a jq m, q.party.approvals.new a = some (jq, m) → ∃ (rho : Key) (T : Vec 6 Fq), jq.key = List.ofFn rho ++ packT T := by
  intro a jq m ha
  have hpt := ((ht.procs h).2 q p hq hp).1
  have e : a = (digOf (List.ofFn a.1), digOf (List.ofFn a.2)) := by rw [digOf_ofFn, digOf_ofFn]
  rw [e] at ha
  obtain ⟨e', -, -, -, hk⟩ := ((hpt.mem.joining (List.ofFn a.1) (List.ofFn a.2) (by simp) (by simp)).2 jq m ha).2
  unfold keyOf at hk
  split at hk
  · next hx => exact ⟨_, _, (Classical.choose_spec hx).symm⟩
  · cases hk

theorem pairOf_some {tk : Asked} {pr : Common.Dig × Common.Dig} (h : ApprovalsQ.pairOf tk = some pr) :
    ∃ nm nw, tk.keyShare = some nm ∧ tk.new = some nw ∧ pr = (digOf nm, digOf nw) := by
  unfold ApprovalsQ.pairOf at h
  split at h
  · next nm nw hr hn => exact ⟨nm, nw, hr, hn, (Option.some.inj h).symm⟩
  · cases h

theorem start_reshare {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {box : Box} {dd : Bytes} {tk : Asked} {new : Bool} {place : ℕ}
    {need : NeedQ} (htk : taskIn dd = some tk) {rd : AdmitReads}
    (hadm : PartyQ.admitAny rd X { q.party with host := q.party.host.enter box } dd tk new = some (place, need, true))
    (hnewr : ∀ nw, tk.new = some nw → ∃ ρ d', t.st.committeeBy nw = some (ρ, d')) :
    ∀ r b nr, need = .reshare r b nr → ∃ x ∈ t.wires.committees, x.2.1 = nr ∧ tk.new = some x.2.2 := by
  intro r b nr hn
  subst hn
  have hpt := ((ht.procs h).2 q p hq hp).1
  have fits := (taskIn_eq_some.1 htk).1
  have hneed := admit_need (any_plain hadm nofun)
  unfold PartyQ.needOf at hneed
  have hto : q.party.approvals.resharedTo tk = some nr := by
    split at hneed
    · cases hneed
    · obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 hneed; cases e
    · obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 hneed
      obtain ⟨nr', hnr', e'⟩ := Option.map_eq_some_iff.1 e
      simp only [NeedQ.reshare.injEq] at e'
      obtain ⟨-, -, rfl⟩ := e'
      exact hnr'
    · obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 hneed; cases e
    · cases hneed
  unfold ApprovalsQ.resharedTo at hto
  obtain ⟨pr, hpr, hold⟩ := Option.bind_eq_some_iff.1 hto
  obtain ⟨⟨nr', m⟩, hm, e⟩ := Option.map_eq_some_iff.1 hold
  simp only at e
  subst e
  obtain ⟨nm, nw, hrn, hnw, rfl⟩ := pairOf_some hpr
  have hnml : nm.length = 64 := fits.long nm (by simp [hrn])
  have hnwl : nw.length = 64 := fits.long nw (by simp [hnw])
  obtain ⟨ρ, d', hρ⟩ := hnewr nw hnw
  have ed := (hpt.mem.resharing nm nw hnml hnwl).2 _ _ hm ρ d' hρ
  obtain ⟨x, hx, -, hx2, hx3⟩ := wire_of_committeeBy ht hρ
  exact ⟨x, hx, hx2.trans ed, by rw [hnw, hx3]⟩

theorem start_joining {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {box : Box} {dd : Bytes} {tk : Asked} {new : Bool} {place : ℕ}
    {need : NeedQ} (htk : taskIn dd = some tk) {rd : AdmitReads}
    (hadm : PartyQ.admitAny rd X { q.party with host := q.party.host.enter box } dd tk new = some (place, need, true))
    (hroster : ∃ ρ d', t.st.committeeBy tk.committee = some (ρ, d'))
    (hnewr : ∀ nw, tk.new = some nw → ∃ ρ d', t.st.committeeBy nw = some (ρ, d')) :
    ∀ jq, need = .join jq → (∃ x ∈ t.wires.committees, x.2.1 = jq.new ∧ tk.new = some x.2.2) ∧
      ∃ x ∈ t.wires.committees, x.2.2 = tk.committee ∧ x.2.1 = jq.old := by
  intro jq hn
  subst hn
  have hpt := ((ht.procs h).2 q p hq hp).1
  have fits := (taskIn_eq_some.1 htk).1
  have hadm := any_plain hadm nofun
  have hadm' := hadm
  unfold PartyQ.admit at hadm'
  obtain ⟨need', hn', h1⟩ := Option.bind_eq_some_iff.1 hadm'
  have e0 : need' = .join jq := by rw [admit_need hadm] at hn'; exact (Option.some_inj.1 hn').symm
  subst e0
  obtain ⟨sx, hsx, h2⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨pl, -, h3⟩ := Option.bind_eq_some_iff.1 h2
  split_ifs at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨-, -, hpass⟩ := h3
  simp only [PartyQ.partyFits] at hsx
  obtain ⟨s0, -, hsx'⟩ := Option.map_eq_some_iff.1 hsx
  subst hsx'
  simp only [PartyQ.passes, Bool.and_eq_true, decide_eq_true_eq] at hpass
  have hrh : tk.committee = X.hashed "cohort" [jq.old] := hpass.1.2
  have hneed := admit_need hadm
  unfold PartyQ.needOf at hneed
  have hjn : q.party.approvals.joined tk = some jq := by
    split at hneed
    · cases hneed
    · obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 hneed; cases e
    · obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 hneed
      obtain ⟨nr', -, e'⟩ := Option.map_eq_some_iff.1 e; cases e'
    · obtain ⟨jq', hjq', e⟩ := Option.map_eq_some_iff.1 hneed
      simp only [NeedQ.join.injEq] at e; subst e; exact hjq'
    · cases hneed
  unfold ApprovalsQ.joined at hjn
  obtain ⟨pr, hpr, hnew⟩ := Option.bind_eq_some_iff.1 hjn
  obtain ⟨⟨jq', m⟩, hm, e⟩ := Option.map_eq_some_iff.1 hnew
  simp only at e; subst e
  obtain ⟨nm, nw, hrn, hnw, rfl⟩ := pairOf_some hpr
  have hnml : nm.length = 64 := fits.long nm (by simp [hrn])
  have hnwl : nw.length = 64 := fits.long nw (by simp [hnw])
  obtain ⟨hnewb, e1, -, he1, hold, -⟩ := ((hpt.mem.joining nm nw hnml hnwl).2 _ _ hm)
  obtain ⟨ρ, d', hρ⟩ := hnewr nw hnw
  obtain ⟨x, hx, -, hx2, hx3⟩ := wire_of_committeeBy ht hρ
  refine ⟨⟨x, hx, hx2.trans (hnewb ρ d' hρ), by rw [hnw, hx3]⟩, ?_⟩
  obtain ⟨ρ0, d0, hρ0⟩ := hroster
  have hd0 : d0 = jq'.old := hold ρ0 d0 (by rw [he1, ← hrh]; exact hρ0)
  obtain ⟨x0, hx0, -, hx02, hx03⟩ := wire_of_committeeBy ht hρ0
  exact ⟨x0, hx0, hx03, hx02.trans hd0⟩

theorem start_host (hk : ∀ i, k.host (k.host i) = k.host i) {d : Drawn} {r : Rest} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) {h : Party G} (hh : k.host h = h) {p : Proc G} {new : Bool}
    {dd : Bytes} {j : Party G}
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j) :
    k.host j = h := by
  cases new
  · obtain ⟨x, hx, hj'⟩ := Option.bind_eq_some_iff.1 hj
    simp only [St.partyFor, St.put, Bool.false_eq_true, not_false_eq_true, and_true, and_false, if_false] at hj'
    split_ifs at hj' with h1 h2
    ·
      obtain ⟨⟨ρ0, d0⟩, hr0, hj2⟩ := Option.bind_eq_some_iff.1 hj'
      split_ifs at hj2
      obtain ⟨⟨ρ', d'⟩, hrb, hj3⟩ := Option.bind_eq_some_iff.1 hj2
      obtain ⟨sp, hsp, hsj⟩ := Option.bind_eq_some_iff.1 hj3
      obtain ⟨hjhome, hjpt⟩ := partyAt_point hsj
      simp only [St.committeeBy, Option.map_eq_some_iff] at hrb
      obtain ⟨x', hx', ex'⟩ := hrb
      have hx'm : x' ∈ t.st.committees := List.mem_of_find?_eq_some hx'
      obtain ⟨e1, e2⟩ := Prod.mk.inj ex'
      simp only [partyOf, Option.map_eq_some_iff] at hsp
      obtain ⟨pp, hpp, hpp1⟩ := hsp
      have hkey : hostAt d' pp = t.st.pk h := by simpa using List.find?_some hpp
      have hjx : j ∈ G.members x'.1 := by simp [Setup.members, hjhome, e1]
      have hpt : G.point j - 1 = pp := by omega
      obtain ⟨hc1, hc2⟩ := ht.committeeKeys x' hx'm j hjx
      rw [e2, hpt] at hc1 hc2
      by_cases hjC : j ∈ G.corrupt
      · exact absurd (hkey.trans (by rw [hh])) (hc1 hjC h)
      · have hpk := (hc2 hjC).symm.trans hkey
        by_contra hne
        apply ht.noClash
        refine ⟨k.host j, h, hk j, hh, hne, ?_⟩
        rw [ht.pk.2.2, ht.pk.2.2, ← ht.pk.1]
        exact hpk
    ·
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hj'
      have hes := List.find?_some he
      simp only [decide_eq_true_eq] at hes
      rw [stored_host ht e (List.mem_of_find?_eq_some he), hes.2.2]
  · exact newParty_host k N fin out last pq r hk d n hist w t ht h hh p dd hj

theorem start_count {new : Bool} {dd : Bytes} {c : ℕ} (h2 : (if new then Public.join dd else .start dd).lastCount c < 2 ^ 64)
    (hst : Host) (u : Fin 3 → Sixty) (f : Fault) (disk : Common.Dig → Option Bytes) : (hst.enter ⟨u, f, disk, c⟩).calls + 5 < 2 ^ 64 := by
  cases new <;> simpa [Host.enter, Public.lastCount] using h2

theorem start_started {M : ℕ} (hR : Reach k M) {X : Tables} {n : ℕ} (hn : n < M) {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t)
    {h : Party G} {q : SignerQ B W} {p : Proc G} (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hle : p.started ≤ t.st.links) : q.party.started + 1 < 2 ^ 64 := by
  have hs : q.party.started = p.started := ((ht.procs h).2 q p hq hp).1.started
  have hl := ht.count.2.1
  have hr := hR.2.2.2
  simp only [sent] at hr
  omega

theorem start_piece (hpq : pq.Sound) (hk : k.Ok) (hct : ∀ y : Bytes, y.length = 1568 → k.K.ct y) {d : Drawn} {r : Rest}
    {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {box : Box} (hbox : box.disk = w.disk h) {dd : Bytes}
    {tk : Asked} {new : Bool} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    (hroster : ∃ ρ d', t.st.committeeBy tk.committee = some (ρ, d'))
    (hnewr : ∀ nw, tk.new = some nw → ∃ ρ d', t.st.committeeBy nw = some (ρ, d')) {j : Party G} (hjh : k.host j = h)
    (hokT : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) → task.Ok)
    (hplace : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      (task.partyList ++ task.receiverList)[place]? = some j)
    (hjkey : ∀ jq, need = .join jq → ∀ e ∈ t.wires.stored, e.2.1 = tk.keyShare.getD [] →
      (∃ x ∈ t.wires.committees, x.2.2 = tk.committee ∧ x.1 = e.2.2.1.committee) → jq.key = List.ofFn e.2.2.1.rho ++ packT e.2.2.1.t) :
    ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      StartMeets pq (Tables.of k r d) (pq.run (Tables.of k r d) (dutyOf dd place need)) (needDuty task tk j need) task j parts := by
  intro parts task keys hT
  obtain ⟨hwr, hap⟩ := wire_committees ht
  exact hpq.starts G (Tables.of k r d) q box tk new place need dd t.wires j parts task keys hk.1 hk.2.1 (fun _ => rfl) hct
    hk.2.2.2 (ht.takes h q hq) (keyed_of_tie ht hq hp) htk hadm hT (hokT _ _ _ hT) (hplace _ _ _ hT) hwr hap (wire_names ht)
    (wire_home ht hq hp) (start_held ht hq hp hbox htk hadm hjh) (start_reshare ht hq hp htk hadm hnewr)
    (fun jq hn => let a := start_joining ht hq hp htk hadm hroster hnewr jq hn; ⟨a.1, a.2, hjkey jq hn⟩)

theorem lookup_of_unique {κ ν : Type} [BEq κ] [LawfulBEq κ] {l : List (κ × ν)} {x : κ × ν} (hx : x ∈ l)
    (hu : ∀ y ∈ l, y.1 = x.1 → y = x) : l.lookup x.1 = some x.2 := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    by_cases e : y.1 = x.1
    · have := hu y (List.mem_cons_self ..) e
      subst this
      simp [List.lookup]
    · have hx' : x ∈ l := by
        rcases List.mem_cons.1 hx with h | h
        · exact absurd (congrArg Prod.fst h.symm) e
        · exact h
      have : (x.1 == y.1) = false := by simp [Ne.symm e]
      simp only [List.lookup, this]
      exact ih hx' fun z hz ez => hu z (List.mem_cons_of_mem _ hz) ez

theorem committeeKey_of {ws : Wires G} (hnums : ∀ x ∈ ws.committees, ∀ x' ∈ ws.committees, x.1 = x'.1 → x = x') {x : ℕ × Bytes × Bytes}
    (hx : x ∈ ws.committees) {i : Party G} (hi : G.committee i = x.1) : committeeKey ws i = hostAt x.2.1 (G.point i - 1) := by
  unfold committeeKey hostAt
  rw [hi, lookup_of_unique hx fun y hy e => hnums y hy x hx e]
  rfl

theorem testsOf_task {X : Tables} {ws : Wires G} {j : Party G} {dd : Bytes} {parts : List Bytes} {task : MoulinMajority.Task G}
    {keys : Party G → ℕ} (hT : testsOf X ws j dd = some (parts, task, keys)) {tk : Asked} (htk : taskIn dd = some tk) :
    ∃ ρ, (ws.committees.find? (·.2.2 = tk.committee)).map (·.1) = some ρ ∧ parts = (decodeParts dd).getD [] ∧
      ((tk.kind.val = 1 ∧ task = .keygen ρ) ∨
        ((tk.kind.val = 2 ∨ tk.kind.val = 4) ∧ ∃ S key K, task = .batch S key K ∧ S ⊆ G.members ρ ∧ key.committee = ρ) ∨
        (tk.kind.val = 3 ∧ ∃ S key ρ', task = .reshare S key ρ' ∧ S ⊆ G.members ρ ∧ key.committee = ρ ∧
          (ws.committees.find? (·.2.2 = tk.new.getD [])).map (·.1) = some ρ')) := by
  obtain ⟨sz, kd, kb, ros, sts, nm, more, ρ, hdec, hparts, hρ, hcase⟩ := testsOf_three hT
  have hda := decode_asked htk
  rw [hdec] at hda
  simp only [Option.some.injEq, List.cons.injEq] at hda
  obtain ⟨-, hkd, -, hros, -, -, hmore⟩ := hda
  subst hros
  refine ⟨ρ, hρ, by rw [hparts, hdec]; rfl, ?_⟩
  have hk : kd = tk.kind := by simpa using hkd
  rcases hcase with ⟨h1, -, -, -, -, -, rfl, -⟩ | ⟨y, x, h2, -, hheld, -, -, rfl, -⟩ |
      ⟨nw, y, x, ρ', h3, hm, hheld, hρ', -, -, -, rfl, -⟩
  · exact Or.inl ⟨by rw [← hk]; exact h1, rfl⟩
  · have hx := List.find?_some hheld
    simp only [decide_eq_true_eq] at hx
    exact Or.inr (Or.inl ⟨by rw [← hk]; exact h2, _, _, _, rfl, Finset.filter_subset _ _, hx.2.1⟩)
  · have hx := List.find?_some hheld
    simp only [decide_eq_true_eq] at hx
    refine Or.inr (Or.inr ⟨by rw [← hk]; exact h3, _, _, _, rfl, Finset.filter_subset _ _, hx.2.1, ?_⟩)
    have hnw : tk.new = some nw := by
      rw [hm, Asked.more, (taskIn_eq_some.1 htk).1.pack_none (by rw [← hk]; intro e; rw [e] at h3; cases h3)] at hmore
      cases hn : tk.new with
      | none => rw [hn] at hmore; cases hk2 : tk.key <;> simp [hk2] at hmore
      | some v => rw [hn] at hmore; cases hk2 : tk.key <;> simp [hk2] at hmore; rw [hmore.1]
    rw [hnw]; exact hρ'

theorem find_index {ws : Wires G} (hap : ∀ x ∈ ws.committees, ∀ x' ∈ ws.committees, x.2.2 = x'.2.2 → x = x') {y : Bytes} {ρ : ℕ}
    (hf : (ws.committees.find? (·.2.2 = y)).map (·.1) = some ρ) {x : ℕ × Bytes × Bytes} (hx : x ∈ ws.committees) (hy : x.2.2 = y) :
    x.1 = ρ := by
  obtain ⟨x', hx', e⟩ := Option.map_eq_some_iff.1 hf
  have h1 := List.find?_some hx'
  simp only [decide_eq_true_eq] at h1
  rw [← e, hap x hx x' (List.mem_of_find?_eq_some hx') (by rw [hy, h1])]

theorem need_kind_plain {D B' : Type} {rd : AdmitReads} {X : Tables} {q : PartyQ D B' ApprovalsQ} {tk : Asked} {new : Bool}
    {place : ℕ} {need : NeedQ} (h : q.admit rd X tk new = some (place, need, true)) :
    (tk.kind.val = 1 ∧ new = false ∧ need = .key q.committee ∧ tk.committee = X.hashed "cohort" [q.committee]) ∨
    (tk.kind.val = 2 ∧ new = false ∧ ∃ r b, need = .batch r b ∧ tk.committee = X.hashed "cohort" [r.committee]) ∨
    (tk.kind.val = 3 ∧ new = false ∧ ∃ r b nr, need = .reshare r b nr ∧ tk.committee = X.hashed "cohort" [r.committee]) ∨
    (tk.kind.val = 3 ∧ new = true ∧ ∃ jq, need = .join jq ∧ tk.committee = X.hashed "cohort" [jq.old]) := by
  have hn := admit_need h
  unfold PartyQ.admit at h
  obtain ⟨need', hn', h1⟩ := Option.bind_eq_some_iff.1 h
  rw [hn] at hn'
  obtain rfl := Option.some_inj.1 hn'
  obtain ⟨sx, hsx, h2⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨pl, -, h3⟩ := Option.bind_eq_some_iff.1 h2
  split_ifs at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨-, -, hpass⟩ := h3
  simp only [PartyQ.passes, Bool.and_eq_true, decide_eq_true_eq] at hpass
  have hro : tk.committee = X.hashed "cohort" [sx.1] := hpass.1.2
  unfold PartyQ.needOf at hn
  split at hn
  · rename_i hk
    obtain rfl := Option.some_inj.1 hn
    simp only [PartyQ.partyFits] at hsx
    obtain ⟨s0, -, rfl⟩ := Option.map_eq_some_iff.1 hsx
    exact Or.inl ⟨hk, rfl, rfl, hro⟩
  · rename_i hk
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hn
    simp only [PartyQ.partyFits, Option.some.injEq] at hsx
    subst hsx
    exact Or.inr (Or.inl ⟨hk, rfl, _, _, rfl, hro⟩)
  · rename_i hk
    obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨nr, -, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [PartyQ.partyFits, Option.some.injEq] at hsx
    subst hsx
    exact Or.inr (Or.inr (Or.inl ⟨hk, rfl, _, _, _, rfl, hro⟩))
  · rename_i hk
    obtain ⟨jq, -, rfl⟩ := Option.map_eq_some_iff.1 hn
    simp only [PartyQ.partyFits] at hsx
    obtain ⟨s0, -, rfl⟩ := Option.map_eq_some_iff.1 hsx
    exact Or.inr (Or.inr (Or.inr ⟨hk, rfl, jq, rfl, hro⟩))
  · cases hn

theorem need_kind {D B' : Type} {rd : AdmitReads} {X : Tables} {q : PartyQ D B' ApprovalsQ} {dd : Bytes} {tk : Asked} {new : Bool}
    {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk) (h : q.admitAny rd X dd tk new = some (place, need, true)) :
    (tk.kind.val = 1 ∧ new = false ∧ need = .key q.committee ∧ tk.committee = X.hashed "cohort" [q.committee]) ∨
    ((tk.kind.val = 2 ∨ tk.kind.val = 4) ∧ new = false ∧ ∃ r b, need = .batch r b ∧ tk.committee = X.hashed "cohort" [r.committee]) ∨
    (tk.kind.val = 3 ∧ new = false ∧ ∃ r b nr, need = .reshare r b nr ∧ tk.committee = X.hashed "cohort" [r.committee]) ∨
    (tk.kind.val = 3 ∧ new = true ∧ ∃ jq, need = .join jq ∧ tk.committee = X.hashed "cohort" [jq.old]) := by
  unfold PartyQ.admitAny at h
  split_ifs at h with p
  · obtain ⟨a, _, r, b, -, -, e, -, -, -, -, -, g⟩ := admitPacked_iff.1 h
    exact .inr (.inl ⟨.inr (by rw [(packedTask_iff htk).1 p]; rfl), a, r, b, e, g⟩)
  · exact (need_kind_plain h).imp_right (.imp_left fun u => ⟨.inl u.1, u.2⟩)

theorem mem_openTargets {t : MoulinMajority.Task G} {j i : Party G} (ht : t.Ok) (hi : i ∈ openTargets t j) :
    i ≠ j ∧ (∀ ρ, t = .keygen ρ → j ∈ t.parties ∧ i ∈ t.parties) ∧ (∀ S key K, t ≠ .batch S key K) ∧
      (∀ S key ρ, t = .reshare S key ρ → j ∈ t.parties ∧ i ∈ t.receivers ∨ j ∈ t.receivers ∧ i ∈ t.parties ∪ t.receivers) := by
  let l : Link G := { party := j, task := t, parts := [], runBelow := .inl 0, first := 0, keys := 0 }
  have e : openTargets t j = Linking.Keep.targets l := rfl
  rw [e] at hi
  obtain ⟨hne, hm⟩ := (Linking.Pure.mem_targets (l := l) ht).1 hi
  refine ⟨hne, ?_, ?_, ?_⟩
  · rintro ρ rfl; exact hm
  · rintro S key K rfl; exact hm
  · rintro S key ρ rfl; exact hm

theorem start_duty_keys {d : Drawn} {r : Rest} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {box : Box} (hbox : box.disk = w.disk h) {dd : Bytes}
    {tk : Asked} {new : Bool} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    (hroster : ∃ ρ d', t.st.committeeBy tk.committee = some (ρ, d'))
    (hnewr : ∀ nw, tk.new = some nw → ∃ ρ d', t.st.committeeBy nw = some (ρ, d'))
    (hnums : ∀ x ∈ t.wires.committees, ∀ x' ∈ t.wires.committees, x.1 = x'.1 → x = x') {j : Party G} :
    ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) → task.Ok →
      ∀ i ∈ openTargets task j, (needDuty task tk j need).hostKey i = committeeKey t.wires i := by
  intro parts task keys hT hok i hi
  obtain ⟨-, hmake, hbatch, hhand⟩ := mem_openTargets hok hi
  obtain ⟨ρ, hρ, -, hcase⟩ := testsOf_task hT htk
  obtain ⟨hwr, hap⟩ := wire_committees ht
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  have at_hash : ∀ {x : ℕ × Bytes × Bytes} {y : Bytes} {ρ0 : ℕ}, x ∈ t.wires.committees → x.2.2 = y →
      (t.wires.committees.find? (·.2.2 = y)).map (·.1) = some ρ0 → ∀ i, G.committee i = ρ0 →
        committeeKey t.wires i = hostAt x.2.1 (G.point i - 1) := by
    intro x y ρ0 hx hy hf i hi0
    exact committeeKey_of hnums hx (by rw [hi0, find_index hap hf hx hy])
  have rec_roster : ∀ rr b, (need = .batch rr b ∨ ∃ nr, need = .reshare rr b nr) →
      ∃ x ∈ t.wires.committees, x.2.1 = rr.committee ∧ x.2.2 = tk.committee := by
    intro rr b hn
    obtain ⟨nm, -, hrec⟩ := any_keyShare hadm hn
    rw [keyShareOf_enter (hbox.trans hfiles.symm)] at hrec
    obtain ⟨ρ0, hρ0⟩ := hpt.mem.committees tk.committee nm rr b (taskIn_eq_some.1 htk).1.committee hrec
    obtain ⟨x, hx, -, hx2, hx3⟩ := wire_of_committeeBy ht hρ0
    exact ⟨x, hx, hx2, hx3⟩
  rcases need_kind htk hadm with ⟨hk1, -, rfl, hro⟩ | ⟨hk2, -, rr, b, rfl, -⟩ | ⟨hk3, -, rr, b, nr, rfl, -⟩ |
      ⟨hk3, -, jq, rfl, -⟩
  · rcases hcase with ⟨-, rfl⟩ | ⟨h2, -⟩ | ⟨h3, -⟩
    · obtain ⟨-, hio⟩ := hmake ρ rfl
      obtain ⟨x, hx, hxr⟩ := wire_home ht hq hp
      have hxh : x.2.2 = tk.committee := by rw [(hwr x hx).1, hxr, hro]
      have hhome : G.committee i = ρ := by simpa [Task.parties, Setup.members] using hio
      rw [at_hash hx hxh hρ i hhome, hxr]
      rfl
    · omega
    · omega
  · rcases hcase with ⟨h1, -⟩ | ⟨-, S, key, K, rfl, -⟩ | ⟨h3, -⟩
    · omega
    · exact absurd rfl (hbatch S key K)
    · omega
  · rcases hcase with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, S, key, ρ', rfl, hS, -, hρ'⟩
    · omega
    · omega
    · show (if i ∈ (Task.reshare S key ρ').parties then hostAt rr.committee (G.point i - 1) else hostAt nr (G.point i - 1)) = _
      split_ifs with hio
      · obtain ⟨x, hx, hx2, hx3⟩ := rec_roster rr b (Or.inr ⟨nr, rfl⟩)
        have hhome : G.committee i = ρ := by
          have := hS hio; simpa [Setup.members] using this
        rw [at_hash hx hx3 hρ i hhome, hx2]
      · have hin : i ∈ (Task.reshare S key ρ').receivers := by
          rcases hhand S key ρ' rfl with ⟨-, h'⟩ | ⟨-, h'⟩
          · exact h'
          · rcases Finset.mem_union.1 h' with h'' | h''
            · exact absurd h'' hio
            · exact h''
        obtain ⟨x, hx, hx2, hx3⟩ := start_reshare ht hq hp htk hadm hnewr rr b nr rfl
        have hhome : G.committee i = ρ' := by simpa [Task.receivers, Setup.members] using hin
        rw [at_hash hx (by rw [hx3]; rfl) hρ' i hhome, hx2]
  · rcases hcase with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, S, key, ρ', rfl, hS, -, hρ'⟩
    · omega
    · omega
    · obtain ⟨⟨x1, hx1, hx12, hx13⟩, ⟨x0, hx0, hx03, hx02⟩⟩ := start_joining ht hq hp htk hadm hroster hnewr jq rfl
      show (if i ∈ (Task.reshare S key ρ').parties then hostAt jq.old (G.point i - 1) else hostAt jq.new (G.point i - 1)) = _
      split_ifs with hio
      · have hhome : G.committee i = ρ := by
          have := hS hio; simpa [Setup.members] using this
        rw [at_hash hx0 hx03 hρ i hhome, hx02]
      · have hin : i ∈ (Task.reshare S key ρ').receivers := by
          rcases hhand S key ρ' rfl with ⟨-, h'⟩ | ⟨-, h'⟩
          · exact h'
          · rcases Finset.mem_union.1 h' with h'' | h''
            · exact absurd h'' hio
            · exact h''
        have hhome : G.committee i = ρ' := by simpa [Task.receivers, Setup.members] using hin
        rw [at_hash hx1 (by rw [hx13]; rfl) hρ' i hhome, hx12]

section
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem start_facts_piece (hpq : pq.Sound) (hG : G.Ok) (hk : k.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y)
    (hw64 : System.Platform.numBits = 64) (hR : Reach k M) (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes)
    (f : Fault) (c : ℕ) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (u : Fin 3 → Sixty) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t)
    (hn : n < M) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hh : k.host h = h) (hpass : w.Passes k N h (if new then .join dd else .start dd)) {tk : Asked} {place : ℕ}
    {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
      { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } dd tk new = some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (hbelow : t.below.1.2.2.1.runs.length ≤ t.st.links ∧
      (∀ c, (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) ≤
        if c = 0 then t.st.keysLed else if c = 2 then t.st.resharingsLed else t.st.links) ∧
      (∀ y ∈ t.wires.stored, ∃ z ∈ t.state.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1) ∧
      (t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ k.m) ∧ t.below.2.1.pk = w.pk)
    (hjkey : ∀ jq, need = .join jq → ∀ e ∈ t.wires.stored, e.2.1 = tk.keyShare.getD [] →
      (∃ x ∈ t.wires.committees, x.2.2 = tk.committee ∧ x.1 = e.2.2.1.committee) → jq.key = List.ofFn e.2.2.1.rho ++ packT e.2.2.1.t) :
    ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      StartMeets pq (Tables.of k r d) (pq.run (Tables.of k r d) (dutyOf dd place need)) (needDuty task tk j need) task j parts := by
  obtain ⟨hros, hnew⟩ := admit_committees k N fin out last pq r d n hist w t ht h p new dd hpass htk
  obtain ⟨x', j', g, rr, hx', hj', -, -, -, parts0, task0, keys0, hT0, hok0, -⟩ :=
    t1_admit k N fin out last pq r hpq hG hw64 hR d n hn hist w t ht h q p hq hp new dd ⟨u, f, w.disk h, c⟩ rfl hpass
      hk.2.2.1 htk hadm hbelow.1 hbelow.2.1 hbelow.2.2.1 hbelow.2.2.2.1 hbelow.2.2.2.2
  have ej : j' = j := by rw [hj] at hj'; exact (Option.some_inj.1 hj').symm
  subst ej
  exact start_piece hpq hk hkt ht hq hp rfl htk hadm hros hnew (start_host hk.2.2.1 ht hh hj)
    (fun parts task keys hT => by rw [hT0] at hT; cases hT; exact hok0)
    (admit_place k N fin out last pq r hG d n hist w t ht h q p hq hp new dd _ rfl hpass hk.2.2.1 htk hadm hx hj) hjkey

end

theorem wire_nums {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) :
    ∀ x ∈ t.wires.committees, ∀ x' ∈ t.wires.committees, x.1 = x'.1 → x = x' := by
  rw [ht.wire.committees]
  intro x hx x' hx' e
  have hw := ht.committees.world
  have hm : (x.1, x.2.1) ∈ w.committees := by rw [← hw]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  have hm' : (x'.1, x'.2.1) ∈ w.committees := by rw [← hw]; exact List.mem_map.2 ⟨x', hx', rfl⟩
  have he := ht.ledger.committeesOnce _ hm _ hm' (Or.inl e)
  simp only [Prod.mk.injEq] at he
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := x'
  simp only at he e ⊢
  obtain ⟨rfl, rfl⟩ := he
  have h3 : x3 = hashOf X x2 := ht.committees.hashes _ hx
  have h3' : y3 = hashOf X x2 := ht.committees.hashes _ hx'
  rw [h3, h3']

theorem held_disk {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {tk : Asked} {nm : Bytes} {r : Saved} {b : Bytes}
    (hrec : q.party.keyShareOf X tk.committee nm = some (r, b)) :
    ∀ a b' r', w.disk h a = some b' → List.ofFn a = tk.committee → savedIn X nm b' = some r' → r' = r := by
  intro a b' r' ha hofa hr'
  obtain ⟨-, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  unfold PartyQ.keyShareOf at hrec
  have hda : digOf tk.committee = a := by rw [← hofa, digOf_ofFn]
  rw [hda, hfiles, ha] at hrec
  simp only [hr'] at hrec
  split at hrec
  · split_ifs at hrec
    simp only [Option.some.injEq, Prod.mk.injEq] at hrec
    exact hrec.1
  · simp only [Option.some.injEq, Prod.mk.injEq] at hrec
    exact hrec.1

theorem start_duty_pairs {d : Drawn} {r : Rest} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {box : Box} (hbox : box.disk = w.disk h) {dd : Bytes}
    {tk : Asked} {new : Bool} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true)) {j : Party G} (hjh : k.host j = h)
    (hrp : ∀ y ∈ t.wires.stored, ∀ e ∈ t.st.stored, y.1 = e.party → y.2.1 = e.called → ∀ a b (rc : Saved), w.disk e.host a = some b →
      List.ofFn a = e.committee → savedIn (Tables.of k r d) e.called b = some rc → ∀ i ∈ G.members y.2.2.1.committee, i ≠ y.1 →
        t.below.2.1.pairs.getD (y.2.2.2 i) [] = rc.pair (G.point i) ∧ y.2.2.2 i < t.below.2.1.pairs.length)
    (hside : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) → new = true → j ∉ task.parties) :
    ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      ∀ i ∈ task.partyList ++ task.receiverList, i ≠ j → j ∈ task.parties → i ∈ task.parties → (∀ ρ, task ≠ .keygen ρ) →
        t.below.2.1.pairs.getD (keys i) [] = (needDuty task tk j need).keys i ∧ keys i < t.below.2.1.pairs.length := by
  intro parts task keys hT i _ hij hjo hio hnm
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  have fits := (taskIn_eq_some.1 htk).1
  obtain ⟨sz, kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_three hT
  have hda := decode_asked htk
  rw [hdec] at hda
  simp only [Option.some.injEq, List.cons.injEq] at hda
  obtain ⟨-, hkd, -, hros, -, hnm', -⟩ := hda
  have hkv : kd.val = tk.kind.val := by
    have : kd = tk.kind := by simpa using hkd
    rw [this]
  have key_of : ∀ (S : Finset (Party G)) (x : Party G × Bytes × KeyInfo × (Party G → ℕ)),
      (t.wires.stored.find? fun y => y.2.1 = nm ∧ y.2.2.1.committee = ρ ∧ (j ∈ S → y.1 = j)) = some x → j ∈ S →
      ∀ rr b, (need = .batch rr b ∨ ∃ nr, need = .reshare rr b nr) → i ∈ G.members ρ →
        t.below.2.1.pairs.getD (x.2.2.2 i) [] = rr.pair (G.point i) ∧ x.2.2.2 i < t.below.2.1.pairs.length := by
    intro S x hheld hjS rr b hn hiρ
    have hx := List.find?_some hheld
    simp only [decide_eq_true_eq] at hx
    obtain ⟨hxn, hxh, hxj⟩ := hx
    have hxj' := hxj hjS
    have hxm := List.mem_of_find?_eq_some hheld
    obtain ⟨e, he, f1, f2, -⟩ := ht.wire.recsOf x hxm
    obtain ⟨a, b', ha, hb'⟩ := (ht.disks e.host).ofStored e he rfl
    obtain ⟨e', he', hh', -, hho', r', hr', -⟩ := (ht.disks e.host).toStored a b' hb'
    have ee : e = e' := ht.stored.once e he e' he' hh'.symm (by rw [hho', ha])
    subst ee
    obtain ⟨nm0, hrn, hrec⟩ := any_keyShare hadm hn
    rw [keyShareOf_enter (hbox.trans hfiles.symm)] at hrec
    have hnm0 : nm0 = nm := by rw [hnm', hrn]; rfl
    subst hnm0
    have heh : e.host = h := by rw [← stored_host ht e he, ← f1, hxj', hjh]
    obtain ⟨rep, hrep, hr1, hr2, -⟩ := ht.ledger.storedRep e he
    have hm := hpt.mem.keyShares tk.committee nm0 fits.committee (fits.long nm0 (by simp [hrn]))
    rw [hrec] at hm
    simp only [Option.map_some] at hm
    obtain ⟨es, hes, -⟩ := Option.map_eq_some_iff.1 hm.symm
    have hes' := List.find?_some hes
    simp only [decide_eq_true_eq] at hes'
    have ees : e = es := stored_unique ht e he es (List.mem_of_find?_eq_some hes) (by rw [heh, hes'.2.2])
      (by rw [← f2, hxn, hes'.2.1])
    have hhome : e.committee = tk.committee := by rw [ees, hes'.1]
    have hrr : r' = rr := held_disk ht hq hp hrec a b' r' (heh ▸ hb') (ha.trans hhome) (by rw [← hxn, f2]; exact hr')
    subst hrr
    exact hrp x hxm e he f1 f2 a b' r' hb' ha hr' i (by rw [hxh]; exact hiρ) (by rw [hxj']; exact hij)
  rcases need_kind htk hadm with ⟨hk1, -, rfl, -⟩ | ⟨hk2, -, rr, b, rfl, -⟩ | ⟨hk3, -, rr, b, nr, rfl, -⟩ | ⟨hk3, hnw, jq, rfl, -⟩
  · rcases hcase with ⟨-, -, -, -, -, -, rfl, -⟩ | ⟨y, x, h2, -, -, -, -, rfl, -⟩ | ⟨nw, y, x, ρ', h3, -, -, -, -, -, -, rfl, -⟩
    · exact absurd rfl (hnm ρ)
    · omega
    · omega
  · rcases hcase with ⟨h1, -⟩ | ⟨y, x, -, -, hheld, -, -, rfl, rfl⟩ | ⟨nw, y, x, ρ', h3, -⟩
    · omega
    · exact key_of _ x hheld hjo rr b (Or.inl rfl) (Finset.filter_subset _ _ hio)
    · omega
  · rcases hcase with ⟨h1, -⟩ | ⟨y, x, h2, -⟩ | ⟨nw, y, x, ρ', -, -, hheld, -, -, -, -, rfl, rfl⟩
    · omega
    · omega
    · have hjS : j ∈ (G.members ρ).filter fun i => (List.tail sts).contains (Fin.ofNat 256 (G.point i)) = true := hjo
      have := key_of _ x hheld hjS rr b (Or.inr ⟨nr, rfl⟩) (Finset.filter_subset _ _ hio)
      rw [if_pos hjS]
      show _ = (if i ∈ _ then rr.pair (G.point i) else []) ∧ _
      rw [if_pos hio]; exact this
  · exact absurd hjo (hside parts task keys hT hnw)

theorem held_stored {d : Drawn} {r : Rest} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {box : Box} (hbox : box.disk = w.disk h)
    {tk : Asked} {new : Bool} {place : ℕ} {need : NeedQ} {dd : Bytes} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true)) {j : Party G} (hjh : k.host j = h) {S : Finset (Party G)} {ρ : ℕ}
    {x : Party G × Bytes × KeyInfo × (Party G → ℕ)}
    (hheld : (t.wires.stored.find? fun y => y.2.1 = tk.keyShare.getD [] ∧ y.2.2.1.committee = ρ ∧ (j ∈ S → y.1 = j)) = some x)
    (hjS : j ∈ S) {rr : Saved} {b : Bytes} (hn : need = .batch rr b ∨ ∃ nr, need = .reshare rr b nr) :
    x ∈ t.wires.stored ∧ x.1 = j ∧ x.2.2.1.committee = ρ ∧ ∃ e ∈ t.st.stored, x.1 = e.party ∧ x.2.1 = e.called ∧
      ∃ a b', w.disk e.host a = some b' ∧ List.ofFn a = e.committee ∧ savedIn (Tables.of k r d) e.called b' = some rr := by
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  have fits := (taskIn_eq_some.1 htk).1
  have hx := List.find?_some hheld
  simp only [decide_eq_true_eq] at hx
  obtain ⟨hxn, hxh, hxj⟩ := hx
  have hxj' := hxj hjS
  have hxm := List.mem_of_find?_eq_some hheld
  refine ⟨hxm, hxj', hxh, ?_⟩
  obtain ⟨e, he, f1, f2, -⟩ := ht.wire.recsOf x hxm
  obtain ⟨a, b', ha, hb'⟩ := (ht.disks e.host).ofStored e he rfl
  obtain ⟨e', he', hh', -, hho', r', hr', -⟩ := (ht.disks e.host).toStored a b' hb'
  have ee : e = e' := ht.stored.once e he e' he' hh'.symm (by rw [hho', ha])
  subst ee
  obtain ⟨nm0, hrn, hrec⟩ := any_keyShare hadm hn
  rw [keyShareOf_enter (hbox.trans hfiles.symm)] at hrec
  have hxn' : x.2.1 = nm0 := by rw [hxn, hrn]; rfl
  have heh : e.host = h := by rw [← stored_host ht e he, ← f1, hxj', hjh]
  have hm := hpt.mem.keyShares tk.committee nm0 fits.committee (fits.long nm0 (by simp [hrn]))
  rw [hrec] at hm
  simp only [Option.map_some] at hm
  obtain ⟨es, hes, -⟩ := Option.map_eq_some_iff.1 hm.symm
  have hes' := List.find?_some hes
  simp only [decide_eq_true_eq] at hes'
  have ees : e = es := stored_unique ht e he es (List.mem_of_find?_eq_some hes) (by rw [heh, hes'.2.2])
    (by rw [← f2, hxn', hes'.2.1])
  have hhome : e.committee = tk.committee := by rw [ees, hes'.1]
  have hrr : r' = rr := held_disk ht hq hp hrec a b' r' (heh ▸ hb') (ha.trans hhome) (by rw [← hxn', f2]; exact hr')
  subst hrr
  exact ⟨e, he, f1, f2, a, b', hb', ha, hr'⟩

theorem start_share {d : Drawn} {r : Rest} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {box : Box} (hbox : box.disk = w.disk h) {dd : Bytes}
    {tk : Asked} {new : Bool} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true)) {j : Party G} (hjh : k.host j = h)
    (hrecs : ∀ y ∈ t.wires.stored, ∃ z ∈ t.state.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1)
    (hrs : ∀ y ∈ t.wires.stored, ∀ z ∈ t.state.stored, z.1 = y.1 → z.2.1 = y.2.2.1 → ∀ e ∈ t.st.stored, y.1 = e.party →
      y.2.1 = e.called → ∀ a b (rc : Saved), w.disk e.host a = some b → List.ofFn a = e.committee →
        savedIn (Tables.of k r d) e.called b = some rc → z.2.2 = rc.share)
    (hside : ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      (new = false → j ∈ task.parties) ∧ (new = true → j ∉ task.parties)) :
    ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      t.below.1.2.2.2.share task j = some (startShare task (needDuty task tk j need)) := by
  intro parts task keys hT
  obtain ⟨hs1, hs2⟩ := hside parts task keys hT
  obtain ⟨sz, kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_three hT
  have hda := decode_asked htk
  rw [hdec] at hda
  simp only [Option.some.injEq, List.cons.injEq] at hda
  obtain ⟨-, hkd, -, -, -, hnm', -⟩ := hda
  have hkv : kd.val = tk.kind.val := by
    have : kd = tk.kind := by simpa using hkd
    rw [this]
  subst hnm'
  have core_share : ∀ (S : Finset (Party G)) x, (t.wires.stored.find? fun y => y.2.1 = tk.keyShare.getD [] ∧ y.2.2.1.committee = ρ ∧
      (j ∈ S → y.1 = j)) = some x → j ∈ S → ∀ rr b, (need = .batch rr b ∨ ∃ nr, need = .reshare rr b nr) →
      (t.below.1.2.2.2.stored.find? fun y => y.1 = j ∧ y.2.1 = x.2.2.1).map (·.2.2) = some rr.share := by
    intro S x hheld hjS rr b hn
    obtain ⟨hxm, hxj, -, e, he, f1, f2, a, b', hb', ha, hr'⟩ := held_stored ht hq hp hbox htk hadm hjh hheld hjS hn
    obtain ⟨z, hz, hz1, hz2⟩ := hrecs x hxm
    obtain ⟨z0, hz0⟩ : ∃ z0, (t.below.1.2.2.2.stored.find? fun y => y.1 = j ∧ y.2.1 = x.2.2.1) = some z0 :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨z, hz, by simp [hz1, hz2, hxj]⟩)
    have h0 := List.find?_some hz0
    simp only [decide_eq_true_eq] at h0
    rw [hz0, Option.map_some]
    exact congrArg some (hrs x hxm z0 (List.mem_of_find?_eq_some hz0) (by rw [h0.1, hxj]) h0.2 e he f1 f2 a b' rr hb' ha hr')
  rcases need_kind htk hadm with ⟨hk1, hn, rfl, -⟩ | ⟨hk2, hn, rr, b, rfl, -⟩ | ⟨hk3, hn, rr, b, nr, rfl, -⟩ | ⟨hk3, hn, jq, rfl, -⟩
  · rcases hcase with ⟨-, -, -, -, -, -, rfl, -⟩ | ⟨y, x, h2, -⟩ | ⟨nw, y, x, ρ', h3, -⟩
    · rfl
    · omega
    · omega
  · rcases hcase with ⟨h1, -⟩ | ⟨y, x, -, -, hheld, -, -, rfl, -⟩ | ⟨nw, y, x, ρ', h3, -⟩
    · omega
    · have hjS := hs1 hn
      show (if j ∈ _ then _ else some 0) = _
      rw [if_pos hjS]
      exact core_share _ x hheld hjS rr b (Or.inl rfl)
    · omega
  · rcases hcase with ⟨h1, -⟩ | ⟨y, x, h2, -⟩ | ⟨nw, y, x, ρ', -, -, hheld, -, -, -, -, rfl, -⟩
    · omega
    · omega
    · have hjS := hs1 hn
      show (if j ∈ _ then _ else some 0) = _
      rw [if_pos hjS]
      exact core_share _ x hheld hjS rr b (Or.inr ⟨nr, rfl⟩)
  · rcases hcase with ⟨h1, -⟩ | ⟨y, x, h2, -⟩ | ⟨nw, y, x, ρ', -, -, -, -, -, -, -, rfl, -⟩
    · omega
    · omega
    · show (if j ∈ _ then _ else some 0) = _
      rw [if_neg (hs2 hn)]
      rfl

theorem keyHash_eq_of {X : Tables} {hist asked : List Point} (hnc : ¬ Collides X hist asked) {rho rho' : Key}
    {T T' : Vec 6 Fq}
    (h1 : (Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn rho, packT T, X.imageOf rho T]))) : Point) ∈ asked)
    (h2 : (Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn rho', packT T', X.imageOf rho' T']))) : Point) ∈ hist ++ asked)
    (he : X.keyHash rho T = X.keyHash rho' T') : rho = rho' ∧ T = T' := by
  have hv : X.fn (.hash (encode (label "key" :: [List.ofFn rho, packT T, X.imageOf rho T]))) =
      X.fn (.hash (encode (label "key" :: [List.ofFn rho', packT T', X.imageOf rho' T']))) :=
    List.ofFn_injective he
  by_cases hz : (Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn rho, packT T, X.imageOf rho T]))) : Point) =
      Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn rho', packT T', X.imageOf rho' T'])))
  · have henc : encode (label "key" :: [List.ofFn rho, packT T, X.imageOf rho T]) =
        encode (label "key" :: [List.ofFn rho', packT T', X.imageOf rho' T']) := by
      simpa using hz
    have hl := Code.encode_inj_of_lengths (by simp only [List.map_cons, List.map_nil, packT_length, List.length_ofFn, Tables.imageOf, Tables.hashed]) henc
    simp only [List.cons.injEq] at hl
    exact ⟨List.ofFn_injective hl.2.1, packT_inj hl.2.2.1⟩
  · exact absurd ⟨_, h1, _, h2, hz, by simp [hashVal], by simp [hashVal, hv]⟩ hnc

theorem stored_rec (hkid : ∀ i, k.host (k.host i) = k.host i) {X : Tables} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t)
    {e : KeptShare G} (he : e ∈ t.st.stored) :
    ∃ a r, w.HoldsShare k e.host a r ∧ r.called = e.called ∧ r.rho = e.rho ∧ r.t = e.t := by
  obtain ⟨a, b, ha, hb⟩ := (ht.disks e.host).ofStored e he rfl
  obtain ⟨e', he', hh', hk', hho', r, hr, hro, hrr, hrt, -⟩ := (ht.disks e.host).toStored a b hb
  have ee : e = e' := ht.stored.once e he e' he' hh'.symm (by rw [hho', ha])
  subst ee
  have hc : r.called = e.called := (theOne_spec' hr).2.2.1
  refine ⟨a, r, ⟨?_, by rw [ha, hro], b, hb, by rw [hc]; exact hr⟩, hc, hrr, hrt⟩
  rw [← hk', hkid]

theorem wire_key_of_name (hkid : ∀ i, k.host (k.host i) = k.host i) {X : Tables} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) :
    ∀ y ∈ t.wires.stored, ∀ y' ∈ t.wires.stored, y.2.1 = y'.2.1 → y.2.2.1.rho = y'.2.2.1.rho ∧ y.2.2.1.t = y'.2.2.1.t := by
  intro y hy y' hy' hn
  obtain ⟨e, he, -, f2, f3, f4, -⟩ := ht.wire.recsOf y hy
  obtain ⟨e', he', -, f2', f3', f4', -⟩ := ht.wire.recsOf y' hy'
  obtain ⟨a, r, hr, hc, hrr, hrt⟩ := stored_rec hkid ht he
  obtain ⟨a', r', hr', hc', hrr', hrt'⟩ := stored_rec hkid ht he'
  have hrep := ht.ledger.oneReport _ _ _ _ _ _ hr hr' (by rw [hc, hc', ← f2, ← f2', hn])
  simp only [Saved.report, Report.mk.injEq] at hrep
  exact ⟨by rw [f3, f3', ← hrr, ← hrr', hrep.2.2.1], by rw [f4, f4', ← hrt, ← hrt', hrep.2.2.2.1]⟩

theorem join_key_all (hkid : ∀ i, k.host (k.host i) = k.host i) {X : Tables} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t)
    {nm kb : Bytes} (hone : ∃ y ∈ t.wires.stored, y.2.1 = nm ∧ kb = List.ofFn y.2.2.1.rho ++ packT y.2.2.1.t) :
    ∀ e ∈ t.wires.stored, e.2.1 = nm → kb = List.ofFn e.2.2.1.rho ++ packT e.2.2.1.t := by
  obtain ⟨y, hy, hyn, hk⟩ := hone
  intro e he hen
  obtain ⟨hr, hT⟩ := wire_key_of_name hkid ht y hy e he (hyn.trans hen.symm)
  rw [hk, hr, hT]

theorem need_join {D B' : Type} {rd : AdmitReads} {X : Tables} {q : PartyQ D B' ApprovalsQ} {dd : Bytes} {tk : Asked} {new : Bool}
    {place : ℕ} {jq : JoinQ} (h : q.admitAny rd X dd tk new = some (place, .join jq, true)) : tk.kind.val = 3 ∧ new = true := by
  have hn := admit_need (any_plain h nofun)
  unfold PartyQ.needOf at hn
  split at hn
  · cases hn
  · obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 hn; cases e
  · obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨nr', -, e'⟩ := Option.map_eq_some_iff.1 e; cases e'
  · rename_i hk; exact ⟨hk, rfl⟩
  · cases hn

theorem join_key_keyFor {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {box : Box} {dd : Bytes} {tk : Asked} {new : Bool} {place : ℕ}
    {need : NeedQ} (htk : taskIn dd = some tk) {rd : AdmitReads}
    (hadm : PartyQ.admitAny rd X { q.party with host := q.party.host.enter box } dd tk new = some (place, need, true))
    {x : TaskOf} (hx : readTask dd = some x) (c : ℕ) :
    ∀ jq, need = .join jq → jq.key = List.ofFn (({ p with calls := c } : Proc G).keyFor true x).1 ++
      packT (({ p with calls := c } : Proc G).keyFor true x).2 := by
  intro jq hn
  subst hn
  have hpt := ((ht.procs h).2 q p hq hp).1
  have fits := (taskIn_eq_some.1 htk).1
  have hxe : x = ⟨tk.kind.val, tk.committee, tk.keyShare.getD [], if tk.kind.val = 3 then tk.new.getD [] else []⟩ := by
    have := readTask_of_taskIn htk; rw [hx] at this; exact Option.some_inj.1 this
  subst hxe
  have hneed := admit_need (any_plain hadm nofun)
  obtain ⟨hk3, -⟩ := need_join hadm
  unfold PartyQ.needOf at hneed
  have hjn : q.party.approvals.joined tk = some jq := by
    split at hneed
    · cases hneed
    · obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 hneed; cases e
    · obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 hneed
      obtain ⟨nr', -, e'⟩ := Option.map_eq_some_iff.1 e; cases e'
    · obtain ⟨jq', hjq', e⟩ := Option.map_eq_some_iff.1 hneed
      simp only [NeedQ.join.injEq] at e; subst e; exact hjq'
    · cases hneed
  unfold ApprovalsQ.joined at hjn
  obtain ⟨pr, hpr, hnew⟩ := Option.bind_eq_some_iff.1 hjn
  obtain ⟨⟨jq', m⟩, hm, e⟩ := Option.map_eq_some_iff.1 hnew
  simp only at e; subst e
  obtain ⟨nm, nw, hrn, hnw, rfl⟩ := pairOf_some hpr
  obtain ⟨-, e0, hl, -, -, hko⟩ := (hpt.mem.joining nm nw (fits.long nm (by simp [hrn])) (fits.long nw (by simp [hnw]))).2 _ _ hm
  have hkf : (({ p with calls := c } : Proc G).keyFor true
      ⟨tk.kind.val, tk.committee, tk.keyShare.getD [], if tk.kind.val = 3 then tk.new.getD [] else []⟩) = (e0.2.2.rho, e0.2.2.t) := by
    simp only [Proc.keyFor, hk3, hrn, hnw, Option.getD_some, hl, if_pos]
    rfl
  rw [hkf]
  unfold keyOf at hko
  split at hko
  · next hx0 =>
    have := Classical.choose_spec hx0
    rw [Option.some_inj.1 hko] at this
    exact this.symm
  · cases hko

theorem start_join_key (hkid : ∀ i, k.host (k.host i) = k.host i) {X : Tables} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t)
    {h : Party G} {q : SignerQ B W} {p : Proc G} (hq : w.proc h = some q) (hp : t.st.procs h = some p) {box : Box}
    {dd : Bytes} {tk : Asked} {new : Bool} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk) {rd : AdmitReads}
    (hadm : PartyQ.admitAny rd X { q.party with host := q.party.host.enter box } dd tk new = some (place, need, true))
    {x : TaskOf} (hx : readTask dd = some x)
    (hjr : new = true → ∃ y ∈ t.wires.stored, y.2.1 = tk.keyShare.getD [] ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).1 = y.2.2.1.rho ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).2 = y.2.2.1.t) :
    ∀ jq, need = .join jq → ∀ e ∈ t.wires.stored, e.2.1 = tk.keyShare.getD [] →
      (∃ x ∈ t.wires.committees, x.2.2 = tk.committee ∧ x.1 = e.2.2.1.committee) → jq.key = List.ofFn e.2.2.1.rho ++ packT e.2.2.1.t := by
  intro jq hn e he hen _
  have hnew : new = true := (need_join (hn ▸ hadm)).2
  obtain ⟨y, hy, hyn, hr, hT⟩ := hjr hnew
  have hkey := join_key_keyFor ht hq hp htk hadm hx (p.calls + 1) jq hn
  refine join_key_all hkid ht ⟨y, hy, hyn, ?_⟩ e he hen
  rw [hkey, hr, hT]

theorem runf_join_key (hkid : ∀ i, k.host (k.host i) = k.host i) {X : Tables} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t)
    {dd : Bytes} {tk : Asked} (htk : taskIn dd = some tk) {j : Party G} {new : Bool} {kr : Key × Vec 6 Fq}
    (hjr : new = true → ∃ y ∈ t.wires.stored, y.2.1 = tk.keyShare.getD [] ∧ kr.1 = y.2.2.1.rho ∧ kr.2 = y.2.2.1.t) :
    ∀ parts task keys, testsOf X t.wires j dd = some (parts, task, keys) → new = true →
      ∀ S key ρ', task = .reshare S key ρ' → kr.1 = key.rho ∧ kr.2 = key.t := by
  intro parts task keys hT hnew S key ρ' htask
  obtain ⟨y, hy, hyn, hr, hTT⟩ := hjr hnew
  obtain ⟨sz, kd, kb, ros, sts, nm, more, ρ, hdec, -, -, hcase⟩ := testsOf_three hT
  have hda := decode_asked htk
  rw [hdec] at hda
  simp only [Option.some.injEq, List.cons.injEq] at hda
  obtain ⟨-, -, -, -, -, hnm', -⟩ := hda
  rcases hcase with ⟨-, -, -, -, -, -, h1, -⟩ | ⟨y2, x2, -, -, -, -, -, h2, -⟩ | ⟨nw, y3, x, ρ3, -, -, hheld, -, -, -, -, h3, -⟩
  · rw [htask] at h1; cases h1
  · rw [htask] at h2; cases h2
  · rw [htask] at h3
    simp only [Task.reshare.injEq] at h3
    obtain ⟨-, rfl, -⟩ := h3
    have hx := List.find?_some hheld
    simp only [decide_eq_true_eq] at hx
    obtain ⟨hr', hT'⟩ := wire_key_of_name hkid ht y hy x (List.mem_of_find?_eq_some hheld) (by rw [hyn, hx.1, hnm'])
    exact ⟨hr.trans hr', hTT.trans hT'⟩
end Refine.MoulinMajorityFull
