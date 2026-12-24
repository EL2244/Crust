import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.StreamHash
open _root_.Rust MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G)
  (pq : QParts B W)

theorem put_put (s : St G) (h : Party G) (p p' : Proc G) : (s.put h p).put h p' = s.put h p' := by
  simp [St.put, Function.update_idem]

theorem PartyTie.moved {X : Tables} {D B' : Type} {s : St G} {h : Party G} {p p' : Proc G} {q q' : PartyQ D B' ApprovalsQ}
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
    obtain ⟨x0, e', x1, x2, x3, x4⟩ := b jq n e
    exact ⟨fun ρ d' hr => x0 ρ d' (by rw [← hby]; exact hr), e', x1, x2, fun ρ d' hr => x3 ρ d' (by rw [← hby]; exact hr), x4⟩
  · rw [hrec, hs.2.1]; exact rc y nm l1 l2
  · rw [hrec] at e; rw [hby]; exact ro y nm r' b hy e
  · rw [hby, hr.1]; exact hm1
  · rw [hby] at e; exact la y ρ d e

theorem has_iff_disk {X : Tables} {s : St G} {d : Hosts G} {h : Party G} {disk : Dig → Option Bytes}
    (hD : DiskTied k X s d h disk) (y : Bytes) (hy : y.length = 64) : s.Has h y ↔ (disk (fix 64 y)).isSome := by
  constructor
  · rintro ⟨e, he, e1, e2⟩
    obtain ⟨a, b, ea, eb⟩ := hD.ofStored e he e2
    rw [← e1, ← ea, fix_ofFn, eb]; rfl
  · intro hs
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨e, he, e1, -, e3, -⟩ := hD.toStored _ b hb
    exact ⟨e, he, by rw [e3, ofFn_fix 64 y hy], e1⟩

theorem read_iff_has {X : Tables} {s : St G} {d : Hosts G} {h : Party G} {disk : Dig → Option Bytes}
    (hD : DiskTied k X s d h disk) (y : Bytes) : Hosts.read k d h y ≠ none ↔ s.Has h y := by
  constructor
  · intro hr
    obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 hr
    have hm := List.mem_of_find?_eq_some hy'
    have hp := List.find?_some hy'
    simp only [decide_eq_true_eq] at hp
    obtain ⟨e, he, -, e2, e3⟩ := hD.ofDuty y' hm hp.1
    exact ⟨e, he, by rw [e2, hp.2], e3⟩
  · rintro ⟨e, he, e1, e2⟩ hn
    obtain ⟨a, b, ea, eb⟩ := hD.ofStored e he e2
    obtain ⟨e', -, -, hk, e4, r', -, hr, -, -, hdisk⟩ := hD.toStored a b eb
    rw [Hosts.read, List.find?_eq_none] at hn
    refine hn _ hdisk ?_
    simp only [decide_eq_true_eq]
    exact ⟨hk, by show hashOf X r'.committee = y; rw [hr, e4, ea, e1]⟩

theorem grants_key {X : Tables} {h h' : Party G} {gs : List (Grant G)} {n : ℕ} {q : ApprovalsQ} (y : Bytes)
    (hg : GrantsAre X h' gs n q) :
    GrantsAre X h' (⟨h, true, ⟨[], [], 0, 0, []⟩, y, True⟩ :: gs.filter fun g => ¬ (g.host = h ∧ g.r.«name» = [] ∧ g.new ≠ y)) n q := by
  refine hg.congr ?_
  rw [List.filter_cons, List.filter_filter]
  simp only [List.length_nil, OfNat.zero_ne_ofNat, and_false, decide_false, Bool.false_eq_true, if_false]
  refine List.filter_congr fun g _ => ?_
  by_cases e : g.r.«name».length = 64
  · have : g.r.«name» ≠ [] := fun h0 => by simp [h0] at e
    simp [e, this]
  · simp [e]

theorem files_same (L : Ledger G) (e : Logged G) (hd : L.disks e.host = e.disk) : L.files e = L := by
  obtain ⟨ap, gr, ru, sp, op, wa, vo, di, wr⟩ := L
  simp only [Ledger.files] at hd ⊢
  simp only [Ledger.mk.injEq, true_and]
  refine ⟨by rw [← hd]; exact Function.update_eq_self _ _, ?_⟩
  funext h' a
  by_cases e1 : h' = e.host
  · rw [e1, Function.update_self, hd]; cases e.disk a <;> simp
  · simp only [Function.update_of_ne e1]
theorem ledger_approveKey (X : Tables) (L : Ledger G) (e : Logged G) (he : e.call = .approveKey) (hd : L.disks e.host = e.disk) :
    (Ledger.step X L e).opened = L.opened ∧ (Ledger.step X L e).spent = L.spent ∧ (Ledger.step X L e).vouched = L.vouched ∧
      (Ledger.step X L e).runs = L.runs ∧ (Ledger.step X L e).sessions = L.sessions ∧ (Ledger.step X L e).wrote = L.wrote ∧
      (Ledger.step X L e).disks = L.disks ∧ (Ledger.step X L e).approved = L.approved := by
  simp only [Ledger.step, he, files_same L e hd]; split_ifs <;> simp

theorem ledgerTied_approveKey {X : Tables} {pq : QParts B W} {s s' : St G} {d d' : Hosts G} {st : State G}
    {w : World (partyQ (G := G) pq) X} {h : Party G} {q' : SignerQ B W} {z : Shown} (hL : LedgerTied k X s d st w)
    (hz : ∀ rb, z ≠ .report rb) (hf : q'.party.host.files = w.disk h) (hs : s'.stored = s.stored)
    (hd : d'.opened = d.opened ∧ d'.spent = d.spent ∧ d'.vouched = d.vouched) (hdk : d'.disk = d.disk)
    (hdr : d'.committees = d.committees) (hfit : Fit (w.disk h))
    (hsp : ∀ h p, s'.procs h = some p → ∃ p0, s.procs h = some p0 ∧ (∀ x ∈ p.approved, x ∈ p0.approved) ∧
      (∀ b rd, p.ready.lookup b = some rd → p0.ready.lookup b = some rd) ∧ p.number = p0.number)
    (hgr : ∀ h', (w.take h .approveKey (.ok (z, q'))).2.proc h' ≠ none →
      ((w.take h .approveKey (.ok (z, q'))).2.ledger.grants.filter fun x =>
        x.1 = h' ∧ x.2.1 = ((w.take h .approveKey (.ok (z, q'))).2.started h').1).map (·.2.2) =
      (d'.grants.filter (·.host = h')).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant'))
    (hsr : ∀ x ∈ s.committees, x ∈ s'.committees := by intro x hx; exact hx) :
    LedgerTied k X s' d' st (w.take h .approveKey (.ok (z, q'))).2 := by
  rw [take_keep w h _ z q' hf hfit] at hgr ⊢
  have hl := ledger_cons w { w with
    proc := update w.proc h (some q'), calls := update w.calls h (w.calls h + 1),
    log := ⟨h, (w.started h).1, (w.started h).2, .approveKey, z, w.disk h⟩ :: w.log } _ rfl
  obtain ⟨a, b, c, e, f, g, i, j⟩ := ledger_approveKey X w.ledger ⟨h, (w.started h).1, (w.started h).2, .approveKey, z, w.disk h⟩ rfl
    (congrFun hL.disks h)
  have hap := aprr_of (w' := { w with
    proc := update w.proc h (some q'), calls := update w.calls h (w.calls h + 1),
    log := ⟨h, (w.started h).1, (w.started h).2, .approveKey, z, w.disk h⟩ :: w.log }) hL hsp (by rw [hl, j]) (by rw [hl, e]) rfl hsr
  exact hL.congr rfl rfl (by rw [hl, a]) (by rw [hl, b]) (by rw [hl, c]) (by rw [hl, e]) (by rw [hl, f]) (by rw [hl, g])
    (by rw [hl, i]) hs hd.1 hd.2.1 hd.2.2 hdk hdr hgr hap.1 hap.2

theorem take_keep_fst {X : Tables} {pq : QParts B W} (w : World (partyQ (G := G) pq) X) (h : Party G) (x : Public) (z : Shown)
    (q' : SignerQ B W) (hf : q'.party.host.files = w.disk h) (hfit : Fit (w.disk h)) : (w.take h x (.ok (z, q'))).1 = z := by
  rw [take_keep w h x z q' hf hfit]

theorem map_filter_eq {A C : Type} (f : A → C) (l : List A) (P : A → Bool) (Q : C → Bool) (h : ∀ a ∈ l, P a = Q (f a)) :
    (l.filter P).map f = (l.map f).filter Q := by
  rw [List.filter_map]; congr 1; exact List.filter_congr fun a ha => by simp [h a ha]

theorem filter_comm {A : Type} (l : List A) (P Q : A → Bool) : (l.filter P).filter Q = (l.filter Q).filter P := by
  rw [List.filter_filter, List.filter_filter]; congr 1; funext x; exact Bool.and_comm _ _

theorem grants_key_ledger {L : Ledger G} {gs : List (Grant G)} {h : Party G} {pn : ℕ} {y : Bytes}
    (started : Party G → ℕ × Bytes) (procs : Party G → Prop)
    (hold : ∀ h', procs h' → (L.grants.filter fun x => x.1 = h' ∧ x.2.1 = (started h').1).map (·.2.2) =
      (gs.filter (·.host = h')).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant'))
    (hpn : (started h).1 = pn) :
    ∀ h', procs h' → ((((h, pn, (⟨true, [], [], y, 0, 0⟩ : Grant')) :: L.grants.filter fun x => ¬ (x.1 = h ∧ x.2.2.called = [] ∧ x.2.2.new ≠ y)).filter
        fun x => x.1 = h' ∧ x.2.1 = (started h').1).map (·.2.2)) =
      (((⟨h, true, ⟨[], [], 0, 0, []⟩, y, True⟩ : Grant G) :: gs.filter fun g => ¬ (g.host = h ∧ g.r.«name» = [] ∧ g.new ≠ y)).filter
        (·.host = h')).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant') := by
  intro h' hp'
  have e := hold h' hp'
  rw [List.filter_cons, List.filter_cons, filter_comm, filter_comm gs]
  by_cases eh : h' = h
  · subst eh
    have c1 : decide (h' = h' ∧ pn = (started h').1) = true := by simp [hpn]
    have c2 : decide ((⟨h', true, ⟨[], [], 0, 0, []⟩, y, True⟩ : Grant G).host = h') = true := by simp
    rw [if_pos c1, if_pos c2, List.map_cons, List.map_cons]
    congr 1
    have e1 := map_filter_eq (fun x : Party G × ℕ × Grant' => x.2.2)
      (L.grants.filter fun x => decide (x.1 = h' ∧ x.2.1 = (started h').1))
      (fun x => decide ¬ (x.1 = h' ∧ x.2.2.called = [] ∧ x.2.2.new ≠ y)) (fun x : Grant' => decide ¬ (x.called = [] ∧ x.new ≠ y))
      (fun a ha => by have := (List.mem_filter.1 ha).2; simp only [decide_eq_true_eq] at this; simp [this.1])
    have e2 := map_filter_eq (fun g : Grant G => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant'))
      (gs.filter fun g => decide (g.host = h')) (fun g => decide ¬ (g.host = h' ∧ g.r.«name» = [] ∧ g.new ≠ y))
      (fun x : Grant' => decide ¬ (x.called = [] ∧ x.new ≠ y))
      (fun g hg => by have := (List.mem_filter.1 hg).2; simp only [decide_eq_true_eq] at this; simp [this])
    rw [e1, e2, e]
  · have c1 : decide (h = h' ∧ pn = (started h').1) = false := by simp [Ne.symm eh]
    have c2 : decide ((⟨h, true, ⟨[], [], 0, 0, []⟩, y, True⟩ : Grant G).host = h') = false := by simp [Ne.symm eh]
    rw [if_neg (by simp [c1]), if_neg (by simp [c2])]
    rw [List.filter_congr (p := fun x => decide ¬ (x.1 = h ∧ x.2.2.called = [] ∧ x.2.2.new ≠ y)) (q := fun _ => true)
        (l := L.grants.filter fun x => decide (x.1 = h' ∧ x.2.1 = (started h').1)) (fun x hx => by
          have := (List.mem_filter.1 hx).2; simp only [decide_eq_true_eq] at this; simp [this.1, eh]),
      List.filter_congr (p := fun g => decide ¬ (g.host = h ∧ g.r.«name» = [] ∧ g.new ≠ y)) (q := fun _ => true)
        (l := gs.filter fun g => decide (g.host = h')) (fun g hg => by
          have := (List.mem_filter.1 hg).2; simp only [decide_eq_true_eq] at this; simp [this, eh]),
      List.filter_true, List.filter_true]
    exact e

theorem ledger_approveKey_false (X : Tables) (L : Ledger G) (e : Logged G) (he : e.call = .approveKey)
    (hd : L.disks e.host = e.disk) (hz : e.shown ≠ .word true) : (Ledger.step X L e).grants = L.grants := by
  simp only [Ledger.step, he, files_same L e hd]; simp [hz]

theorem grants_quiet {X : Tables} {pq : QParts B W} {s : St G} {d : Hosts G} {st : State G}
    {w : World (partyQ (G := G) pq) X} {h : Party G} {q q' : SignerQ B W} (hL : LedgerTied k X s d st w)
    (hq : w.proc h = some q) (hf : q'.party.host.files = w.disk h) (hfit : Fit (w.disk h)) :
    ∀ h', (w.take h .approveKey (.ok (.word false, q'))).2.proc h' ≠ none →
      ((w.take h .approveKey (.ok (.word false, q'))).2.ledger.grants.filter fun x =>
        x.1 = h' ∧ x.2.1 = ((w.take h .approveKey (.ok (.word false, q'))).2.started h').1).map (·.2.2) =
      (d.grants.filter (·.host = h')).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant') := by
  rw [take_keep w h _ _ q' hf hfit]
  refine grants_congr hL ?_ rfl rfl ?_
  · rw [ledger_cons w _ _ rfl]
    exact ledger_approveKey_false X w.ledger _ rfl (congrFun hL.disks h) (by simp)
  · intro h' hh'
    by_cases e : h' = h
    · rw [e, hq]; exact Option.some_ne_none _
    · simpa [update_of_ne e] using hh'

theorem ledger_approveKey_true (X : Tables) (L : Ledger G) (e : Logged G) (he : e.call = .approveKey)
    (hd : L.disks e.host = e.disk) (hz : e.shown = .word true) : (Ledger.step X L e).grants =
      (e.host, e.proc, (⟨true, [], [], hashOf X e.committee, 0, 0⟩ : Grant')) ::
        L.grants.filter fun x => ¬ (x.1 = e.host ∧ x.2.2.called = [] ∧ x.2.2.new ≠ hashOf X e.committee) := by
  simp only [Ledger.step, he, files_same L e hd, hz]; simp

theorem grants_true {X : Tables} {pq : QParts B W} {s : St G} {d : Hosts G} {st : State G}
    {w : World (partyQ (G := G) pq) X} {h : Party G} {q q' : SignerQ B W} (hL : LedgerTied k X s d st w)
    (hq : w.proc h = some q) (hf : q'.party.host.files = w.disk h) (hfit : Fit (w.disk h)) :
    ∀ h', (w.take h .approveKey (.ok (.word true, q'))).2.proc h' ≠ none →
      ((w.take h .approveKey (.ok (.word true, q'))).2.ledger.grants.filter fun x =>
        x.1 = h' ∧ x.2.1 = ((w.take h .approveKey (.ok (.word true, q'))).2.started h').1).map (·.2.2) =
      (((⟨h, true, ⟨[], [], 0, 0, []⟩, hashOf X (w.started h).2, True⟩ : Grant G) ::
        d.grants.filter fun g => ¬ (g.host = h ∧ g.r.«name» = [] ∧ g.new ≠ hashOf X (w.started h).2)).filter
          (·.host = h')).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant') := by
  rw [take_keep w h _ _ q' hf hfit]
  intro h' hh'
  rw [ledger_cons w _ _ rfl, ledger_approveKey_true X w.ledger _ rfl (congrFun hL.disks h) rfl]
  refine grants_key_ledger w.started (fun h' => w.proc h' ≠ none) (fun h' hp' => hL.grants h' hp') rfl h' ?_
  by_cases e : h' = h
  · rw [e, hq]; exact Option.some_ne_none _
  · simpa [update_of_ne e] using hh'

end Refine.MoulinMajorityFull
