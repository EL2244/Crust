import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStep
open _root_.Rust MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem startedProc_keygens' (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).keygens = if x.kind = 1 then p.keygens - 1 else p.keygens := by
  unfold startedProc Proc.spend; split_ifs <;> rfl
theorem startedProc_committee' (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).committee = p.committee := by
  unfold startedProc Proc.spend; split_ifs <;> rfl

theorem filter_erase_not' {γ : Type} [BEq γ] [LawfulBEq γ] (pr : γ → Bool) (l : List γ) (a : γ) (ha : pr a = false) :
    (l.erase a).filter pr = l.filter pr := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb; simp [ha]
    · rw [List.erase_cons_tail (by simpa using hb)]; simp only [List.filter_cons, ih]
theorem startedProc_calls' (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).calls = p.calls := by
  unfold startedProc Proc.spend; split_ifs <;> rfl
theorem admittedQ_approvals' {B W : Type} (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W))
    (h' : Host) : (admittedQ q box tk new c' h').party.approvals =
      if tk.kind = 1 then q.party.approvals else if tk.kind = 3 then q.party.approvals.spend tk new else q.party.approvals := by
  unfold admittedQ PartyQ.spend; split_ifs <;> rfl

theorem lookup_filter_keep {κ ν : Type} [BEq κ] [LawfulBEq κ] (l : List (κ × ν)) (P : κ × ν → Bool) (b : κ)
    (hP : ∀ c ∈ l, c.1 = b → P c = true) : (l.filter P).lookup b = l.lookup b := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have ih' := ih fun c' hc' => hP c' (List.mem_cons_of_mem _ hc')
    by_cases hPc : P c = true
    · rw [List.filter_cons_of_pos hPc]
      simp only [List.lookup]
      split <;> simp_all
    · have hne : c.1 ≠ b := fun e => hPc (hP c List.mem_cons_self e)
      rw [List.filter_cons_of_neg hPc, ih']
      have : (b == c.1) = false := by simpa using fun h0 : b = c.1 => hne h0.symm
      simp [List.lookup, this]
theorem lookup_assoc_spend {κ ν : Type} [BEq κ] [LawfulBEq κ] (l : List (κ × ν)) (a b : κ) (v : ν) :
    (assoc l a v).lookup b = if b = a then some v else l.lookup b := by
  unfold assoc
  by_cases e : b = a
  · subst e; simp [List.lookup]
  · have : (b == a) = false := by simpa using e
    simp only [List.lookup, this, e, if_false]
    exact lookup_filter_keep l _ b fun c _ hc => by rw [hc]; simpa using e

theorem PartyTie.movedE {X : Tables} {D B' : Type} {s : St G} {h : Party G} {p p' : Proc G} {q q' : PartyQ D B' ApprovalsQ}
    (hm : PartyTie X s h p q) (s' : St G) (hs : s'.committees = s.committees ∧ s'.stored = s.stored ∧ s'.pk = s.pk)
    (hr : q'.committee = q.committee ∧ p'.committee = p.committee) (hd : q'.host.sound = q.host.sound ∧ p'.dead = p.dead)
    (hek : q'.host.ek X = q.host.ek X) (hf : q'.host.files = q.host.files) (hk : q'.keyGens = p'.keygens)
    (hh : ∀ nm y, nm.length = 64 → y.length = 64 →
      (q'.approvals.old (digOf nm, digOf y)).elim 0 (·.2) = (p'.resharing.lookup (nm, y)).getD 0 ∧
        ∀ d n, q'.approvals.old (digOf nm, digOf y) = some (d, n) → ∃ n', q.approvals.old (digOf nm, digOf y) = some (d, n'))
    (hj : ∀ nm y, nm.length = 64 → y.length = 64 →
      (q'.approvals.new (digOf nm, digOf y)).elim 0 (·.2) = (p'.joining.lookup (nm, y)).elim 0 (·.1) ∧
        ∀ jq n, q'.approvals.new (digOf nm, digOf y) = some (jq, n) → ∃ n', q.approvals.new (digOf nm, digOf y) = some (jq, n') ∧
          ∀ e, p.joining.lookup (nm, y) = some e → ∃ e', p'.joining.lookup (nm, y) = some e' ∧ e'.2 = e.2) :
    PartyTie X s' h p' q' := by
  have hby : ∀ y, s'.committeeBy y = s.committeeBy y := fun y => by simp only [St.committeeBy, hs.1]
  have hrec : ∀ y nm, q'.keyShareOf X y nm = q.keyShareOf X y nm := fun y nm => by
    simp only [PartyQ.keyShareOf, PartyQ.partyIn, hf, hek]
  obtain ⟨r1, d1, o1, -, hh0, hj0, rc, ro, hm1, la⟩ := hm
  refine ⟨hr.1.trans (r1.trans hr.2.symm), by rw [hd.2, d1, hd.1], by rw [hek, o1, hs.2.2], hk, fun nm y l1 l2 => ?_,
    fun nm y l1 l2 => ?_, fun y nm l1 l2 => ?_, fun y nm r' b hl e => ?_, ?_, fun y ρ d e => ?_⟩
  · obtain ⟨a, b⟩ := hh nm y l1 l2
    refine ⟨a, fun d n e => ?_⟩
    obtain ⟨n', e'⟩ := b d n e
    rw [hby]; exact (hh0 nm y l1 l2).2 d n' e'
  · obtain ⟨a, b⟩ := hj nm y l1 l2
    refine ⟨a, fun jq n e => ?_⟩
    obtain ⟨n', e', he⟩ := b jq n e
    obtain ⟨c1, e0, x1, x2, x3, x4⟩ := (hj0 nm y l1 l2).2 jq n' e'
    obtain ⟨e1, x1', x2'⟩ := he e0 x1
    exact ⟨fun ρ d' hρ => c1 ρ d' (by rw [← hby]; exact hρ), e1, x1', by rw [x2']; exact x2,
      fun ρ d' hρ => x3 ρ d' (by rw [← hby, x2'] at *; exact hρ), by rw [x2']; exact x4⟩
  · rw [hrec, hs.2.1]; exact rc y nm l1 l2
  · rw [hrec] at e; rw [hby]; exact ro y nm r' b hl e
  · rw [hby, hr.1]; exact hm1
  · rw [hby] at e; exact la y ρ d e

theorem startedProc_dead' (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).dead = p.dead := by
  unfold startedProc Proc.spend; split_ifs <;> rfl
theorem startedProc_resharing' (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).resharing = if x.kind = 1 ∨ (x.kind = 2 ∨ x.kind = 4) ∨ new = true then p.resharing else
      assoc p.resharing (x.keyShare, x.new) ((p.resharing.lookup (x.keyShare, x.new)).getD 0 - 1) := by
  unfold startedProc Proc.spend; split_ifs <;> simp_all
theorem startedProc_joining' (p : Proc G) (new : Bool) (x : TaskOf) (j : Party G) (dd : Bytes) (c : ℕ) :
    (startedProc p new x j dd c).joining = if x.kind = 1 ∨ (x.kind = 2 ∨ x.kind = 4) ∨ new = false then p.joining else
      (p.joining.lookup (x.keyShare, x.new)).elim p.joining fun e => assoc p.joining (x.keyShare, x.new) (e.1 - 1, e.2) := by
  unfold startedProc Proc.spend; split_ifs <;> simp_all
theorem admittedQ_party {B W : Type} (q : SignerQ B W) (box : Box) (tk : Asked) (new : Bool) (c' : Chain (DutyQ B W))
    (h' : Host) :
    (admittedQ q box tk new c' h').party.committee = q.party.committee ∧ (admittedQ q box tk new c' h').party.host = h' ∧
      (admittedQ q box tk new c' h').party.keyGens = (if tk.kind = 1 then q.party.keyGens - 1 else q.party.keyGens) ∧
      (admittedQ q box tk new c' h').party.approvals =
        (if tk.kind = 1 then q.party.approvals else if tk.kind = 3 then q.party.approvals.spend tk new else q.party.approvals) := by
  unfold admittedQ PartyQ.spend; split_ifs <;> simp_all

theorem admit_kinds_plain {D B' : Type} {rd : AdmitReads} {X : Tables} {q : PartyQ D B' ApprovalsQ} {t : Asked} {new : Bool}
    {place : ℕ} {need : NeedQ} {b : Bool} (ha : q.admit rd X t new = some (place, need, b)) :
    (t.kind.val = 1 ∧ new = false ∧ need = .key q.committee) ∨ (t.kind.val = 2 ∧ new = false ∧ ∃ r bb, need = .batch r bb) ∨
      (t.kind.val = 3 ∧ new = false ∧ ∃ r bb nr, need = .reshare r bb nr) ∨ (t.kind.val = 3 ∧ new = true ∧ ∃ jq, need = .join jq) := by
  unfold PartyQ.admit at ha
  obtain ⟨need', hn, hrest⟩ := Option.bind_eq_some_iff.1 ha
  have hneed : need' = need := by
    obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.1 hrest
    obtain ⟨pl, -, hpl⟩ := Option.bind_eq_some_iff.1 hx
    split_ifs at hpl
    cases hpl; rfl
  subst hneed
  unfold PartyQ.needOf at hn
  split at hn
  · cases hn; exact Or.inl ⟨by assumption, rfl, rfl⟩
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hn; exact Or.inr (Or.inl ⟨by assumption, rfl, _, _, rfl⟩)
  · obtain ⟨y, -, hy⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨nr, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact Or.inr (Or.inr (Or.inl ⟨by assumption, rfl, _, _, _, rfl⟩))
  · obtain ⟨jq, -, rfl⟩ := Option.map_eq_some_iff.1 hn; exact Or.inr (Or.inr (Or.inr ⟨by assumption, rfl, _, rfl⟩))
  · cases hn

theorem admit_kinds {D B' : Type} {rd : AdmitReads} {X : Tables} {q : PartyQ D B' ApprovalsQ} {dd : Bytes} {t : Asked} {new : Bool}
    {place : ℕ} {need : NeedQ} {b : Bool} (htk : taskIn dd = some t) (ha : q.admitAny rd X dd t new = some (place, need, b)) :
    (t.kind.val = 1 ∧ new = false ∧ need = .key q.committee) ∨
      ((t.kind.val = 2 ∨ t.kind.val = 4) ∧ new = false ∧ ∃ r bb, need = .batch r bb) ∨
      (t.kind.val = 3 ∧ new = false ∧ ∃ r bb nr, need = .reshare r bb nr) ∨ (t.kind.val = 3 ∧ new = true ∧ ∃ jq, need = .join jq) := by
  unfold PartyQ.admitAny at ha
  split at ha
  · next hp =>
    obtain ⟨hf, he⟩ := taskIn_eq_some.1 htk
    rw [← he, packedTask, Asked.decode hf] at hp
    have k4 : t.kind = 4 := by simpa [Asked.parts] using hp
    unfold PartyQ.admitPacked at ha
    split at ha
    · cases ha
    obtain ⟨need', hn, hrest⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.1 hrest
    obtain ⟨pl, -, hpl⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hn
    split at hpl <;> cases hpl
    exact .inr (.inl ⟨.inr (by rw [k4]; rfl), by simpa using ‹¬ new = true›, _, _, rfl⟩)
  · exact (admit_kinds_plain ha).imp_right (Or.imp_left fun h => ⟨.inl h.1, h.2⟩)

theorem oldParty_not_home (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G) (p : Proc G)
    (dd : Bytes) {tk : Asked} (htk : taskIn dd = some tk) {j : Party G}
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } false) = some j)
    (hk3 : tk.kind.val = 3) {nw : Bytes} (hnw : tk.new = some nw)
    (hT1 : T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } false dd j) :
    (G.committee j, nw) ∉ t.held.committees := by
  have hk3' : tk.kind = 3 := Fin.ext hk3
  intro hmem
  obtain ⟨tA, x', ρ, rb, htkA, hx', hρ, -, -, -, -, -, -, -, h3o, -⟩ := hT1
  rw [htk] at htkA; obtain rfl := Option.some_inj.1 htkA
  rw [readTask_of_taskIn htk] at hx'; obtain rfl := Option.some_inj.1 hx'
  obtain ⟨e, ρ', d'', hfe, hρ', hin⟩ := h3o hk3' rfl
  have he : e ∈ t.st.stored := List.mem_of_find?_eq_some hfe
  have hpe := List.find?_some hfe
  simp only [decide_eq_true_eq] at hpe
  have hje : j = e.party := by
    simp only [readTask_of_taskIn htk, Option.bind_some, St.partyFor, St.put] at hj
    simp only [show (tk.kind.val = 1 ∧ ¬ false = true) = False from by simp [hk3], show ((tk.kind.val = 2 ∨ tk.kind.val = 3 ∨ tk.kind.val = 4) ∧ ¬ false = true) = True from by simp [hk3], if_false, if_true] at hj
    have hfe' : t.st.stored.find? (fun x => decide (x.committee = tk.committee ∧ x.called = tk.keyShare.getD [] ∧ x.host = h)) = some e := by
      simpa [St.put] using hfe
    rw [hfe'] at hj; exact (Option.some_inj.1 hj).symm
  subst hje
  simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨hlab, -⟩ := hin
  obtain ⟨rep0, -, -, -, -, -, hro⟩ := ht.ledger.storedRep e he
  rw [ht.committees.duty] at hmem hro
  obtain ⟨y, hy, hy'⟩ := List.mem_map.1 hmem
  obtain ⟨x2, hx2, hx2'⟩ := List.mem_map.1 hro
  simp only [Prod.mk.injEq] at hy' hx2'
  have hw := ht.ledger.committeesOnce (y.1, y.2.1) (by rw [← ht.committees.world]; exact List.mem_map.2 ⟨y, hy, rfl⟩)
    (x2.1, x2.2.1) (by rw [← ht.committees.world]; exact List.mem_map.2 ⟨x2, hx2, rfl⟩) (Or.inl (hy'.1.trans hx2'.1.symm))
  simp only [Prod.mk.injEq] at hw
  have hyx : y.2.2 = x2.2.2 := by rw [ht.committees.hashes y hy, ht.committees.hashes x2 hx2, hw.2]
  have hsame : nw = tk.committee := by rw [← hy'.2, hyx, hx2'.2, hpe.1]
  simp only [hk3, if_true, hnw, Option.getD_some] at hρ'
  rw [hsame, show (t.st.put h { p with calls := p.calls + 1 }).committeeBy tk.committee = t.st.committeeBy tk.committee from rfl] at hρ'
  rw [show (t.st.put h { p with calls := p.calls + 1 }).committeeBy tk.committee = t.st.committeeBy tk.committee from rfl] at hρ
  rw [hρ] at hρ'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some_inj.1 hρ')
  exact lt_irrefl _ hlab

theorem newParty_home (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G) (p : Proc G)
    (dd : Bytes) {tk : Asked} (htk : taskIn dd = some tk) {j : Party G}
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } true) = some j)
    (hk3 : tk.kind.val = 3) {nw : Bytes} (hnw : tk.new = some nw) :
    (G.committee j, nw) ∈ t.held.committees := by
  simp only [readTask_of_taskIn htk, Option.bind_some, St.partyFor, St.put] at hj
  simp only [show (tk.kind.val = 1 ∧ ¬ true = true) = False from by simp, show ((tk.kind.val = 2 ∨ tk.kind.val = 3 ∨ tk.kind.val = 4) ∧ ¬ true = true) = False from by simp,
    show (tk.kind.val = 3 ∧ true = true) = True from by simp [hk3], if_false, if_true, hk3, hnw, Option.getD_some] at hj
  obtain ⟨⟨ρ, dr⟩, hby, hj2⟩ := Option.bind_eq_some_iff.1 hj
  obtain ⟨sn, -, hsa⟩ := Option.bind_eq_some_iff.1 hj2
  have hhome : G.committee j = ρ := by
    have := List.find?_some hsa; simp only [decide_eq_true_eq] at this; exact this.1
  obtain ⟨xr, hxr, hxr'⟩ := Option.map_eq_some_iff.1 hby
  have hxm := List.mem_of_find?_eq_some hxr
  have hxp := List.find?_some hxr
  simp only [decide_eq_true_eq] at hxp
  simp only [Prod.mk.injEq] at hxr'
  rw [ht.committees.duty, hhome, ← hxr'.1, ← hxp]
  exact List.mem_map.2 ⟨xr, hxm, rfl⟩

theorem startSpend_partyTie (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p) (new : Bool) (dd : Bytes)
    (box : Box) (hbox : box.disk = w.disk h) {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x) (hjh : k.host j = h)
    {g : Option (Grant G)} {rr : Report} (hN : StartNeeds k (Tables.of k r d) t.held j dd g rr)
    (hT1 : T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j)
    (c' : Chain (DutyQ B W)) (h' : Host) (hh' : h'.sound = true)
    (hek : h'.ek (Tables.of k r d) = (q.party.host.enter box).ek (Tables.of k r d)) (hfh : h'.files = (q.party.host.enter box).files)
    (s' : St G) (hs' : s'.committees = t.st.committees ∧ s'.stored = t.st.stored ∧ s'.pk = t.st.pk) (hdead : p.dead = false) :
    PartyTie (Tables.of k r d) s' h (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links)
      (admittedQ q box tk new c' h').party := by
  obtain ⟨hpt, -, -, -, hfl⟩ := (ht.procs h).2 q p hq hp
  have hxe := readTask_of_taskIn htk
  rw [hx] at hxe; obtain rfl := Option.some_inj.1 hxe
  have fits := (taskIn_eq_some.1 htk).1
  have hsound : q.party.host.sound = true := by
    have e := hpt.mem.dead; rw [hdead] at e
    cases hs : q.party.host.sound
    · rw [hs] at e; simp at e
    · rfl
  obtain ⟨hqr, hqh, hqk, hqa⟩ := admittedQ_party q box tk new c' h'
  have hm := hpt.mem
  refine PartyTie.movedE hm s' hs' ⟨hqr, startedProc_committee' _ _ _ _ _ _⟩
    ⟨by rw [hqh, hh', hsound], by rw [startedProc_dead']⟩ (by rw [hqh, hek]; rfl)
    (by rw [hqh, hfh]; simp [Host.enter, hbox, hfl]) ?_ ?_ ?_
  · rw [hqk, startedProc_keygens', hm.keygens]
    by_cases hk1 : tk.kind = 1
    · simp [hk1]
    · have h1' : (tk.kind : ℕ) ≠ 1 := fun e => hk1 (Fin.ext e)
      simp [hk1, h1']
  ·
    intro nm y l1 l2
    obtain ⟨a0, b0⟩ := hm.resharing nm y l1 l2
    rw [hqa, startedProc_resharing']
    have ed : ∀ z : Bytes, z.length = 64 → List.ofFn (digOf z) = z := fun z hz => ofFn_fix 64 z hz
    by_cases hcase : tk.kind = 3 ∧ new = false
    · obtain ⟨hk3, rfl⟩ := hcase
      have hk1 : tk.kind ≠ 1 := by rw [hk3]; decide
      obtain ⟨nm0, hnm⟩ : ∃ nm0, tk.keyShare = some nm0 := by
        rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, h3, -⟩ | ⟨h4, -⟩
        · rw [hk3] at h1; cases h1
        · rw [hk3] at h2; cases h2
        · exact Option.isSome_iff_exists.1 h3
        · rw [h4] at hk3; exact absurd hk3 (by decide)
      obtain ⟨nw0, hnw⟩ : ∃ nw0, tk.new = some nw0 := by
        rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨h4, -⟩
        · rw [hk3] at h1; cases h1
        · rw [hk3] at h2; cases h2
        · exact Option.isSome_iff_exists.1 h3
        · rw [h4] at hk3; exact absurd hk3 (by decide)
      have l3 : nm0.length = 64 := fits.long nm0 (by simp [hnm])
      have l4 : nw0.length = 64 := fits.long nw0 (by simp [hnw])
      have hpair : ApprovalsQ.pairOf tk = some (digOf nm0, digOf nw0) := by simp [ApprovalsQ.pairOf, hnm, hnw]
      have hx3 : ¬ ((tk.kind : ℕ) = 1 ∨ ((tk.kind : ℕ) = 2 ∨ (tk.kind : ℕ) = 4) ∨ false = true) := by simp [hk3]
      rw [if_neg hk1, if_pos hk3, if_neg hx3]
      have h33 : ((3 : Fin 256) : ℕ) = 3 := rfl
      simp only [ApprovalsQ.spend, hpair, Bool.false_eq_true, if_false, hk3, if_true, hnm, hnw, Option.getD_some, h33]
      rw [lookup_assoc_spend]
      by_cases he : (nm, y) = (nm0, nw0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simp only [Function.update_self, if_true, Option.getD_some]
        refine ⟨?_, fun d0 n0 e0 => ?_⟩
        · rw [← a0]; cases q.party.approvals.old (digOf nm, digOf y) <;> rfl
        · obtain ⟨e1, h1, h2⟩ := Option.map_eq_some_iff.1 e0
          exact ⟨e1.2, by rw [h1]; cases e1; simp at h2; rw [h2.1]⟩
      · have hne : (digOf nm, digOf y) ≠ (digOf nm0, digOf nw0) := by
          intro e0; apply he
          obtain ⟨e1, e2⟩ := Prod.mk.inj e0
          rw [← ed nm l1, ← ed y l2, ← ed nm0 l3, ← ed nw0 l4, e1, e2]
        rw [Function.update_of_ne hne, if_neg he]
        exact ⟨a0, fun d0 n0 e0 => ⟨n0, e0⟩⟩
    · have hsame : (if tk.kind = 1 then q.party.approvals else if tk.kind = 3 then q.party.approvals.spend tk new
          else q.party.approvals).old = q.party.approvals.old := by
        split_ifs with h1 h3
        · rfl
        · have hn : new = true := by by_contra hn; exact hcase ⟨h3, by simpa using hn⟩
          subst hn; unfold ApprovalsQ.spend; split <;> simp
        · rfl
      have hx : ((tk.kind : ℕ) = 1 ∨ ((tk.kind : ℕ) = 2 ∨ (tk.kind : ℕ) = 4) ∨ new = true) := by
        rcases readTask_kind hx with e | e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (Or.inl e))
        · right; right; by_contra hn; exact hcase ⟨Fin.ext e, by simpa using hn⟩
        · exact Or.inr (Or.inl (Or.inr e))
      rw [hsame, if_pos hx]
      exact ⟨a0, fun d0 n0 e0 => ⟨n0, e0⟩⟩
  ·
    intro nm y l1 l2
    obtain ⟨a0, -⟩ := hm.joining nm y l1 l2
    rw [hqa, startedProc_joining']
    have ed : ∀ z : Bytes, z.length = 64 → List.ofFn (digOf z) = z := fun z hz => ofFn_fix 64 z hz
    by_cases hcase : tk.kind = 3 ∧ new = true
    · obtain ⟨hk3, rfl⟩ := hcase
      have hk1 : tk.kind ≠ 1 := by rw [hk3]; decide
      obtain ⟨nm0, hnm⟩ : ∃ nm0, tk.keyShare = some nm0 := by
        rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, h3, -⟩ | ⟨h4, -⟩
        · rw [hk3] at h1; cases h1
        · rw [hk3] at h2; cases h2
        · exact Option.isSome_iff_exists.1 h3
        · rw [h4] at hk3; exact absurd hk3 (by decide)
      obtain ⟨nw0, hnw⟩ : ∃ nw0, tk.new = some nw0 := by
        rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨h4, -⟩
        · rw [hk3] at h1; cases h1
        · rw [hk3] at h2; cases h2
        · exact Option.isSome_iff_exists.1 h3
        · rw [h4] at hk3; exact absurd hk3 (by decide)
      have l3 : nm0.length = 64 := fits.long nm0 (by simp [hnm])
      have l4 : nw0.length = 64 := fits.long nw0 (by simp [hnw])
      have hpair : ApprovalsQ.pairOf tk = some (digOf nm0, digOf nw0) := by simp [ApprovalsQ.pairOf, hnm, hnw]
      have hx3 : ¬ ((tk.kind : ℕ) = 1 ∨ ((tk.kind : ℕ) = 2 ∨ (tk.kind : ℕ) = 4) ∨ true = false) := by simp [hk3]
      rw [if_neg hk1, if_pos hk3, if_neg hx3]
      have h33 : ((3 : Fin 256) : ℕ) = 3 := rfl
      simp only [ApprovalsQ.spend, hpair, if_true, hk3, hnm, hnw, Option.getD_some, h33]
      by_cases he : (nm, y) = (nm0, nw0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simp only [Function.update_self]
        cases hl : p.joining.lookup (nm, y) with
        | none =>
          simp only [Option.elim, hl]
          rw [hl] at a0
          refine ⟨?_, fun jq n0 e0 => ?_⟩
          · cases hq0 : q.party.approvals.new (digOf nm, digOf y) with
            | none => rfl
            | some e1 => rw [hq0] at a0; simp only [Option.elim] at a0; simp [a0]
          · obtain ⟨e1, h1, h2⟩ := Option.map_eq_some_iff.1 e0
            refine ⟨e1.2, by rw [h1]; cases e1; simp at h2; rw [h2.1], fun e2 he2 => by cases he2⟩
        | some e =>
          simp only [Option.elim, hl]
          rw [lookup_assoc_spend]
          simp only [if_true, Option.elim]
          rw [hl] at a0; simp only [Option.elim] at a0
          refine ⟨?_, fun jq n0 e0 => ?_⟩
          · rw [← a0]; cases q.party.approvals.new (digOf nm, digOf y) <;> rfl
          · obtain ⟨e1, h1, h2⟩ := Option.map_eq_some_iff.1 e0
            refine ⟨e1.2, by rw [h1]; cases e1; simp at h2; rw [h2.1], fun e2 he2 => ?_⟩
            obtain rfl := Option.some_inj.1 he2
            exact ⟨_, rfl, rfl⟩
      · have hne : (digOf nm, digOf y) ≠ (digOf nm0, digOf nw0) := by
          intro e0; apply he
          obtain ⟨e1, e2⟩ := Prod.mk.inj e0
          rw [← ed nm l1, ← ed y l2, ← ed nm0 l3, ← ed nw0 l4, e1, e2]
        rw [Function.update_of_ne hne]
        have hlk : ((p.joining.lookup (nm0, nw0)).elim p.joining fun e => assoc p.joining (nm0, nw0) (e.1 - 1, e.2)).lookup (nm, y) =
            p.joining.lookup (nm, y) := by
          cases p.joining.lookup (nm0, nw0) with
          | none => rfl
          | some e => simp only [Option.elim]; rw [lookup_assoc_spend, if_neg he]
        rw [hlk]
        exact ⟨a0, fun jq n0 e0 => ⟨n0, e0, fun e2 he2 => ⟨e2, he2, rfl⟩⟩⟩
    · have hsame : (if tk.kind = 1 then q.party.approvals else if tk.kind = 3 then q.party.approvals.spend tk new
          else q.party.approvals).new = q.party.approvals.new := by
        split_ifs with h1 h3
        · rfl
        · have hn : new = false := by by_contra hn; exact hcase ⟨h3, by simpa using hn⟩
          subst hn; unfold ApprovalsQ.spend; split <;> simp
        · rfl
      have hx : ((tk.kind : ℕ) = 1 ∨ ((tk.kind : ℕ) = 2 ∨ (tk.kind : ℕ) = 4) ∨ new = false) := by
        rcases readTask_kind hx with e | e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (Or.inl e))
        · right; right; by_contra hn; exact hcase ⟨Fin.ext e, by simpa using hn⟩
        · exact Or.inr (Or.inl (Or.inr e))
      rw [hsame, if_pos hx]
      exact ⟨a0, fun jq n0 e0 => ⟨n0, e0, fun e2 he2 => ⟨e2, he2, rfl⟩⟩⟩

theorem startSpend_grants (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p) (new : Bool) (dd : Bytes)
    (box : Box) (hbox : box.disk = w.disk h) {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x) (hjh : k.host j = h)
    {g : Option (Grant G)} {rr : Report} (hN : StartNeeds k (Tables.of k r d) t.held j dd g rr)
    (hT1 : T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j)
    (c' : Chain (DutyQ B W)) (h' : Host) (d' : Hosts G) (hd' : d' = { afterStart t.held j dd g rr with seen := d'.seen }) :
    ∃ n' ≤ (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links).calls,
      GrantsAre (Tables.of k r d) h d'.grants n' (admittedQ q box tk new c' h').party.approvals := by
  obtain ⟨hpt, -, -, -, -⟩ := (ht.procs h).2 q p hq hp
  obtain ⟨n0, hn0, hga⟩ := hpt.grants
  have hxe := readTask_of_taskIn htk
  rw [hx] at hxe; obtain rfl := Option.some_inj.1 hxe
  have hdec := decode_asked htk
  obtain ⟨hgdef, hapart, -, -⟩ := (startNeeds_iff k hdec g rr).1 hN
  have hdg : d'.grants = g.elim t.held.grants t.held.grants.erase := by rw [hd']; simp only [afterStart, hdec]
  have fits := (taskIn_eq_some.1 htk).1
  have hcl : (startedProc { p with calls := p.calls + 1 } new ⟨tk.kind.val, tk.committee, tk.keyShare.getD [],
      if tk.kind.val = 3 then tk.new.getD [] else []⟩ j dd t.st.links).calls = p.calls + 1 := startedProc_calls' _ _ _ _ _ _
  rw [hcl, hdg, admittedQ_approvals']
  have hfind : ¬ (tk.kind = 2 ∨ tk.kind = 4) → ∃ g1, g = some g1 ∧ g1 ∈ t.held.grants ∧ g1.host = h ∧ g1.r.name = tk.keyShare.getD [] ∧
      g1.joins = decide (¬ (tk.kind = 2 ∨ tk.kind = 4) ∧ (G.committee j, if tk.kind = 3 then tk.more.headD [] else tk.committee) ∈ t.held.committees) ∧
      g1.new = (if tk.kind = 3 then tk.more.headD [] else tk.committee) := by
    intro hk
    rw [if_neg hk] at hgdef
    rcases hapart with h2 | ⟨g1, hg1, -⟩
    · exact absurd h2 hk
    · rw [hgdef] at hg1
      refine ⟨g1, hgdef ▸ hg1, List.mem_of_find?_eq_some hg1, ?_⟩
      have hp1 := List.find?_some hg1
      simp only [decide_eq_true_eq] at hp1
      exact ⟨hp1.1.trans hjh, hp1.2.2.1, hp1.2.1, hp1.2.2.2⟩
  rcases admit_kinds htk hadm with ⟨hk1, hnew, -⟩ | ⟨hk2, hnew, -⟩ | ⟨hk3, hnew, -⟩ | ⟨hk3, hnew, -⟩
  · have hk : ¬ (tk.kind = 2 ∨ tk.kind = 4) := by rintro (e | e) <;> rw [e] at hk1 <;> exact absurd hk1 (by decide)
    have hk1' : tk.kind = 1 := Fin.ext hk1
    obtain ⟨g1, rfl, hg1, hh1, hn1, -, -⟩ := hfind hk
    have hrec : tk.keyShare = none := by
      rcases fits.kind with ⟨-, h1, -⟩ | ⟨h2, -⟩ | ⟨h3, -⟩ | ⟨h4, -⟩
      · exact h1
      · rw [h2] at hk1; simp at hk1
      · rw [h3] at hk1; simp at hk1
      · rw [h4] at hk1; exact absurd hk1 (by decide)
    rw [hrec] at hn1
    refine ⟨n0, by omega, ?_⟩
    simp only [Option.elim, if_pos hk1']
    refine hga.congr ?_
    exact filter_erase_not' _ _ _ (by simp [hn1])
  · have hk : tk.kind = 2 ∨ tk.kind = 4 := hk2.imp Fin.ext Fin.ext
    rw [if_pos hk] at hgdef; subst hgdef
    refine ⟨n0, by omega, ?_⟩
    simp only [Option.elim, show tk.kind ≠ 1 from fun e => by rw [e] at hk2; simp at hk2,
      show tk.kind ≠ 3 from fun e => by rw [e] at hk2; simp at hk2, if_false]
    exact hga
  · have hk : ¬ (tk.kind = 2 ∨ tk.kind = 4) := by rintro (e | e) <;> rw [e] at hk3 <;> exact absurd hk3 (by decide)
    have hk3' : tk.kind = 3 := Fin.ext hk3
    obtain ⟨nm, hnm⟩ : ∃ nm, tk.keyShare = some nm := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, h3, -⟩ | ⟨h4, -⟩
      · rw [h1] at hk3; simp at hk3
      · rw [h2] at hk3; simp at hk3
      · exact Option.isSome_iff_exists.1 h3
      · rw [h4] at hk3; exact absurd hk3 (by decide)
    obtain ⟨nw, hnw⟩ : ∃ nw, tk.new = some nw := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨h4, -⟩
      · rw [h1] at hk3; simp at hk3
      · rw [h2] at hk3; simp at hk3
      · exact Option.isSome_iff_exists.1 h3
      · rw [h4] at hk3; exact absurd hk3 (by decide)
    have lnm : nm.length = 64 := fits.long nm (by simp [hnm])
    have lnw : nw.length = 64 := fits.long nw (by simp [hnw])
    obtain ⟨g1, rfl, hg1, hh1, hn1, hj1, hw1⟩ := hfind hk
    simp only [hk3', if_true, hnw, Asked.more, Option.toList_some, List.singleton_append, List.cons_append, List.headD_cons, hnm, Option.getD_some] at hj1 hw1 hn1
    have ed : ∀ y : Bytes, y.length = 64 → List.ofFn (digOf y) = y := fun y hy => ofFn_fix 64 y hy
    have hpair : ApprovalsQ.pairOf tk = some (digOf nm, digOf nw) := by simp [ApprovalsQ.pairOf, hnm, hnw]
    refine ⟨n0 + 1, by omega, ?_⟩
    simp only [Option.elim, show tk.kind ≠ 1 from fun e => by rw [e] at hk3; simp at hk3, if_false, if_pos hk3']
    refine hga.spend hpair hg1 ⟨hh1, ?_, by rw [ed nm lnm]; exact hn1, by rw [ed nw lnw]; exact hw1⟩
    rw [hj1]
    subst hnew
    have hnot : (G.committee j, nw) ∉ t.held.committees := by
      intro hmem
      obtain ⟨tA, x', ρ, rb, htkA, hx', hρ, -, -, -, -, -, -, -, h3o, -⟩ := hT1
      rw [htk] at htkA; obtain rfl := Option.some_inj.1 htkA
      rw [hx] at hx'; obtain rfl := Option.some_inj.1 hx'
      obtain ⟨e, ρ', d'', hfe, hρ', hin⟩ := h3o hk3' rfl
      have he : e ∈ t.st.stored := List.mem_of_find?_eq_some hfe
      have hpe := List.find?_some hfe
      simp only [decide_eq_true_eq] at hpe
      have hje : j = e.party := by
        simp only [readTask_of_taskIn htk, Option.bind_some, St.partyFor, St.put] at hj
        simp only [show (tk.kind.val = 1 ∧ ¬ false = true) = False from by simp [hk3], show ((tk.kind.val = 2 ∨ tk.kind.val = 3 ∨ tk.kind.val = 4) ∧ ¬ false = true) = True from by simp [hk3], if_false, if_true] at hj
        have hfe' : t.st.stored.find? (fun x => decide (x.committee = tk.committee ∧ x.called = tk.keyShare.getD [] ∧ x.host = h)) = some e := by
          simpa [St.put] using hfe
        rw [hfe'] at hj; exact (Option.some_inj.1 hj).symm
      subst hje
      simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨hlab, -⟩ := hin
      obtain ⟨rep0, -, -, -, -, -, hro⟩ := ht.ledger.storedRep e he
      rw [ht.committees.duty] at hmem hro
      obtain ⟨y, hy, hy'⟩ := List.mem_map.1 hmem
      obtain ⟨x2, hx2, hx2'⟩ := List.mem_map.1 hro
      simp only [Prod.mk.injEq] at hy' hx2'
      have hw := ht.ledger.committeesOnce (y.1, y.2.1) (by rw [← ht.committees.world]; exact List.mem_map.2 ⟨y, hy, rfl⟩)
        (x2.1, x2.2.1) (by rw [← ht.committees.world]; exact List.mem_map.2 ⟨x2, hx2, rfl⟩) (Or.inl (hy'.1.trans hx2'.1.symm))
      simp only [Prod.mk.injEq] at hw
      have hyx : y.2.2 = x2.2.2 := by rw [ht.committees.hashes y hy, ht.committees.hashes x2 hx2, hw.2]
      have hsame : nw = tk.committee := by rw [← hy'.2, hyx, hx2'.2, hpe.1]
      simp only [readTask_of_taskIn htk, hk3, if_true, hnw, Option.getD_some] at hρ'
      rw [hsame, show (t.st.put h { p with calls := p.calls + 1 }).committeeBy tk.committee = t.st.committeeBy tk.committee from rfl] at hρ'
      rw [show (t.st.put h { p with calls := p.calls + 1 }).committeeBy tk.committee = t.st.committeeBy tk.committee from rfl] at hρ
      rw [hρ] at hρ'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some_inj.1 hρ')
      exact lt_irrefl _ hlab
    simp [hnot]
  · have hk : ¬ (tk.kind = 2 ∨ tk.kind = 4) := by rintro (e | e) <;> rw [e] at hk3 <;> exact absurd hk3 (by decide)
    have hk3' : tk.kind = 3 := Fin.ext hk3
    obtain ⟨nm, hnm⟩ : ∃ nm, tk.keyShare = some nm := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, h3, -⟩ | ⟨h4, -⟩
      · rw [h1] at hk3; simp at hk3
      · rw [h2] at hk3; simp at hk3
      · exact Option.isSome_iff_exists.1 h3
      · rw [h4] at hk3; exact absurd hk3 (by decide)
    obtain ⟨nw, hnw⟩ : ∃ nw, tk.new = some nw := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨h4, -⟩
      · rw [h1] at hk3; simp at hk3
      · rw [h2] at hk3; simp at hk3
      · exact Option.isSome_iff_exists.1 h3
      · rw [h4] at hk3; exact absurd hk3 (by decide)
    have lnm : nm.length = 64 := fits.long nm (by simp [hnm])
    have lnw : nw.length = 64 := fits.long nw (by simp [hnw])
    obtain ⟨g1, rfl, hg1, hh1, hn1, hj1, hw1⟩ := hfind hk
    simp only [hk3', if_true, hnw, Asked.more, Option.toList_some, List.singleton_append, List.cons_append, List.headD_cons, hnm, Option.getD_some] at hj1 hw1 hn1
    have ed : ∀ y : Bytes, y.length = 64 → List.ofFn (digOf y) = y := fun y hy => ofFn_fix 64 y hy
    have hpair : ApprovalsQ.pairOf tk = some (digOf nm, digOf nw) := by simp [ApprovalsQ.pairOf, hnm, hnw]
    refine ⟨n0 + 1, by omega, ?_⟩
    simp only [Option.elim, show tk.kind ≠ 1 from fun e => by rw [e] at hk3; simp at hk3, if_false, if_pos hk3']
    refine hga.spend hpair hg1 ⟨hh1, ?_, by rw [ed nm lnm]; exact hn1, by rw [ed nw lnw]; exact hw1⟩
    rw [hj1]
    subst hnew
    have hin : (G.committee j, nw) ∈ t.held.committees := by
      simp only [readTask_of_taskIn htk, Option.bind_some, St.partyFor, St.put] at hj
      simp only [show (tk.kind.val = 1 ∧ ¬ true = true) = False from by simp, show ((tk.kind.val = 2 ∨ tk.kind.val = 3 ∨ tk.kind.val = 4) ∧ ¬ true = true) = False from by simp,
        show (tk.kind.val = 3 ∧ true = true) = True from by simp [hk3], if_false, if_true, hk3, hnw, Option.getD_some] at hj
      obtain ⟨⟨ρ, dr⟩, hby, hj2⟩ := Option.bind_eq_some_iff.1 hj
      obtain ⟨sn, -, hsa⟩ := Option.bind_eq_some_iff.1 hj2
      have hhome : G.committee j = ρ := by
        have := List.find?_some hsa; simp only [decide_eq_true_eq] at this; exact this.1
      obtain ⟨xr, hxr, hxr'⟩ := Option.map_eq_some_iff.1 hby
      have hxm := List.mem_of_find?_eq_some hxr
      have hxp := List.find?_some hxr
      simp only [decide_eq_true_eq] at hxp
      simp only [Prod.mk.injEq] at hxr'
      rw [ht.committees.duty, hhome, ← hxr'.1, ← hxp]
      exact List.mem_map.2 ⟨xr, hxm, rfl⟩
    simp [hk, hin]

theorem startSpend_keyed (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p) (new : Bool) (dd : Bytes)
    (box : Box) (hbox : box.disk = w.disk h) {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x) (hjh : k.host j = h)
    {g : Option (Grant G)} {rr : Report} (hN : StartNeeds k (Tables.of k r d) t.held j dd g rr)
    (hT1 : T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j)
    (d' : Hosts G) (hd' : d' = { afterStart t.held j dd g rr with seen := d'.seen }) :
    (d'.grants.filter fun g => g.host = h ∧ g.r.name = []).length =
        (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links).keygens ∧
      ∀ g ∈ d'.grants, g.host = h → g.r.name = [] → g.joins = true ∧
        g.new = hashOf (Tables.of k r d) (startedProc { p with calls := p.calls + 1 } new x j dd t.st.links).committee ∧ g.apart ∧
          g.r = ⟨[], [], 0, 0, []⟩ := by
  obtain ⟨hpt, -, -, -, -⟩ := (ht.procs h).2 q p hq hp
  have hxe := readTask_of_taskIn htk
  rw [hx] at hxe; obtain rfl := Option.some_inj.1 hxe
  have hdec := decode_asked htk
  obtain ⟨hgdef, hapart, -, -⟩ := (startNeeds_iff k hdec g rr).1 hN
  have hdg : d'.grants = g.elim t.held.grants t.held.grants.erase := by rw [hd']; simp only [afterStart, hdec]
  have hsub : ∀ g0 ∈ d'.grants, g0 ∈ t.held.grants := by
    intro g0 hg0; rw [hdg] at hg0
    cases g with
    | none => simpa using hg0
    | some g1 => exact List.mem_of_mem_erase (by simpa using hg0)
  refine ⟨?_, fun g0 hg0 hh0 hn0 => by rw [startedProc_committee']; exact hpt.keyed.2 g0 (hsub g0 hg0) hh0 hn0⟩
  rw [startedProc_keygens', ← hpt.keyed.1, hdg]
  have fits := (taskIn_eq_some.1 htk).1
  have hlen : ∀ (l : List (Grant G)) (a : Grant G), a ∈ l →
      ((l.erase a).filter fun g => decide (g.host = h ∧ g.r.name = [])).length =
        (l.filter fun g => decide (g.host = h ∧ g.r.name = [])).length - if a.host = h ∧ a.r.name = [] then 1 else 0 := by
    intro l a ha
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_erase]
    congr 1; simp [ha]
  have hfind : ¬ (tk.kind = 2 ∨ tk.kind = 4) → ∃ g1, g = some g1 ∧ g1 ∈ t.held.grants ∧ g1.host = h ∧ g1.r.name = tk.keyShare.getD [] := by
    intro hk
    rw [if_neg hk] at hgdef
    rcases hapart with h2 | ⟨g1, hg1, -⟩
    · exact absurd h2 hk
    · rw [hgdef] at hg1
      refine ⟨g1, hgdef ▸ hg1, List.mem_of_find?_eq_some hg1, ?_⟩
      have hp1 := List.find?_some hg1
      simp only [decide_eq_true_eq] at hp1
      exact ⟨hp1.1.trans hjh, hp1.2.2.1⟩
  rcases admit_kinds htk hadm with ⟨hk1, hnew, -⟩ | ⟨hk2, hnew, -⟩ | ⟨hk3, hnew, -⟩ | ⟨hk3, hnew, -⟩
  · have hk : ¬ (tk.kind = 2 ∨ tk.kind = 4) := by rintro (e | e) <;> rw [e] at hk1 <;> exact absurd hk1 (by decide)
    obtain ⟨g1, rfl, hg1, hh1, hn1⟩ := hfind hk
    have hrec : tk.keyShare = none := by
      rcases fits.kind with ⟨-, h1, -⟩ | ⟨h2, -⟩ | ⟨h3, -⟩ | ⟨h4, -⟩
      · exact h1
      · rw [h2] at hk1; simp at hk1
      · rw [h3] at hk1; simp at hk1
      · rw [h4] at hk1; exact absurd hk1 (by decide)
    rw [hrec] at hn1
    simp only [Option.elim, hlen _ _ hg1, hh1, hn1, Option.getD_none, and_self, if_true, hk1]
  · have hk : tk.kind = 2 ∨ tk.kind = 4 := hk2.imp Fin.ext Fin.ext
    rw [if_pos hk] at hgdef; subst hgdef
    rw [if_neg (show ¬ tk.kind.val = 1 by omega)]; rfl
  all_goals
    have hk : ¬ (tk.kind = 2 ∨ tk.kind = 4) := by rintro (e | e) <;> rw [e] at hk3 <;> exact absurd hk3 (by decide)
    obtain ⟨g1, rfl, hg1, hh1, hn1⟩ := hfind hk
    have hnm : g1.r.name ≠ [] := by
      obtain ⟨nm, hnm⟩ : ∃ nm, tk.keyShare = some nm := by
        rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, h3, -⟩ | ⟨h4, -⟩
        · rw [h1] at hk3; simp at hk3
        · rw [h2] at hk3; simp at hk3
        · exact Option.isSome_iff_exists.1 h3
        · rw [h4] at hk3; exact absurd hk3 (by decide)
      have hl := fits.long nm (by simp [hnm])
      rw [hn1, hnm]; intro e; simp only [Option.getD_some] at e; rw [e] at hl; simp at hl
    simp only [Option.elim, hlen _ _ hg1, hnm, and_false, if_false, Nat.sub_zero, hk3]
    rfl

theorem startSpend_traceOf (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p) (new : Bool) (dd : Bytes)
    (box : Box) (hbox : box.disk = w.disk h) {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x) (hjh : k.host j = h)
    {g : Option (Grant G)} {rr : Report} (hN : StartNeeds k (Tables.of k r d) t.held j dd g rr)
    (hT1 : T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j)
    (d' : Hosts G) (hd' : d' = { afterStart t.held j dd g rr with seen := d'.seen }) (τ : Trace G)
    (hτ : d'.traces = t.held.traces ++ [τ])
    (hkeyrep : ∀ g ∈ t.held.grants, g.host = h → g.r.name = [] → g.r = ⟨[], [], 0, 0, []⟩)
    (hjoinrep : ∀ nm y e, nm.length = 64 → p.joining.lookup (nm, y) = some e → ∀ g ∈ t.held.grants, g.host = h →
      g.joins = true → g.r.name = nm → g.new = y →
      g.r.committee = e.2.2.committee ∧ g.r.name = e.2.2.name ∧ g.r.rho = e.2.2.rho ∧ g.r.t = e.2.2.t) :
    TraceOf τ (startedRun { p with calls := p.calls + 1 } new x j dd t.st.links) := by
  obtain ⟨hpt, -, -, -, -⟩ := (ht.procs h).2 q p hq hp
  have hxe := readTask_of_taskIn htk
  rw [hx] at hxe; obtain rfl := Option.some_inj.1 hxe
  have hdec := decode_asked htk
  obtain ⟨hgdef, hapart, hrr, hrr4⟩ := (startNeeds_iff k hdec g rr).1 hN
  have fits := (taskIn_eq_some.1 htk).1
  rw [hd'] at hτ
  simp only [afterStart, hdec] at hτ
  have hτ2 := List.append_cancel_left hτ
  simp only [List.cons.injEq, and_true] at hτ2
  subst hτ2
  have hfind : ¬ (tk.kind = 2 ∨ tk.kind = 4) → ∃ g1, g = some g1 ∧ g1 ∈ t.held.grants ∧ g1.host = h ∧ g1.r.name = tk.keyShare.getD [] ∧
      g1.joins = decide (¬ (tk.kind = 2 ∨ tk.kind = 4) ∧ (G.committee j, if tk.kind = 3 then tk.more.headD [] else tk.committee) ∈ t.held.committees) ∧
      g1.new = (if tk.kind = 3 then tk.more.headD [] else tk.committee) := by
    intro hk
    rw [if_neg hk] at hgdef
    rcases hapart with h2 | ⟨g1, hg1, -⟩
    · exact absurd h2 hk
    · rw [hgdef] at hg1
      refine ⟨g1, hgdef ▸ hg1, List.mem_of_find?_eq_some hg1, ?_⟩
      have hp1 := List.find?_some hg1
      simp only [decide_eq_true_eq] at hp1
      exact ⟨hp1.1.trans hjh, hp1.2.2.1, hp1.2.1, hp1.2.2.2⟩
  have hwire : ∀ p' x', (startedRun p' new x' j dd t.st.links).wire = (startedRun p' new x' j dd t.st.links).round :=
    fun _ _ => RunOf.wire_of_not _ fun z => Bool.false_ne_true z.2
  unfold TraceOf
  rw [hwire]
  unfold startedRun
  rcases admit_kinds htk hadm with ⟨hk1, hnew, -⟩ | ⟨hk2, hnew, -⟩ | ⟨hk3, hnew, -⟩ | ⟨hk3, hnew, -⟩
  · subst hnew
    have hk1' : tk.kind = 1 := Fin.ext hk1
    have hk : ¬ (tk.kind = 2 ∨ tk.kind = 4) := by rintro (e | e) <;> rw [e] at hk1 <;> exact absurd hk1 (by decide)
    obtain ⟨g1, rfl, hg1, hh1, hn1, hj1, -⟩ := hfind hk
    have hrec : tk.keyShare = none := by
      rcases fits.kind with ⟨-, h1, -⟩ | ⟨h2, -⟩ | ⟨h3, -⟩ | ⟨h4, -⟩
      · exact h1
      · rw [h2] at hk1; simp at hk1
      · rw [h3] at hk1; simp at hk1
      · rw [h4] at hk1; exact absurd hk1 (by decide)
    rw [hrec] at hn1
    have hkey := hpt.keyed.2 g1 hg1 hh1 hn1
    have hjt : decide (¬ (tk.kind = 2 ∨ tk.kind = 4) ∧ (G.committee j, if tk.kind = 3 then tk.more.headD [] else tk.committee) ∈ t.held.committees) = true := by
      rw [← hj1]; exact hkey.1
    rw [hjt] at hrr
    simp only [if_true, Option.map_some, Option.some.injEq] at hrr
    have hrep := hkeyrep g1 hg1 hh1 hn1
    subst hrr
    refine ⟨rfl, rfl, fun h5 => by simp [hk1] at h5, fun _ => ⟨by simp [hdec], rfl, rfl, by simp [hk1', hk1], ?_⟩, fun _ => ?_,
      fun h2 => by simp [hk1] at h2⟩
    · rw [hjt]; simp [hk1]
    · simp only [hrep, RunOf.storedUnder, Proc.keyFor, hk1, Bool.false_eq_true, if_false, if_true]
      simp [show tk.kind ≠ 3 from fun e => by rw [e] at hk1; simp at hk1]
  · subst hnew
    rcases hk2 with hk2 | hk2 <;> have hk2' := Fin.ext (a := tk.kind) (b := ⟨_, hk2 ▸ tk.kind.isLt⟩) hk2
    all_goals
      refine ⟨rfl, rfl, fun h5 => by simp [hk2] at h5, fun _ => ⟨by simp [hdec], rfl, rfl, by simp [hk2', hk2], by simp [hk2', hk2]⟩,
        fun h14 => by simp [hk2] at h14, fun _ => ?_⟩
      have hname := (hrr4 (fun e => by rw [e] at hk2; exact absurd hk2 (by decide))).2.1
      simp only [hname, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
  ·
    subst hnew
    have hk3' : tk.kind = 3 := Fin.ext hk3
    obtain ⟨nw, hnw⟩ : ∃ nw, tk.new = some nw := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨h4, -⟩
      · rw [h1] at hk3; simp at hk3
      · rw [h2] at hk3; simp at hk3
      · exact Option.isSome_iff_exists.1 h3
      · rw [h4] at hk3; exact absurd hk3 (by decide)
    have hnot := oldParty_not_home k N fin out last pq r d n hist w t ht h p dd htk hj hk3 hnw hT1
    refine ⟨rfl, rfl, fun h5 => by simp [hk3] at h5, fun _ => ⟨by simp [hdec], rfl, rfl, by simp [hk3', hk3], ?_⟩,
      fun h14 => by simp [hk3] at h14, fun h2 => by simp [hk3] at h2⟩
    simp [hk3', hk3, hnw, hnot, Asked.more]
  ·
    subst hnew
    have hk3' : tk.kind = 3 := Fin.ext hk3
    have hk : ¬ (tk.kind = 2 ∨ tk.kind = 4) := by rintro (e | e) <;> rw [e] at hk3 <;> exact absurd hk3 (by decide)
    obtain ⟨nm, hnm⟩ : ∃ nm, tk.keyShare = some nm := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, h3, -⟩ | ⟨h4, -⟩
      · rw [h1] at hk3; simp at hk3
      · rw [h2] at hk3; simp at hk3
      · exact Option.isSome_iff_exists.1 h3
      · rw [h4] at hk3; exact absurd hk3 (by decide)
    obtain ⟨nw, hnw⟩ : ∃ nw, tk.new = some nw := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨h4, -⟩
      · rw [h1] at hk3; simp at hk3
      · rw [h2] at hk3; simp at hk3
      · exact Option.isSome_iff_exists.1 h3
      · rw [h4] at hk3; exact absurd hk3 (by decide)
    have hin := newParty_home k N fin out last pq r d n hist w t ht h p dd htk hj hk3 hnw
    obtain ⟨g1, rfl, hg1, hh1, hn1, hj1, hw1⟩ := hfind hk
    simp only [hk3', if_true, hnw, hnm, Asked.more, Option.toList_some, List.singleton_append, List.cons_append, List.headD_cons, Option.getD_some] at hj1 hw1 hn1
    have hjt : decide (¬ (tk.kind = 2 ∨ tk.kind = 4) ∧ (G.committee j, if tk.kind = 3 then tk.more.headD [] else tk.committee) ∈ t.held.committees) = true := by
      simp [hk, hk3', hnw, hin, Asked.more]
    rw [hjt] at hrr
    simp only [if_true, Option.map_some, Option.some.injEq] at hrr
    subst hrr
    have happ' := happ
    simp only [Proc.Approves, hk3, show (3 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 2 from by decide, if_false, if_true, hnm, hnw,
      Option.getD_some] at happ'
    obtain ⟨e, he⟩ : ∃ e, p.joining.lookup (nm, nw) = some e := by
      cases hl : p.joining.lookup (nm, nw) with
      | none => rw [hl] at happ'; simp at happ'
      | some e => exact ⟨e, rfl⟩
    have hrep := hjoinrep nm nw e (fits.long nm (by simp [hnm])) he g1 hg1 hh1 (by rw [hj1]; simp [hk, hin]) hn1 hw1
    refine ⟨rfl, rfl, fun h5 => by simp at h5, fun _ => ⟨by simp [hdec], rfl, rfl, by simp [hk3'], by simp [hk, hk3', hnw, hin, Asked.more]⟩, fun _ => ?_,
      fun h2 => by simp at h2⟩
    refine ⟨?_, ?_, ?_, by simp [hn1, hnm]⟩ <;>
      (simp only [RunOf.storedUnder, Proc.keyFor, if_true, hrep.2.2.1, hrep.2.2.2, hnm, hnw, hk3, Option.getD_some, he, Option.elim]
       try simp [hk3', hnw, Asked.more])

end Refine.MoulinMajorityFull
