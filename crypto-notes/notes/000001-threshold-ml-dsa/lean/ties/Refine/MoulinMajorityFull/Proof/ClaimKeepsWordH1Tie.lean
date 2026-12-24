import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Bytes
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Parts
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordW1Frame
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordW1Ledger
open Shared.Gauss MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

theorem partyTie_boxed {s : St G} {h : Party G} {p : Proc G} {q : SignerQ B W} (hm : PartyTie X s h p q.party) (box : Box)
    (hf : box.disk = q.party.host.files) (p' : Proc G) :
    PartyTie X (s.put h p') h { p with calls := p.calls + 1 } (wordIn q box).party := by
  have hrec : ∀ y nm, (wordIn q box).party.keyShareOf X y nm = q.party.keyShareOf X y nm := fun y nm => by
    rw [keyShareOf_disk, keyShareOf_disk, ← hf]; rfl
  exact { hm with
    keyShares := fun y nm l1 l2 => by rw [hrec]; exact hm.keyShares y nm l1 l2
    committees := fun y nm r b hl e => hm.committees y nm r b hl (hrec y nm ▸ e) }

def reshareWord (joins : Bool) (df new : Bytes) (n : ℕ) : Public := if joins then .approveJoining df new n else .approveResharing df new n
theorem ledger_reshare_no (L : Ledger G) (e : Logged G) {joins : Bool} {df new : Bytes} {n : ℕ} (he : e.call = reshareWord joins df new n)
    (hd : L.disks e.host = e.disk) (hz : e.shown = .word false) : Ledger.step X L e = L := by
  cases joins <;> simp [Ledger.step, he, reshareWord, files_still L e hd, hz]
theorem ledger_reshare_yes (L : Ledger G) (e : Logged G) {joins : Bool} {df new : Bytes} {n : ℕ} (he : e.call = reshareWord joins df new n)
    (hd : L.disks e.host = e.disk) (hz : e.shown = .word true) {x : Report} (hx : fileReport df = some x) :
    Ledger.step X L e = { L with
      grants := .replicate n (e.host, e.proc, ⟨joins, x.name, x.committee, hashOf X new, x.rho, x.t⟩) ++ L.grants } := by
  cases joins <;> simp [Ledger.step, he, reshareWord, files_still L e hd, hz, hx]
theorem ledgerTied_grants {s s' : St G} {d d' : Hosts G} {st : State G} {w : World (partyQ (G := G) pq) X} {h : Party G}
    {q q' : SignerQ B W} {x : Public} {z : Shown} (hL : LedgerTied k X s d st w) (hq : w.proc h = some q)
    (hf : q'.party.host.files = w.disk h) (hfit : Fit (w.disk h)) {Lg : List (Party G × ℕ × Grant')}
    (hstep : Ledger.step X w.ledger ⟨h, (w.started h).1, (w.started h).2, x, z, w.disk h⟩ = { w.ledger with grants := Lg })
    (hs : s'.stored = s.stored) (hd : d'.opened = d.opened ∧ d'.spent = d.spent ∧ d'.vouched = d.vouched)
    (hdk : d'.disk = d.disk) (hdr : d'.committees = d.committees)
    (hsp : ∀ h p, s'.procs h = some p → ∃ p0, s.procs h = some p0 ∧ (∀ x ∈ p.approved, x ∈ p0.approved) ∧
      (∀ b rd, p.ready.lookup b = some rd → p0.ready.lookup b = some rd) ∧ p.number = p0.number)
    (hgr : ∀ h', w.proc h' ≠ none → (Lg.filter fun x => x.1 = h' ∧ x.2.1 = (w.started h').1).map (·.2.2) =
      (d'.grants.filter (·.host = h')).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant'))
    (hsr : ∀ x ∈ s.committees, x ∈ s'.committees := by intro x hx; exact hx) :
    LedgerTied k X s' d' st (w.take h x (.ok (z, q'))).2 := by
  rw [take_keep w h _ z q' hf hfit]
  have hl := (ledger_cons w { w with
    proc := update w.proc h (some q'), calls := update w.calls h (w.calls h + 1),
    log := ⟨h, (w.started h).1, (w.started h).2, x, z, w.disk h⟩ :: w.log } _ rfl).trans hstep
  have hap := aprr_of (w' := { w with
    proc := update w.proc h (some q'), calls := update w.calls h (w.calls h + 1),
    log := ⟨h, (w.started h).1, (w.started h).2, x, z, w.disk h⟩ :: w.log }) hL hsp (by rw [hl]) (by rw [hl]) rfl hsr
  refine hL.congr rfl rfl (by rw [hl]) (by rw [hl]) (by rw [hl]) (by rw [hl]) (by rw [hl]) (by rw [hl]) (by rw [hl])
    hs hd.1 hd.2.1 hd.2.2 hdk hdr (fun h' hh' => ?_) hap.1 hap.2
  rw [hl]
  refine hgr h' ?_
  by_cases e : h' = h
  · rw [e, hq]; exact Option.some_ne_none _
  · simpa [update_of_ne e] using hh'

theorem lacks_iff_read {s : St G} {d : Hosts G} {h : Party G} {disk : Common.Dig → Option Bytes} (hD : DiskTied k X s d h disk)
    {y : Bytes} (hy : y.length = 64) : (disk (Rust.fix 64 y) = none ↔ Hosts.read k d h y = none) ∧
      (s.Has h y → disk (Rust.fix 64 y) ≠ none) := by
  have has : s.Has h y → disk (Rust.fix 64 y) ≠ none := by
    rintro ⟨e, he, e1, e2⟩
    obtain ⟨a, b, ea, eb⟩ := hD.ofStored e he e2
    rw [← e1, ← ea, Rust.fix_ofFn, eb]; exact Option.some_ne_none _
  refine ⟨⟨fun none => ?_, fun none => ?_⟩, has⟩
  · by_contra hr
    obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 hr
    have hp := List.find?_some hy'
    simp only [decide_eq_true_eq] at hp
    obtain ⟨e, he, -, e2, e3⟩ := hD.ofDuty y' (List.mem_of_find?_eq_some hy') hp.1
    exact has ⟨e, he, by rw [e2, hp.2], e3⟩ none
  · by_contra hs
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hs
    obtain ⟨e', -, -, hk, e4, r', -, hr, -, -, hdisk⟩ := hD.toStored _ b hb
    rw [Hosts.read, List.find?_eq_none] at none
    refine none _ hdisk ?_
    simp only [decide_eq_true_eq]
    exact ⟨hk, by show hashOf X r'.committee = y; rw [hr, e4, Rust.ofFn_fix 64 y hy]⟩

def reQ (q : SignerQ B W) (box : Box) (a : ApprovalsQ) : SignerQ B W :=
  { wordIn q box with party := { (wordIn q box).party with approvals := a } }
def reP (p : Proc G) (H : List ((Bytes × Bytes) × ℕ)) (J : List ((Bytes × Bytes) × ℕ × Bytes × Report)) : Proc G :=
  { p with calls := p.calls + 1, resharing := H, joining := J }
def reD (d : Hosts G) (s : List Bytes) (gs : List (Grant G)) : Hosts G := { d.saw s with grants := gs }
theorem keyed_of_filter {h : Party G} {ro : Bytes} {kg : ℕ} {gs gs' : List (Grant G)}
    (he : (gs'.filter fun g => g.host = h ∧ g.r.name = []) = gs.filter fun g => g.host = h ∧ g.r.name = [])
    (hk : (gs.filter fun g => g.host = h ∧ g.r.name = []).length = kg ∧
      ∀ g ∈ gs, g.host = h → g.r.name = [] → g.joins = true ∧ g.new = hashOf X ro ∧ g.apart) :
    (gs'.filter fun g => g.host = h ∧ g.r.name = []).length = kg ∧
      ∀ g ∈ gs', g.host = h → g.r.name = [] → g.joins = true ∧ g.new = hashOf X ro ∧ g.apart := by
  refine ⟨he ▸ hk.1, fun g hg hh hn => ?_⟩
  have hm : g ∈ gs'.filter (fun g => g.host = h ∧ g.r.name = []) := List.mem_filter.2 ⟨hg, by simp [hh, hn]⟩
  rw [he] at hm
  exact hk.2 g (List.mem_filter.1 hm).1 hh hn
theorem tied_reshare {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    {h : Party G} {q : SignerQ B W} {p : Proc G} {x : Public} {b : Bool} (ht : Tied k N fin out last X pq n hist w t)
    (hh : ∀ z ∈ hist, z ∈ hist') (hgood : ∀ z ∈ hist', ¬ Bad X z) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (box : Box) (hbox : box.disk = w.disk h) (a : ApprovalsQ) (H J) (s : List Bytes) (gs : List (Grant G))
    (hmem : PartyTie X (t.st.put h (reP p H J)) h (reP p H J) (reQ q box a).party)
    (hgrants : ∀ m, GrantsAre X h t.held.grants m q.party.approvals → m ≤ p.calls → GrantsAre X h gs m a)
    (hother : ∀ h', h' ≠ h → ∀ m a', GrantsAre X h' t.held.grants m a' → GrantsAre X h' gs m a')
    {Lg : List (Party G × ℕ × Grant')}
    (hstep : Ledger.step X w.ledger ⟨h, (w.started h).1, (w.started h).2, x, .word b, w.disk h⟩ = { w.ledger with grants := Lg })
    (hgr : ∀ h', w.proc h' ≠ none → (Lg.filter fun x => x.1 = h' ∧ x.2.1 = (w.started h').1).map (·.2.2) =
      (gs.filter (·.host = h')).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant'))
    (htitles : ∀ g ∈ gs, g.r.name ≠ [] → ∀ x ∈ t.st.committees, ∀ y ∈ t.st.committees, x.2.2 = g.r.committee →
      y.2.2 = g.new → titleOf x.2.1 = titleOf y.2.1)
    (hgf : GrantFacts k t.st.committees gs t.held.disk) (htakes : (reQ q box a).Takes X)
    (hab : ApprovalBytes X hist q.party.approvals → ApprovalBytes X hist' a)
    (hgb : GrantBytes X hist t.st.committees t.held.grants → GrantBytes X hist' t.st.committees gs)
    (hkey : ∀ h', (gs.filter fun g => g.host = h' ∧ g.r.name = []) = t.held.grants.filter fun g => g.host = h' ∧ g.r.name = [])
    (hjr : ∀ nm y e, nm.length = 64 → J.lookup (nm, y) = some e → ∀ g ∈ gs, g.host = h → g.joins = true → g.r.name = nm →
      g.new = y → g.r.committee = e.2.2.committee ∧ g.r.name = e.2.2.name ∧ g.r.rho = e.2.2.rho ∧ g.r.t = e.2.2.t)
    (hgo : ∀ g ∈ gs, g.host ≠ h → g ∈ t.held.grants) (hx : ∀ d, x ≠ .start d ∧ x ≠ .join d)
    (hjs : a.new = q.party.approvals.new ∨ (∀ a' e, a.new a' = some e → ∃ (rho : Key) (T : Vec 6 Fq), e.1.key = List.ofFn rho ++ packT T ∧
      (Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn rho, packT T, X.imageOf rho T]))) : Point) ∈ hist')) :
    (w.take h x (.ok (.word b, reQ q box a))).1 = .word b ∧
    Tied k N fin out last X pq (n + 1) hist' (w.take h x (.ok (.word b, reQ q box a))).2
      ((t.st.put h (reP p H J), reD t.held s gs, t.2.2) : Beside k N fin out last) := by
  obtain ⟨hpt, -, hkg1, hkg2, -⟩ := (ht.procs h).2 q p hq hp
  have hf : (reQ q box a).party.host.files = w.disk h := hbox
  refine ⟨by rw [take_keep w h x _ _ hf (ht.fit h)], ?_⟩
  refine tied_word ht hh hq hp hf rfl (readyTied_traces (ht.ready h q p hq hp) rfl)
    (by refine ((ht.approvals h q p hq hp).congr ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_succ _)).mono hh ?_ <;> rfl)
    (fun _ _ _ _ _ _ hA => hA.mono hh rfl) rfl ⟨Nat.le_succ_of_le hkg1, Nat.le_succ_of_le hkg2⟩
    { hpt with
      mem := hmem
      grants := by obtain ⟨m, le, hm⟩ := hpt.grants; exact ⟨m, Nat.le_succ_of_le le, hgrants m hm le⟩
      qcalls := congrArg (· + 1) hpt.qcalls
      rounds := fun e he => Nat.le_succ_of_le (hpt.rounds e he)
      keyed := keyed_strong (keyed_of_filter (hkey h) (keyed_weak hpt.keyed)) fun g hg hh hn => by
        have hm : g ∈ gs.filter (fun g => g.host = h ∧ g.r.name = []) := List.mem_filter.2 ⟨hg, by simp [hh, hn]⟩
        rw [hkey h] at hm
        exact (hpt.keyed.2 g (List.mem_filter.1 hm).1 hh hn).2.2.2
      joinRep := hjr
    }
    (fun h' ne q₁ p₁ _ _ hpt₁ => { hpt₁ with
      keyed := keyed_strong (keyed_of_filter (hkey h') (keyed_weak hpt₁.keyed)) fun g hg hh hn => by
        have hm : g ∈ gs.filter (fun g => g.host = h' ∧ g.r.name = []) := List.mem_filter.2 ⟨hg, by simp [hh, hn]⟩
        rw [hkey h'] at hm
        exact (hpt₁.keyed.2 g (List.mem_filter.1 hm).1 hh hn).2.2.2
      joinRep := fun nm y e h64 hl g hg hh hj hn hy =>
        hpt₁.joinRep nm y e h64 hl g (hgo g hg (by rw [hh]; exact ne)) hh hj hn hy
      mem := { hpt₁.mem with }
      grants := by obtain ⟨m, le, hm⟩ := hpt₁.grants; exact ⟨m, le, hother h' ne m _ hm⟩ })
    ⟨rfl, rfl, rfl, rfl⟩ ?_ hgood (by intro y v hv; cases hv) htitles (by intro rb hb; cases hb) (ht.hosted h p hp) htakes hgf
    (fun g hg hn => Or.inr (hgb ht.grantBytes g hg hn)) (Or.inr (hab (ht.approvalBytes h q hq))) (hcap := Or.inl hx) (hjs := hjs)
  exact ledgerTied_grants ht.ledger hq hf (ht.fit h) hstep rfl ⟨rfl, rfl, rfl⟩ rfl rfl
    (hsp_put hp (fun _ u => u) (fun _ _ u => u) rfl) hgr
theorem tied_reshare_no {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    {h : Party G} {q : SignerQ B W} {p : Proc G} (ht : Tied k N fin out last X pq n hist w t)
    (hh : ∀ z ∈ hist, z ∈ hist') (hgood : ∀ z ∈ hist', ¬ Bad X z) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (box : Box) (hbox : box.disk = w.disk h) (joins : Bool) (df new : Bytes) (m : ℕ) (s : List Bytes) :
    (w.take h (reshareWord joins df new m) (.ok (.word false, wordIn q box))).1 = .word false ∧
    Tied k N fin out last X pq (n + 1) hist' (w.take h (reshareWord joins df new m) (.ok (.word false, wordIn q box))).2
      ((t.st.put h { p with calls := p.calls + 1 }, t.held.saw s, t.2.2) : Beside k N fin out last) := by
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  exact tied_reshare ht hh hgood hq hp box hbox q.party.approvals p.resharing p.joining s t.held.grants
    (partyTie_boxed hpt.mem box (hbox.trans hfiles.symm) _) (fun _ u _ => u) (fun _ _ _ _ u => u)
    (ledger_reshare_no w.ledger _ rfl (congrFun ht.ledger.disks h) rfl) ht.ledger.grants ht.titles ht.grantFacts
    (ht.takes h q hq) (fun u => u.mono hh) (fun u => u.mono hh fun _ hg _ => hg) (fun _ => rfl) hpt.joinRep
    (fun _ hg _ => hg) (fun d => by cases joins <;> exact ⟨nofun, nofun⟩) (Or.inl rfl)
theorem tied_reshare_yes {n : ℕ} {hist asked : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    {h : Party G} {q : SignerQ B W} {p : Proc G} (ht : Tied k N fin out last X pq n hist w t)
    (hgood : ∀ z ∈ hist ++ asked, ¬ Bad X z) (hc : ¬ Collides X hist asked) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (box : Box) (hbox : box.disk = w.disk h) (joins : Bool) {df old new y : Bytes} {x : Report} {σ : Sig} (m : ℕ)
    (hv : fileVal k X df = some (old, y, x, σ)) (title : titleOf old = titleOf new)
    (rise : orderNo (labelOf old) < orderNo (labelOf new)) (s : List Bytes)
    (hold : (Sum.inr (Fun.hash (committeeIn old)) : Point) ∈ asked) (hnew : (Sum.inr (Fun.hash (committeeIn new)) : Point) ∈ asked)
    (own : joins = false → ∃ e ∈ t.held.disk, k.host e.1 = h ∧ e.2 = x) (a : ApprovalsQ) (H J)
    (hmem : PartyTie X (t.st.put h (reP p H J)) h (reP p H J) (reQ q box a).party)
    (hgrants : ∀ c, GrantsAre X h t.held.grants c q.party.approvals → c ≤ p.calls →
      GrantsAre X h (received X t.held s h joins x old new m).grants c a) (htakes : (reQ q box a).Takes X)
    (fits : CommitteeFits new) (hab : ApprovalBytes X (hist ++ asked) q.party.approvals → ApprovalBytes X (hist ++ asked) a)
    (hjr : ∀ nm y e, nm.length = 64 → J.lookup (nm, y) = some e → ∀ g ∈ (received X t.held s h joins x old new m).grants, g.host = h →
      g.joins = true → g.r.name = nm → g.new = y → g.r.committee = e.2.2.committee ∧ g.r.name = e.2.2.name ∧ g.r.rho = e.2.2.rho ∧ g.r.t = e.2.2.t)
    (hjs : a.new = q.party.approvals.new ∨ (∀ a' e, a.new a' = some e → ∃ (rho : Key) (T : Vec 6 Fq),
      e.1.key = List.ofFn rho ++ packT T ∧
      (Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn rho, packT T, X.imageOf rho T]))) : Point) ∈ hist ++ asked)) :
    (w.take h (reshareWord joins df new m) (.ok (.word true, reQ q box a))).1 = .word true ∧
    Tied k N fin out last X pq (n + 1) (hist ++ asked) (w.take h (reshareWord joins df new m) (.ok (.word true, reQ q box a))).2
      ((t.st.put h (reP p H J), received X t.held s h joins x old new m, t.2.2) : Beside k N fin out last) := by
  obtain ⟨-, -, -, ok, rfl, ro, xr⟩ := fileVal_eq_some.1 hv
  have hname : x.name ≠ [] := fun e => by have := xr.2.1; rw [e] at this; simp at this
  have aold := asked_committee hc ht.committees hold
  have anew := asked_committee hc ht.committees hnew
  refine tied_reshare ht (fun _ u => List.mem_append_left _ u) hgood hq hp box hbox a H J s _ hmem hgrants
    (fun h' ne c a' u => grantsAre_other ne u m _ rfl)
    (ledger_reshare_yes w.ledger _ rfl (congrFun ht.ledger.disks h) rfl (fileReport_of_fileVal hv))
    (fun h' hh' => grants_replicate m ⟨h, joins, x, X.hashed "cohort" [new], _⟩ rfl h' (ht.ledger.grants h' hh'))
    (fun g hg nm u hu v hv' e e' => ?_) ⟨fun g hg nm u hu v hv' e e' => ?_, fun g hg hj nm => ?_, ht.grantFacts.names⟩
    htakes (fun u => hab (u.mono fun _ v => List.mem_append_left _ v))
    (fun u => grantBytes_reshared (u.mono (fun _ v => List.mem_append_left _ v) fun _ hg _ => hg) s h joins m ro ok.1 fits title rise
      (List.mem_append_right _ hold) (List.mem_append_right _ hnew) aold anew)
    (fun h' => by
      show ((List.replicate m _ ++ t.held.grants).filter _) = _
      rw [List.filter_append, List.filter_eq_nil_iff.2 (fun g hg => by rw [List.eq_of_mem_replicate hg]; simp [hname]),
        List.nil_append])
    hjr (fun g hg hne => (List.mem_append.1 hg).elim (fun r => absurd (by rw [List.eq_of_mem_replicate r]) hne) id)
    (fun d => by cases joins <;> exact ⟨nofun, nofun⟩) hjs
  all_goals rcases List.mem_append.1 hg with hg | hg
  · rw [List.eq_of_mem_replicate hg] at e e'
    rw [aold u hu (e.trans ro), anew v hv' e', title]
  · exact ht.titles g hg nm u hu v hv' e e'
  · rw [List.eq_of_mem_replicate hg] at e e' ⊢
    rw [aold u hu (e.trans ro), anew v hv' e']
  · exact ht.grantFacts.apart g hg nm u hu v hv' e e'
  · rw [List.eq_of_mem_replicate hg] at hj ⊢
    exact own hj
  · exact ht.grantFacts.own g hg hj nm
end Refine.MoulinMajorityFull
