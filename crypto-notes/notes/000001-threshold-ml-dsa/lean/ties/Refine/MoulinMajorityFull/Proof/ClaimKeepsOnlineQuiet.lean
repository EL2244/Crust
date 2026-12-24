import Refine.MoulinMajorityFull.Proof.ClaimKeepsDrop
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type} {X : Tables}

theorem files_keep (L : Ledger G) (e : Logged G) (hd : L.disks e.host = e.disk) : L.files e = L := by
  obtain ⟨ap, gr, ru, sp, op, wa, vo, di, wr⟩ := L
  simp only [Ledger.files] at hd ⊢
  simp only [Ledger.mk.injEq, true_and]
  refine ⟨by rw [← hd]; exact Function.update_eq_self _ _, ?_⟩
  funext h' a
  by_cases e1 : h' = e.host
  · rw [e1, Function.update_self, hd]; cases e.disk a <;> simp
  · simp only [Function.update_of_ne e1]

theorem ledger_online (L : Ledger G) (e : Logged G) (b : Handle) (o : Bytes) (he : e.call = .openSigning b o)
    (hd : L.disks e.host = e.disk) :
    (Ledger.step X L e).spent = L.spent ∧ (Ledger.step X L e).vouched = L.vouched ∧ (Ledger.step X L e).runs = L.runs ∧
      (Ledger.step X L e).wrote = L.wrote ∧ (Ledger.step X L e).disks = L.disks ∧
      (Ledger.step X L e).grants = L.grants ∧ (Ledger.step X L e).approved = L.approved ∧
      (∀ y ∈ L.opened, y ∈ (Ledger.step X L e).opened) ∧
      ((Ledger.step X L e).sessions = L.sessions ∨ ((∃ r x, e.shown = .started (some r) x) ∧ ∃ d,
        (e.host, e.proc, b, d) ∈ L.runs ∧ (Ledger.step X L e).sessions = (e.host, e.proc, b, openingOf o) :: L.sessions)) := by
  simp only [Ledger.step, he, files_keep L e hd]
  cases hf : L.runs.find? (fun x => x.1 = e.host ∧ x.2.1 = e.proc ∧ x.2.2.1 = b) with
  | none => simp
  | some x =>
    have hx := List.find?_some hf
    have hmem := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at hx
    obtain ⟨x1, x2, x3, x4⟩ := x
    obtain ⟨rfl, rfl, rfl⟩ := hx
    dsimp only
    split_ifs with hap
    · cases hs : e.shown with
      | started r y =>
        cases r with
        | some r => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy => List.mem_cons_of_mem _ hy,
            Or.inr ⟨⟨r, y, rfl⟩, x4, hmem, rfl⟩⟩
        | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy => List.mem_cons_of_mem _ hy, Or.inl rfl⟩
      | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy => List.mem_cons_of_mem _ hy, Or.inl rfl⟩
    · cases hs : e.shown with
      | started r y =>
        cases r with
        | some r => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy => hy, Or.inr ⟨⟨r, y, rfl⟩, x4, hmem, rfl⟩⟩
        | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy => hy, Or.inl rfl⟩
      | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy => hy, Or.inl rfl⟩

theorem LedgerTied.grow {k : Kit G} {P : Program G} {s s' : St G} {d : Hosts G} {st : State G} {w w' : World P X}
    (hL : LedgerTied k X s d st w) (hr : w'.committees = w.committees) (hk : w'.disk = w.disk)
    (hlo : ∀ y ∈ w.ledger.opened, y ∈ w'.ledger.opened) (hls : w'.ledger.spent = w.ledger.spent)
    (hlv : w'.ledger.vouched = w.ledger.vouched) (hlr : w'.ledger.runs = w.ledger.runs)
    (hlw : ∀ x ∈ w.ledger.sessions, x ∈ w'.ledger.sessions)
    (hlwr : w'.ledger.wrote = w.ledger.wrote) (hldk : w'.ledger.disks = w.ledger.disks) (hs : s'.stored = s.stored)
    (hgr : ∀ h, w'.proc h ≠ none → (w'.ledger.grants.filter fun x => x.1 = h ∧ x.2.1 = (w'.started h).1).map (·.2.2) =
      (d.grants.filter (·.host = h)).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant'))
    (hap : ∀ h p, s'.procs h = some p → ∀ nm m, (nm, m) ∈ p.approved → (h, (w'.started h).1, nm, m) ∈ w'.ledger.approved)
    (hrr : ReadyRuns s' w') :
    LedgerTied k X s' d st w' := by
  have hrecs : ∀ h a r, w'.HoldsShare k h a r ↔ w.HoldsShare k h a r := by intro h a r; simp only [World.HoldsShare, hk]
  have hseats : ∀ dd j, w'.SignsIn dd j ↔ w.SignsIn dd j := by intro dd j; simp only [World.SignsIn, hr]
  have hplace : ∀ h a, s'.placeOf h a = s.placeOf h a := by intro h a; simp only [St.placeOf, hs]
  refine {
    opened := fun j m hm => ?_
    spent := fun j gr hg => hls ▸ hL.spent j gr hg
    vouched := fun j rep hv => hlv ▸ hL.vouched j rep hv
    recs := ⟨hs ▸ hL.recs.1, fun i e he => hL.recs.2 i e (hs ▸ he)⟩
    shares := fun h a r hw => ?_
    phases := fun y hy => ?_
    committeesOnce := by rw [hr]; exact hL.committeesOnce
    filed := fun h a b e => ?_
    made := fun h a r hw ho x hx hxr => hL.made h a r ((hrecs h a r).1 hw) ho x (hr ▸ hx) hxr
    reshared := fun h a r p y dd hw ho hwr hrn => ?_
    keyGrants := hL.keyGrants
    dutyRec := fun j rep hj => ?_
    disks := by rw [hldk, hk]; exact hL.disks
    grants := hgr
    storedRep := fun e he => hL.storedRep e (hs ▸ he)
    diskNames := hL.diskNames
    oneReport := fun h a r h' a' r' hw hw' => hL.oneReport h a r h' a' r' ((hrecs _ _ _).1 hw) ((hrecs _ _ _).1 hw')
    approved := hap
    readyRuns := hrr }
  · obtain ⟨y, hy, e1, e2⟩ := hL.opened j m hm; exact ⟨y, hr ▸ hy, e1, hlo _ e2⟩
  · obtain ⟨y, e1, e2⟩ := hL.shares h a r ((hrecs h a r).1 hw); exact ⟨y, by rw [hplace]; exact e1, e2⟩
  · obtain ⟨x, hx, dd, hdd', e1, e2, a', rec', hrec, e3, z, e4, e5⟩ := hL.phases y hy
    exact ⟨x, hlw _ hx, dd, hlr ▸ hdd', e1, fun j => (hseats dd j).trans (e2 j), a', rec', (hrecs _ _ _).2 hrec, e3, z,
      by rw [hplace]; exact e4, e5⟩
  · rw [hk] at e; rw [hlwr]; exact hL.filed h a b e
  · obtain ⟨e, he, S, key, ρ, e1, e2, e3, e4, ⟨x, hx, e5, e6⟩, ⟨x', hx', e7, e8⟩⟩ :=
      hL.reshared h a r p y dd ((hrecs h a r).1 hw) ho (hlwr ▸ hwr) (hlr ▸ hrn)
    exact ⟨e, he, S, key, ρ, e1, fun j => (e2 j).trans (hseats dd j).symm, e3, e4, ⟨x, hr ▸ hx, e5, e6⟩, ⟨x', hr ▸ hx', e7, e8⟩⟩
  · obtain ⟨a, r, hw, e⟩ := hL.dutyRec j rep hj; exact ⟨a, r, (hrecs _ _ _).2 hw, e⟩

theorem ledger_after_online {k : Kit G} {P : Program G} {s s' : St G} {d : Hosts G} {st : State G} {w : World P X}
    (hL : LedgerTied k X s d st w) (w' : World P X) (e : Logged G) (hlog : w'.log = e :: w.log) (hro : w'.committees = w.committees)
    (hdisk : w'.disk = w.disk) (hst : w'.started = w.started) (hproc : ∀ h, w'.proc h ≠ none → w.proc h ≠ none)
    (b : Handle) (o : Bytes) (he : e.call = .openSigning b o) (hed : e.disk = w.disk e.host)
    (hz : ∀ r x, e.shown ≠ .started (some r) x) (hs : s'.stored = s.stored)
    (hsp : ∀ h p, s'.procs h = some p → ∃ p0, s.procs h = some p0 ∧ (∀ x ∈ p.approved, x ∈ p0.approved) ∧
      (∀ b rd, p.ready.lookup b = some rd → p0.ready.lookup b = some rd) ∧ p.number = p0.number)
    (hsr : ∀ x ∈ s.committees, x ∈ s'.committees := by intro x hx; exact hx) : LedgerTied k X s' d st w' := by
  have hlc : w'.ledger = Ledger.step X w.ledger e := ledger_cons w w' e hlog
  have hdk : w.ledger.disks e.host = e.disk := by rw [hL.disks, hed]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := ledger_online (X := X) w.ledger e b o he hdk
  have hw9 : w'.ledger.sessions = w.ledger.sessions := by
    rw [hlc]; rcases s9 with s9 | ⟨⟨r, x, hs'⟩, -⟩
    · exact s9
    · exact absurd hs' (hz r x)
  have hap := aprr_of hL hsp (by rw [hlc, s7]) (by rw [hlc, s3]) hst hsr
  refine hL.grow hro hdisk (fun y hy => hlc ▸ s8 y hy) (hlc ▸ s1) (hlc ▸ s2) (hlc ▸ s3) (fun x hx => hw9 ▸ hx) (hlc ▸ s4)
    (by rw [hlc, s5]) hs ?_ hap.1 hap.2
  exact grants_congr hL (hlc ▸ s6) rfl hst hproc

section
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W}

theorem online_quiet_finish {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hwq : w.proc h = some q) (hp : t.st.procs h = some p) (b : Handle) (o : Bytes) (bx : Box) (hbx : bx.disk = w.disk h)
    (pts : List Point) (z : Shown) (hz : ∀ r x, z ≠ .started (some r) x) (hzr : ∀ rb, z ≠ .report rb)
    (hgood : ∀ z ∈ hist ++ pts, ¬ Bad X z) :
    Tied k N fin out last X pq (n + 1) (hist ++ pts)
      (w.take h (.openSigning b o) (.ok (z, { q with party := { q.party with host := q.party.host.enter bx }, calls := q.calls + 1 }))).2
      ((t.st.put h { p with calls := p.calls + 1 }, t.held, t.2.2) : Beside k N fin out last) := by
  obtain ⟨hpt, -, hkg0, hkg1, hfiles⟩ := (ht.procs h).2 q p hwq hp
  have hb : bx.disk = q.party.host.files := hbx.trans hfiles.symm
  have hkeep : ∀ z ∈ hist, z ∈ hist ++ pts := fun z hz => List.mem_append_left _ hz
  have hled : LedgerTied k X (t.st.put h { p with calls := p.calls + 1 }) t.held t.state
      (w.take h (.openSigning b o) (.ok (z, { q with party := { q.party with host := q.party.host.enter bx }, calls := q.calls + 1 }))).2 := by
    rw [take_keep w h (.openSigning b o) z _ hbx (ht.fit h)]
    refine ledger_after_online ht.ledger _ _ rfl rfl rfl rfl (fun h' hh => ?_) b o rfl rfl hz rfl
      (hsp_put (p1 := { p with calls := p.calls + 1 }) hp (fun _ h => h) (fun _ _ h => h) rfl)
    by_cases e' : h' = h
    · subst e'; intro e; rw [e] at hwq; cases hwq
    · simpa [update_of_ne e'] using hh
  exact tied_word ht hkeep hwq hp hbx rfl (ht.ready h q p hwq hp)
    ((approvedTied_enter (ht.approvals h q p hwq hp) bx (p.calls + 1)).mono hkeep rfl)
    (fun h' _ q₁ p₁ _ _ hA => hA.mono hkeep rfl) rfl ⟨Nat.le_succ_of_le hkg0, Nat.le_succ_of_le hkg1⟩
    (procTied_enter (s' := t.st.put h { p with calls := p.calls + 1 }) hpt bx hb ⟨rfl, rfl, rfl⟩ (p.calls + 1)) (fun h' _ q₁ p₁ _ _ hP => procTied_congr hP ⟨rfl, rfl, rfl⟩)
    ⟨rfl, rfl, rfl, rfl⟩ hled hgood (fun y v hv => hz y v hv) ht.titles hzr (ht.hosted h p hp) (ht.takes h q hwq)
end
end Refine.MoulinMajorityFull
