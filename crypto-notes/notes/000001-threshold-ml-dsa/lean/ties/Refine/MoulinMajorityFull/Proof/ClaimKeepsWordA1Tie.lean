import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordA1Q
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordW1Tie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

def Ledger.adds (L : Ledger G) (e : Logged G) (a : List (Bytes × Bytes)) (v : List Report) : Ledger G := { L with
  approved := (a.map fun y => (e.host, e.proc, y.1, y.2)) ++ L.approved
  vouched := (v.map fun y => (e.host, y)) ++ L.vouched }
theorem step_false (L : Ledger G) (e : Logged G) (hx : (∃ f c m, e.call = .approve f c m) ∨ ∃ rb, e.call = .vouch rb)
    (hz : e.shown = .word false) : Ledger.step X L e = (L.files e).adds e [] [] := by
  rcases hx with ⟨f, c, m, he⟩ | ⟨rb, he⟩ <;> simp [Ledger.step, he, hz, Ledger.adds]
theorem step_approve (L : Ledger G) (e : Logged G) {f c m : Bytes} {x : Report} (he : e.call = .approve f c m)
    (hz : e.shown = .word true) (hf : fileReport f = some x) :
    Ledger.step X L e = (L.files e).adds e [(x.name, formatted c m)] [] := by
  simp [Ledger.step, he, hz, hf, Ledger.adds]
theorem step_vouch (L : Ledger G) (e : Logged G) {x : Report} (he : e.call = .vouch x.write) (hz : e.shown = .word true)
    (hx : x.Reads) : Ledger.step X L e = (L.files e).adds e [(x.name, X.holding x.write)] [x] := by
  simp [Ledger.step, he, hz, reportIn_eq_some.2 ⟨hx, rfl⟩, Ledger.adds]

theorem ledgerTied_adds {s : St G} {d : Hosts G} {st : State G} {w : World (partyQ (G := G) pq) X} {h : Party G}
    {q q' : SignerQ B W} {p p' : Proc G} {x : Public} {z : Shown} (hL : LedgerTied k X s d st w) (hq : w.proc h = some q)
    (hp : s.procs h = some p) (hf : q'.party.host.files = w.disk h) (hfit : Fit (w.disk h)) {a : List (Bytes × Bytes)}
    {v : List Report} (hstep : ∀ (L : Ledger G) (e : Logged G), e.call = x → e.shown = z → Ledger.step X L e = (L.files e).adds e a v)
    {da : List (Party G × Bytes × Bytes)} {dv : List (Party G × Report)} {sn : List Bytes}
    (hv : ∀ j rep, (j, rep) ∈ dv → (j, rep) ∈ d.vouched ∨ k.host j = h ∧ rep ∈ v)
    (hap : ∀ y ∈ p'.approved, y ∈ p.approved ∨ y ∈ a) (hrd : p'.ready = p.ready) (hnum : p'.number = p.number) :
    LedgerTied k X (s.put h p') { d with approved := da, vouched := dv, seen := sn } st (w.take h x (.ok (z, q'))).2 := by
  rw [take_keep w h x z q' hf hfit]
  have hl := ledger_cons w { w with
    proc := update w.proc h (some q'), calls := update w.calls h (w.calls h + 1),
    log := ⟨h, (w.started h).1, (w.started h).2, x, z, w.disk h⟩ :: w.log } _ rfl
  rw [hstep _ _ rfl rfl, files_still _ _ (congrFun hL.disks h)] at hl
  refine hL.congrV rfl rfl (by rw [hl]; rfl) (by rw [hl]; rfl) ?_ (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl)
    (by rw [hl]; rfl) rfl rfl rfl rfl rfl ?_ ?_ ?_
  · intro j rep hj
    rw [hl]
    rcases hv j rep hj with u | ⟨u1, u2⟩
    · exact List.mem_append_right _ (hL.vouched j rep u)
    · exact List.mem_append_left _ (List.mem_map.2 ⟨rep, u2, by rw [u1]⟩)
  · refine grants_congr hL (by rw [hl]; rfl) rfl rfl fun h' hh' => ?_
    by_cases e : h' = h
    · rw [e, hq]; exact Option.some_ne_none _
    · simpa [update_of_ne e] using hh'
  · intro h' p₁ hp₁ nm m hm
    rw [hl]
    by_cases e : h' = h
    · subst e
      simp only [St.put, update_self, Option.some_inj] at hp₁; subst hp₁
      rcases hap _ hm with u | u
      · exact List.mem_append_right _ (hL.approved h' p hp nm m u)
      · exact List.mem_append_left _ (List.mem_map.2 ⟨(nm, m), u, rfl⟩)
    · simp only [St.put, update_of_ne e] at hp₁
      exact List.mem_append_right _ (hL.approved h' p₁ hp₁ nm m hm)
  · intro h' p₁ hp₁ b rd hb
    rw [hl]
    by_cases e : h' = h
    · subst e
      simp only [St.put, update_self, Option.some_inj] at hp₁; subst hp₁
      rw [hnum]; rw [hrd] at hb; exact hL.readyRuns h' p hp b rd hb
    · simp only [St.put, update_of_ne e] at hp₁
      exact hL.readyRuns h' p₁ hp₁ b rd hb

abbrev addedTo (q : SignerQ B W) (box : Box) (ms : Dig → Bool) (mq : Dig → Option (Dig × Option Bytes)) : SignerQ B W :=
  { q with
    party := { q.party with host := q.party.host.enter box, messages := ms }
    messages := mq
    calls := q.calls + 1 }
theorem take_shows (w : World (partyQ (G := G) pq) X) (h : Party G) (x : Public) (z : Shown) (q' : SignerQ B W)
    (hf : q'.party.host.files = w.disk h) (hfit : Fit (w.disk h)) : (w.take h x (.ok (z, q'))).1 = z := by
  rw [take_keep w h x z q' hf hfit]
theorem tied_adds {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    {h : Party G} {q : SignerQ B W} {p : Proc G} {x : Public} {b : Bool} (ht : Tied k N fin out last X pq n hist w t)
    (hh : ∀ z ∈ hist, z ∈ hist') (hgood : ∀ z ∈ hist', ¬ Bad X z) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    {box : Box} (hbox : box.disk = w.disk h) {ms : Dig → Bool} {mq : Dig → Option (Dig × Option Bytes)}
    {ap : List (Bytes × Bytes)} {da : List (Party G × Bytes × Bytes)} {dv : List (Party G × Report)} {sn : List Bytes}
    (happ : ApprovedTied X hist' { t.held with approved := da, vouched := dv, seen := sn } h
      { p with calls := p.calls + 1, approved := ap } (addedTo q box ms mq))
    (hoapp : ∀ h', h' ≠ h → ∀ (q₁ : SignerQ B W) p₁, ApprovedTied X hist t.held h' p₁ q₁ →
      ApprovedTied X hist' { t.held with approved := da, vouched := dv, seen := sn } h' p₁ q₁)
    (hled : LedgerTied k X (t.st.put h { p with calls := p.calls + 1, approved := ap })
      { t.held with approved := da, vouched := dv, seen := sn } t.state (w.take h x (.ok (.word b, addedTo q box ms mq))).2)
    (hxw : ∀ d, x ≠ .start d ∧ x ≠ .join d := by exact fun _ => ⟨nofun, nofun⟩) :
    Tied k N fin out last X pq (n + 1) hist' (w.take h x (.ok (.word b, addedTo q box ms mq))).2
      ((t.st.put h { p with calls := p.calls + 1, approved := ap }, { t.held with approved := da, vouched := dv, seen := sn },
        t.2.2) : Beside k N fin out last) := by
  obtain ⟨hpt, -, hkg1, hkg2, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hf : (addedTo q box ms mq).party.host.files = w.disk h := hbox
  refine tied_word ht hh hq hp hf rfl (readyTied_traces (ht.ready h q p hq hp) rfl) happ
    (fun h' e q₁ p₁ _ _ hA => hoapp h' e q₁ p₁ hA) rfl ⟨Nat.le_succ_of_le hkg1, Nat.le_succ_of_le hkg2⟩
    { hpt with
      mem := partyTie_word hpt.mem box (hbox.trans hfiles.symm) _ _ _ _ _
      grants := hpt.grants.imp fun _ g => ⟨Nat.le_succ_of_le g.1, g.2⟩
      qcalls := congrArg (· + 1) hpt.qcalls
      rounds := fun e he => Nat.le_succ_of_le (hpt.rounds e he) }
    (fun h' _ q₁ p₁ _ _ hpt₁ => { hpt₁ with mem := partyTie_put hpt₁.mem })
    ⟨rfl, rfl, rfl, rfl⟩ hled hgood (fun _ _ hv => nomatch hv) ht.titles (fun _ hv => nomatch hv) (ht.hosted h p hp)
    (ht.takes h q hq) (hcap := Or.inl hxw)
theorem tied_unmoved {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    {h : Party G} {q : SignerQ B W} {p : Proc G} {x : Public} (ht : Tied k N fin out last X pq n hist w t)
    (hh : ∀ z ∈ hist, z ∈ hist') (hgood : ∀ z ∈ hist', ¬ Bad X z) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    {box : Box} (hbox : box.disk = w.disk h) (hx : (∃ f c m, x = .approve f c m) ∨ ∃ rb, x = .vouch rb) (sn : List Bytes) :
    Tied k N fin out last X pq (n + 1) hist' (w.take h x (.ok (.word false, addedTo q box q.party.messages q.messages))).2
      ((t.st.put h { p with calls := p.calls + 1 }, { t.held with seen := sn }, t.2.2) : Beside k N fin out last) := by
  refine tied_adds (ap := p.approved) (da := t.held.approved) (dv := t.held.vouched) ht hh hgood hq hp hbox
    (by refine ((ht.approvals h q p hq hp).congr ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_succ _)).mono hh ?_ <;> rfl)
    (fun _ _ _ _ hA => hA.mono hh rfl) ?_
    (hxw := by rcases hx with ⟨f, c, m, rfl⟩ | ⟨rb, rfl⟩ <;> exact fun _ => ⟨nofun, nofun⟩)
  exact ledgerTied_adds ht.ledger hq hp hbox (ht.fit h) (fun L e he hz => step_false L e (he ▸ hx) hz)
    (fun _ _ u => Or.inl u) (fun _ u => Or.inl u) rfl rfl
theorem ownAgree_of {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    {h : Party G} {q : SignerQ B W} {p : Proc G} (ht : Tied k N fin out last X pq n hist w t) (hq : w.proc h = some q)
    (hp : t.st.procs h = some p) {box : Box} (hbox : box.disk = w.disk h) :
    OwnAgree k X t.held h (addedTo q box q.party.messages q.messages) := fun _ hx =>
  own_agree (q := addedTo q box q.party.messages q.messages) (ht.disks h) ht.ledger.dutyRec hbox
    ((ht.procs h).2 q p hq hp).1.mem.own hx
end Refine.MoulinMajorityFull
