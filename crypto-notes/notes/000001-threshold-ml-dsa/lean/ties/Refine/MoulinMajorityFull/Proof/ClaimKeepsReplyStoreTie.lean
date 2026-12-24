import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyTie
open _root_.Rust Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

theorem take_store (w : World (partyQ (G := G) pq) X) (h : Party G) (x : Public) (z : Shown) (q' : SignerQ B W)
    {a : Dig} {b : Bytes} (hf : q'.party.host.files = update (w.disk h) a (some b)) (hlack : w.disk h a = none)
    (hfit : Fit (w.disk h)) (hb : b.length < 2 ^ 64) :
    w.take h x (.ok (z, q')) = (z, { w with
      proc := update w.proc h (some q'), calls := update w.calls h (w.calls h + 1),
      disk := update w.disk h (update (w.disk h) a (some b)),
      log := ⟨h, (w.started h).1, (w.started h).2, x, z, update (w.disk h) a (some b)⟩ :: w.log }) := by
  have hk : Keeps' (w.disk h) ((partyQ (G := G) pq).disk X q') := by
    show Keeps' (w.disk h) q'.party.host.files
    rw [hf]; intro a' ha'
    have hne : a' ≠ a := by rintro rfl; exact ha' hlack
    rw [update_of_ne hne]
  unfold World.take; rw [returned_of_ok]; simp only
  have hF : Fit ((partyQ (G := G) pq).disk X q') := by
    show Fit q'.party.host.files
    rw [hf]; intro a' b' hab
    by_cases e : a' = a
    · subst e; rw [update_self] at hab; obtain rfl := Option.some_inj.mp hab; exact hb
    · rw [update_of_ne e] at hab; exact hfit a' b' hab
  rw [if_neg (not_not.2 ⟨hk, hF⟩)]
  have hd : (partyQ (G := G) pq).disk X q' = update (w.disk h) a (some b) := hf
  rw [hd]

theorem take_store_fst (w : World (partyQ (G := G) pq) X) (h : Party G) (x : Public) (z : Shown) (q' : SignerQ B W)
    {a : Dig} {b : Bytes} (hf : q'.party.host.files = update (w.disk h) a (some b)) (hlack : w.disk h a = none)
    (hfit : Fit (w.disk h)) (hb : b.length < 2 ^ 64) : (w.take h x (.ok (z, q'))).1 = z := by
  rw [take_store w h x z q' hf hlack hfit hb]

theorem savedIn_same {X : Tables} {nm nm' b : Bytes} {r r' : Saved} (h1 : savedIn X nm b = some r)
    (h2 : savedIn X nm' b = some r') : r = r' := by
  obtain ⟨a1, b1, -, d1⟩ := savedIn_eq_some.1 h1
  obtain ⟨a2, b2, -, d2⟩ := savedIn_eq_some.1 h2
  exact Saved.bytes_inj a1 a2 b1 b2 (d1.trans d2.symm)

theorem placeOf_cons_of {s : St G} {e : KeptShare G} {h' : Party G} {a' : Dig}
    (hex : (s.stored.findIdx? fun e => e.host = h' ∧ e.committee = List.ofFn a').isSome)
    (hne : ¬ (e.host = h' ∧ e.committee = List.ofFn a')) :
    ({ s with stored := e :: s.stored } : St G).placeOf h' a' = s.placeOf h' a' + 1 := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hex
  simp only [St.placeOf, List.findIdx?_cons, hi]
  split_ifs with hc
  · exact absurd (by simpa using hc) hne
  · rfl

theorem LedgerTied.store {P : Program G} {s s' : St G} {d d' : Hosts G} {st st' : State G} {w w' : World P X}
    (hL : LedgerTied k X s d st w) {h : Party G} {a : Dig} {b : Bytes} {e : KeptShare G} {r0 : Saved}
    {zc : Party G × KeyInfo × Vals} {pr : ℕ} {ro : Bytes} {xc : Public} {z : Shown} {y0 : Handle}
    (hr : w'.committees = w.committees) (hk : w'.disk = update w.disk h (update (w.disk h) a (some b)))
    (hlack : w.disk h a = none) (hxc : ∃ cm pr' n', xc = .step y0 cm pr' n')
    (hled : w'.ledger = w.ledger.files ⟨h, pr, ro, xc, z, update (w.disk h) a (some b)⟩)
    (hs : s'.stored = e :: s.stored) (hdo : d'.opened = d.opened) (hds : d'.spent = d.spent) (hdv : d'.vouched = d.vouched)
    (hdd : d'.disk = (e.party, r0.report X) :: d.disk) (hdr : d'.committees = d.committees)
    (hrecs' : st'.stored = zc :: st.stored) (hwaves' : st'.sessions = st.sessions)
    (hruns' : ∀ e ∈ st.runs, ∃ e' ∈ st'.runs, e'.transcript.task = e.transcript.task)
    (hgr : ∀ h, w'.proc h ≠ none → (w'.ledger.grants.filter fun x => x.1 = h ∧ x.2.1 = (w'.started h).1).map (·.2.2) =
      (d'.grants.filter (·.host = h)).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant'))
    (hap : ∀ h p, s'.procs h = some p → ∀ nm m, (nm, m) ∈ p.approved → (h, (w'.started h).1, nm, m) ∈ w'.ledger.approved)
    (hrr : ReadyRuns s' w')
    (hhost : e.host = h) (hhome : e.committee = List.ofFn a) (hseat : k.host e.party = h) (hkh : k.host h = h)
    (hsv : savedIn X e.called b = some r0) (hros : List.ofFn a = hashOf X r0.committee)
    (hzc : zc.1 = e.party ∧ zc.2.1.rho = e.rho ∧ zc.2.1.t = e.t ∧ zc.2.2 = r0.share) (hrT : r0.rho = e.rho ∧ r0.t = e.t)
    (hfresh : ∀ e' ∈ s.stored, ¬ (e'.host = h ∧ e'.committee = e.committee))
    (hex : ∀ h' a' r, w.HoldsShare k h' a' r → (s.stored.findIdx? fun e => e.host = h' ∧ e.committee = List.ofFn a').isSome)
    (hmade : r0.origin = [] → ∀ x ∈ w.committees, x.2 = r0.committee → ∃ e ∈ st'.runs, e.transcript.task = .keygen x.1)
    (hhanded : r0.origin ≠ [] → ∀ p y dd, (h, p, y, dd) ∈ w.ledger.runs → p = pr → y = y0 →
      ∃ e ∈ st'.runs, ∃ S key ρ, e.transcript.task = .reshare S key ρ ∧ (∀ j, j ∈ S ↔ w.SignsIn dd j) ∧
        key.rho = r0.rho ∧ key.t = r0.t ∧ (∃ x ∈ w.committees, x.1 = key.committee ∧ ∃ q ∈ decodeParts dd, hashOf X x.2 = q.getD 3 []) ∧
        ∃ x ∈ w.committees, x.1 = ρ ∧ x.2 = r0.committee)
    (hrep : (r0.report X).committee = e.committee ∧ (r0.report X).name = e.called ∧ (r0.report X).rho = e.rho ∧
      (r0.report X).t = e.t ∧ (G.committee e.party, e.committee) ∈ d.committees)
    (hnames : ∀ y ∈ d.disk, y.2.committee = (r0.report X).committee → y.2.name = (r0.report X).name → y.2 = r0.report X)
    (hone : ∀ h' a' r', w.HoldsShare k h' a' r' → r'.called = r0.called → r'.report X = r0.report X) :
    LedgerTied k X s' d' st' w' := by
  have hdisk : ∀ h' a', w'.disk h' a' = if h' = h ∧ a' = a then some b else w.disk h' a' := by
    intro h' a'; rw [hk]
    by_cases e1 : h' = h
    · subst e1; rw [update_self]; by_cases e2 : a' = a
      · subst e2; simp
      · simp [update_of_ne e2, e2]
    · simp [update_of_ne e1, e1]
  have hold : ∀ h' a' r, w.HoldsShare k h' a' r → w'.HoldsShare k h' a' r := by
    rintro h' a' r ⟨u1, u2, b', u3, u4⟩
    refine ⟨u1, u2, b', ?_, u4⟩
    rw [hdisk]; split_ifs with hc
    · obtain ⟨rfl, rfl⟩ := hc; rw [hlack] at u3; cases u3
    · exact u3
  have hnew : ∀ h' a' r, w'.HoldsShare k h' a' r → w.HoldsShare k h' a' r ∨ (h' = h ∧ a' = a ∧ r = r0) := by
    rintro h' a' r ⟨u1, u2, b', u3, u4⟩
    rw [hdisk] at u3
    split_ifs at u3 with hc
    · obtain ⟨rfl, rfl⟩ := hc
      obtain rfl := Option.some_inj.mp u3
      exact Or.inr ⟨rfl, rfl, savedIn_same u4 hsv⟩
    · exact Or.inl ⟨u1, u2, b', u3, u4⟩
  have hplace : ∀ h' a' r, w.HoldsShare k h' a' r → s'.placeOf h' a' = s.placeOf h' a' + 1 := by
    intro h' a' r hw
    have hex' := hex h' a' r hw
    have hne : ¬ (e.host = h' ∧ e.committee = List.ofFn a') := by
      rintro ⟨e1, e2⟩
      have ha' : a' = a := List.ofFn_injective (e2.symm.trans hhome)
      subst ha'
      rw [← e1, hhost] at hw
      obtain ⟨-, -, b', u3, -⟩ := hw
      rw [hlack] at u3; cases u3
    have := placeOf_cons_of (s := s) (e := e) hex' hne
    simpa only [St.placeOf, hs] using this
  have hplace0 : s'.placeOf h a = 0 := by
    simp only [St.placeOf, hs, List.findIdx?_cons]
    rw [if_pos (by simp [hhost, hhome])]; rfl
  have hrec0 : w'.HoldsShare k h a r0 := ⟨hkh, hros, b, by rw [hdisk]; simp, by
    obtain ⟨-, -, hc, -⟩ := savedIn_eq_some.1 hsv; rw [hc]; exact hsv⟩
  have hlw : ∀ h' a', w'.ledger.wrote h' a' = if h' = h ∧ a' = a then some (pr, some y0) else w.ledger.wrote h' a' := by
    intro h' a'
    obtain ⟨cm, pr', n', rfl⟩ := hxc
    rw [hled]
    simp only [Ledger.files]
    by_cases e1 : h' = h
    · subst e1
      rw [update_self, hL.disks]
      by_cases e2 : a' = a
      · subst e2; simp [hlack]
      · simp [update_of_ne e2, e2]
    · simp [update_of_ne e1, e1]
  have hldk : w'.ledger.disks = w'.disk := by
    rw [hled, hk]; simp only [Ledger.files, hL.disks]
  have hlo : w'.ledger.opened = w.ledger.opened := by rw [hled]; rfl
  have hls : w'.ledger.spent = w.ledger.spent := by rw [hled]; rfl
  have hlv : w'.ledger.vouched = w.ledger.vouched := by rw [hled]; rfl
  have hlr : w'.ledger.runs = w.ledger.runs := by rw [hled]; rfl
  have hlwv : w'.ledger.sessions = w.ledger.sessions := by rw [hled]; rfl
  have hseats : ∀ dd j, w'.SignsIn dd j ↔ w.SignsIn dd j := by intro dd j; simp only [World.SignsIn, hr]
  refine {
    opened := fun j m hm => ?_
    spent := fun j gr hg => hls ▸ hL.spent j gr (hds ▸ hg)
    vouched := fun j rep hv => hlv ▸ hL.vouched j rep (hdv ▸ hv)
    recs := ?_
    shares := fun h' a' r hw => ?_
    phases := fun y hy => ?_
    committeesOnce := by rw [hr]; exact hL.committeesOnce
    filed := fun h' a' b' hb => ?_
    made := fun h' a' r hw ho x hx hxr => ?_
    reshared := fun h' a' r p y dd hw ho hwr hrn => ?_
    keyGrants := fun j gr hg => hL.keyGrants j gr (hds ▸ hg)
    dutyRec := fun j rep hj => ?_
    storedRep := fun e' he' => ?_
    diskNames := ?_
    oneReport := fun h1 a1 r1 h2 a2 r2 hw1 hw2 hc => ?_
    approved := hap
    readyRuns := hrr
    disks := hldk
    grants := hgr }
  · obtain ⟨y, hy, e1, e2⟩ := hL.opened j m (hdo ▸ hm); exact ⟨y, hr ▸ hy, e1, hlo ▸ e2⟩
  · refine ⟨by rw [hs, hrecs']; simp [hL.recs.1], fun i e' he' => ?_⟩
    rw [hs] at he'
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he'
      subst he'
      exact ⟨zc, by rw [hrecs']; rfl, hzc.1, hzc.2.1, hzc.2.2.1⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at he'
      obtain ⟨y, e1, e2⟩ := hL.recs.2 i e' he'
      exact ⟨y, by rw [hrecs']; simpa using e1, e2⟩
  · rcases hnew h' a' r hw with hw0 | ⟨rfl, rfl, rfl⟩
    · obtain ⟨y, e1, e2⟩ := hL.shares h' a' r hw0
      exact ⟨y, by rw [hplace h' a' r hw0, hrecs']; simpa using e1, e2⟩
    · exact ⟨zc, by rw [hplace0, hrecs']; rfl, hzc.2.2.2, by rw [hzc.2.1, hrT.1], by rw [hzc.2.2.1, hrT.2]⟩
  · obtain ⟨x, hx, dd, hdd', e1, e2, a', rec', hrec, e3, z', e4, e5⟩ := hL.phases y (hwaves' ▸ hy)
    exact ⟨x, hlwv ▸ hx, dd, hlr ▸ hdd', e1, fun j => (hseats dd j).trans (e2 j), a', rec', hold _ _ _ hrec, e3, z',
      by rw [hplace _ _ _ hrec, hrecs']; simpa using e4, e5⟩
  · rw [hdisk] at hb
    split_ifs at hb with hc
    · obtain ⟨rfl, rfl⟩ := hc; exact ⟨pr, y0, by rw [hlw]; simp⟩
    · obtain ⟨p, y, e1⟩ := hL.filed h' a' b' hb; exact ⟨p, y, by rw [hlw, if_neg hc]; exact e1⟩
  · rcases hnew h' a' r hw with hw0 | ⟨rfl, rfl, rfl⟩
    · obtain ⟨e1, he1, e2⟩ := hL.made h' a' r hw0 ho x (hr ▸ hx) hxr
      obtain ⟨e', he', e3⟩ := hruns' e1 he1
      exact ⟨e', he', e3.trans e2⟩
    · exact hmade ho x (hr ▸ hx) hxr
  · rcases hnew h' a' r hw with hw0 | ⟨rfl, rfl, rfl⟩
    · have hc : ¬ (h' = h ∧ a' = a) := by
        rintro ⟨rfl, rfl⟩; obtain ⟨-, -, b', u3, -⟩ := hw0; rw [hlack] at u3; cases u3
      rw [hlw, if_neg hc] at hwr
      obtain ⟨e1, he1, S, key, ρ, f1, f2, f3, f4, ⟨x, hx, f5, f6⟩, ⟨x', hx', f7, f8⟩⟩ :=
        hL.reshared h' a' r p y dd hw0 ho hwr (hlr ▸ hrn)
      obtain ⟨e', he', f0⟩ := hruns' e1 he1
      exact ⟨e', he', S, key, ρ, f0.trans f1, fun j => (f2 j).trans (hseats dd j).symm, f3, f4, ⟨x, hr ▸ hx, f5, f6⟩,
        ⟨x', hr ▸ hx', f7, f8⟩⟩
    · rw [hlw] at hwr
      simp only [and_self, if_true, Option.some.injEq, Prod.mk.injEq] at hwr
      obtain ⟨rfl, rfl⟩ := hwr
      obtain ⟨e', he', S, key, ρ, f1, f2, f3, f4, ⟨x, hx, f5, f6⟩, ⟨x', hx', f7, f8⟩⟩ :=
        hhanded ho pr y0 dd (hlr ▸ hrn) rfl rfl
      exact ⟨e', he', S, key, ρ, f1, fun j => (f2 j).trans (hseats dd j).symm, f3, f4, ⟨x, hr ▸ hx, f5, f6⟩,
        ⟨x', hr ▸ hx', f7, f8⟩⟩
  · rw [hdd] at hj
    rcases List.mem_cons.1 hj with heq | hj'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨a, r0, by rw [hseat]; exact hrec0, rfl⟩
    · obtain ⟨a', r', hw', e'⟩ := hL.dutyRec j rep hj'; exact ⟨a', r', hold _ _ _ hw', e'⟩
  · rw [hs] at he'
    rcases List.mem_cons.1 he' with rfl | he''
    · exact ⟨r0.report X, by rw [hdd]; exact List.mem_cons_self, hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1,
        by rw [hdr]; exact hrep.2.2.2.2⟩
    · obtain ⟨rep, h1, h2, h3, h4, h5, h6⟩ := hL.storedRep e' he''
      exact ⟨rep, by rw [hdd]; exact List.mem_cons_of_mem _ h1, h2, h3, h4, h5, by rw [hdr]; exact h6⟩
  · rw [hdd]
    intro y hy y' hy' e1 e2
    rcases List.mem_cons.1 hy with rfl | hy0 <;> rcases List.mem_cons.1 hy' with rfl | hy0'
    · rfl
    · exact (hnames y' hy0' e1.symm e2.symm).symm
    · exact hnames y hy0 e1 e2
    · exact hL.diskNames y hy0 y' hy0' e1 e2
  · rcases hnew h1 a1 r1 hw1 with hw1' | ⟨rfl, rfl, rfl⟩ <;> rcases hnew h2 a2 r2 hw2 with hw2' | ⟨rfl, rfl, rfl⟩
    · exact hL.oneReport h1 a1 r1 h2 a2 r2 hw1' hw2' hc
    · exact hone h1 a1 r1 hw1' hc
    · exact (hone h2 a2 r2 hw2' hc.symm).symm
    · rfl

theorem DiskTied.store {s s' : St G} {d d' : Hosts G} {h : Party G} {disk : Dig → Option Bytes} {e : KeptShare G}
    {b : Bytes} {r0 : Saved} (hD : DiskTied k X s d h disk)
    (hs : s'.stored = e :: s.stored ∧ s'.committees = s.committees ∧ s'.pk = s.pk)
    (hdd : d'.disk = (e.party, r0.report X) :: d.disk) (hlack : disk (digOf e.committee) = none) (hhost : e.host = h)
    (hseat : k.host e.party = h) (hlen : e.committee.length = 64) (hsv : savedIn X e.called b = some r0)
    (hfit : r0.Fits ∧ r0.bytes X = b) (hroster : hashOf X r0.committee = e.committee) (hrT : r0.rho = e.rho ∧ r0.t = e.t)
    (hread : diskKeyShare X (s.pk h) (update disk (digOf e.committee) (some b)) e.committee e.called = some (r0, b))
    (hpt : r0.party = G.point e.party) (hros : ∃ ρ, s.committeeBy e.committee = some (ρ, r0.committee))
    (hfresh : ∀ e' ∈ s.stored, e'.host = h → e'.committee ≠ e.committee) :
    DiskTied k X s' d' h (update disk (digOf e.committee) (some b)) := by
  have ed : List.ofFn (digOf e.committee) = e.committee := ofFn_fix 64 e.committee hlen
  have hby : ∀ y, s'.committeeBy y = s.committeeBy y := fun y => by simp only [St.committeeBy, hs.2.1]
  have hother : ∀ y, y.length = 64 → y ≠ e.committee → digOf y ≠ digOf e.committee := fun y hy hne hh =>
    hne (by rw [← ofFn_fix 64 y hy, ← ed]; exact congrArg List.ofFn hh)
  refine ⟨fun a b' hb => ?_, fun e' he' hh => ?_, fun y hy hk => ?_, fun y nm hy hnm => ?_, fun y nm r b' hy hr => ?_⟩
  · by_cases ea : a = digOf e.committee
    · subst ea
      rw [update_self] at hb; obtain rfl := Option.some_inj.mp hb
      refine ⟨e, by rw [hs.1]; exact List.mem_cons_self, hhost, hseat, ed.symm, r0, hsv, hroster, hrT.1, hrT.2, ?_⟩
      rw [hdd]; exact List.mem_cons_self
    · rw [update_of_ne ea] at hb
      obtain ⟨e', he', u1, u2, u3, r, u4, u5, u6, u7, u8⟩ := hD.toStored a b' hb
      exact ⟨e', by rw [hs.1]; exact List.mem_cons_of_mem _ he', u1, u2, u3, r, u4, u5, u6, u7,
        by rw [hdd]; exact List.mem_cons_of_mem _ u8⟩
  · rw [hs.1] at he'
    rcases List.mem_cons.1 he' with rfl | he''
    · exact ⟨digOf e'.committee, b, ed, by rw [update_self]⟩
    · obtain ⟨a, b', u1, u2⟩ := hD.ofStored e' he'' hh
      have hne : a ≠ digOf e.committee := by
        rintro rfl; rw [hlack] at u2; cases u2
      exact ⟨a, b', u1, by rw [update_of_ne hne]; exact u2⟩
  · rw [hdd] at hy
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact ⟨e, by rw [hs.1]; exact List.mem_cons_self, rfl, by simpa [Saved.report, hashOf] using hroster.symm, hhost⟩
    · obtain ⟨e', he', u1, u2, u3⟩ := hD.ofDuty y hy' hk
      exact ⟨e', by rw [hs.1]; exact List.mem_cons_of_mem _ he', u1, u2, u3⟩
  · rw [hs.2.2, hs.1, List.find?_cons]
    by_cases ey : y = e.committee
    · subst ey
      by_cases en : nm = e.called
      · subst en
        rw [hread]
        simp [hhost, hpt, hrT.1, hrT.2]
      · have hnone : diskKeyShare X (s.pk h) (update disk (digOf e.committee) (some b)) e.committee nm = none := by
          have hc : r0.called = e.called := (savedIn_eq_some.1 hsv).2.2.1
          simp only [diskKeyShare, update_self]
          rw [← hfit.2, savedIn_other X hfit.1 (by rw [hc]; exact en)]
        rw [hnone]
        have en' : ¬ (e.called = nm) := fun hh => en hh.symm
        simp only [en', and_false, false_and, decide_false, Option.map_none]
        symm
        rw [Option.map_eq_none_iff, List.find?_eq_none]
        intro e' he' hc
        simp only [decide_eq_true_eq] at hc
        exact hfresh e' he' hc.2.2 hc.1
    · have hd1 : diskKeyShare X (s.pk h) (update disk (digOf e.committee) (some b)) y nm = diskKeyShare X (s.pk h) disk y nm := by
        simp only [diskKeyShare, update_of_ne (hother y hy ey)]
      rw [hd1, hD.keyShares y nm hy hnm]
      have ey' : ¬ (e.committee = y) := fun hh => ey hh.symm
      simp [ey']
  · by_cases ey : y = e.committee
    · subst ey
      simp only [diskKeyShare, update_self] at hr
      rw [hby]
      split at hr
      · cases hr
      · rename_i r1 hr1
        have e1 : r1 = r0 := savedIn_same hr1 hsv
        subst e1
        split at hr
        · split_ifs at hr; obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_inj.mp hr); exact hros
        · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_inj.mp hr); exact hros
    · have hd1 : diskKeyShare X (s'.pk h) (update disk (digOf e.committee) (some b)) y nm = diskKeyShare X (s.pk h) disk y nm := by
        simp only [diskKeyShare, update_of_ne (hother y hy ey), hs.2.2]
      rw [hd1] at hr
      rw [hby]; exact hD.committees y nm r b' hy hr

theorem DiskTied.store_other {s s' : St G} {d d' : Hosts G} {h h' : Party G} {disk : Dig → Option Bytes}
    {e : KeptShare G} {rep : Report} (hD : DiskTied k X s d h' disk)
    (hs : s'.stored = e :: s.stored ∧ s'.committees = s.committees ∧ s'.pk = s.pk) (hdd : d'.disk = (e.party, rep) :: d.disk)
    (hhost : e.host = h) (hseat : k.host e.party = h) (hne : h' ≠ h) : DiskTied k X s' d' h' disk := by
  have hby : ∀ y, s'.committeeBy y = s.committeeBy y := fun y => by simp only [St.committeeBy, hs.2.1]
  refine ⟨fun a b' hb => ?_, fun e' he' hh => ?_, fun y hy hk => ?_, fun y nm hy hnm => ?_, fun y nm r b' hy hr => ?_⟩
  · obtain ⟨e', he', u1, u2, u3, r, u4, u5, u6, u7, u8⟩ := hD.toStored a b' hb
    exact ⟨e', by rw [hs.1]; exact List.mem_cons_of_mem _ he', u1, u2, u3, r, u4, u5, u6, u7,
      by rw [hdd]; exact List.mem_cons_of_mem _ u8⟩
  · rw [hs.1] at he'
    rcases List.mem_cons.1 he' with rfl | he''
    · exact absurd (hhost.symm.trans hh) (Ne.symm hne)
    · exact hD.ofStored e' he'' hh
  · rw [hdd] at hy
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact absurd (hseat.symm.trans hk) (Ne.symm hne)
    · obtain ⟨e', he', u1, u2, u3⟩ := hD.ofDuty y hy' hk
      exact ⟨e', by rw [hs.1]; exact List.mem_cons_of_mem _ he', u1, u2, u3⟩
  · rw [hs.2.2, hs.1, List.find?_cons, hD.keyShares y nm hy hnm]
    have : ¬ (e.host = h') := fun hh => hne (hh.symm.trans hhost)
    simp [this]
  · rw [hs.2.2] at hr; rw [hby]; exact hD.committees y nm r b' hy hr

theorem StoredTied.store {s s' : St G} {e : KeptShare G} (hS : StoredTied X s) (hs : s'.stored = e :: s.stored)
    (hkey : e.key = X.keyHash e.rho e.t) (hfresh : ∀ e' ∈ s.stored, e'.host = e.host → e'.committee ≠ e.committee)
    (hon : e.party ∉ G.corrupt) : StoredTied X s' := by
  refine ⟨fun e' he' => ?_, fun e1 he1 e2 he2 hh hm => ?_, fun e' he' => ?_⟩
  · rw [hs] at he'; rcases List.mem_cons.1 he' with rfl | he''
    · exact hkey
    · exact hS.keys e' he''
  · rw [hs] at he1 he2
    rcases List.mem_cons.1 he1 with rfl | he1' <;> rcases List.mem_cons.1 he2 with rfl | he2'
    · rfl
    · exact absurd hm.symm (hfresh e2 he2' hh.symm)
    · exact absurd hm (hfresh e1 he1' hh)
    · exact hS.once e1 he1' e2 he2' hh hm
  · rw [hs] at he'; rcases List.mem_cons.1 he' with rfl | he''
    · exact hon
    · exact hS.honest e' he''

theorem WireTied.store {s s' : St G} {d d' : Hosts G} {ws ws' : Wires G} {e : KeptShare G}
    {yw : Party G × Bytes × KeyInfo × (Party G → ℕ)} (hW : WireTied s d ws)
    (hs : s'.stored = e :: s.stored ∧ s'.committees = s.committees ∧ s'.links = s.links)
    (hws : ws'.committees = ws.committees ∧ ws'.links.length = ws.links.length ∧ ws'.stored = yw :: ws.stored)
    (htr : d'.traces.length = d.traces.length)
    (hyw : yw.1 = e.party ∧ yw.2.1 = e.called ∧ yw.2.2.1.rho = e.rho ∧ yw.2.2.1.t = e.t ∧
      ∃ x ∈ s.committees, x.2.2 = e.committee ∧ yw.2.2.1.committee = x.1) : WireTied s' d' ws' := by
  refine ⟨by rw [hws.1, hs.2.1]; exact hW.committees, by rw [hws.2.1, hs.2.2]; exact hW.links,
    by rw [htr, hs.2.2]; exact hW.traces, fun e' he' => ?_, fun y hy => ?_⟩
  · rw [hs.1] at he'
    rcases List.mem_cons.1 he' with rfl | he''
    · obtain ⟨a1, a2, a3, a4, x, hx, a5, a6⟩ := hyw
      exact ⟨yw, by rw [hws.2.2]; exact List.mem_cons_self, a1, a2, a3, a4, x, by rw [hs.2.1]; exact hx, a5, a6⟩
    · obtain ⟨y, hy, a1, a2, a3, a4, x, hx, a5, a6⟩ := hW.recs e' he''
      exact ⟨y, by rw [hws.2.2]; exact List.mem_cons_of_mem _ hy, a1, a2, a3, a4, x, by rw [hs.2.1]; exact hx, a5, a6⟩
  · rw [hws.2.2] at hy
    rcases List.mem_cons.1 hy with rfl | hy'
    · obtain ⟨a1, a2, a3, a4, x, hx, a5, a6⟩ := hyw
      exact ⟨e, by rw [hs.1]; exact List.mem_cons_self, a1, a2, a3, a4, x, by rw [hs.2.1]; exact hx, a5, a6⟩
    · obtain ⟨e', he', a1, a2, a3, a4, x, hx, a5, a6⟩ := hW.recsOf y hy'
      exact ⟨e', by rw [hs.1]; exact List.mem_cons_of_mem _ he', a1, a2, a3, a4, x, by rw [hs.2.1]; exact hx, a5, a6⟩

theorem PartyTie.stored_other {D B' : Type} {s s' : St G} {h' : Party G} {p : Proc G} {q : PartyQ D B' ApprovalsQ}
    {e : KeptShare G} (hm : PartyTie X s h' p q) (hs : s'.stored = e :: s.stored ∧ s'.committees = s.committees ∧ s'.pk = s.pk)
    (hne : e.host ≠ h') : PartyTie X s' h' p q := by
  have hby : ∀ y, s'.committeeBy y = s.committeeBy y := fun y => by simp only [St.committeeBy, hs.2.1]
  obtain ⟨r1, d1, o1, k1, hh, hj, rc, ro, hm1, la⟩ := hm
  refine ⟨r1, d1, by rw [hs.2.2]; exact o1, k1, fun nm y l1 l2 => ?_, fun nm y l1 l2 => ?_, fun y nm l1 l2 => ?_,
    fun y nm r b hl hb => ?_, by rw [hby]; exact hm1, fun y ρ d hρ => ?_⟩
  · obtain ⟨a, b⟩ := hh nm y l1 l2; exact ⟨a, fun d n hq => by rw [hby]; exact b d n hq⟩
  · obtain ⟨a, b⟩ := hj nm y l1 l2
    refine ⟨a, fun jq n hq => ?_⟩
    obtain ⟨c1, e0, x1, x2, x3, x4⟩ := b jq n hq
    exact ⟨fun ρ d' hρ => c1 ρ d' (by rw [← hby]; exact hρ), e0, x1, x2, fun ρ d' hρ => x3 ρ d' (by rw [← hby]; exact hρ), x4⟩
  · rw [rc y nm l1 l2, hs.1, List.find?_cons]
    simp [hne]
  · rw [hby]; exact ro y nm r b hl hb
  · rw [hby] at hρ; exact la y ρ d hρ

theorem procTied_stored_other {K : Kem} {s s' : St G} {d : Hosts G} {os : OnState G} {h' : Party G} {p : Proc G}
    {q : SignerQ B W} {e : KeptShare G} (hpt : ProcTied pq K X s d os h' p q)
    (hs : s'.stored = e :: s.stored ∧ s'.committees = s.committees ∧ s'.pk = s.pk) (hl : s'.links = s.links) (hne : e.host ≠ h') :
    ProcTied pq K X s' d os h' p q :=
  { hpt with mem := PartyTie.stored_other hpt.mem hs hne, runs := hs.2.1 ▸ hpt.runs, startedLe := hl ▸ hpt.startedLe }

section
variable {o : Option ℕ} {os os' : OnState G} (hF : Framed o os os') (hN : NamesIn os) (hsh : ∀ tk j v, os.1.2.2.2.share tk j = some v → os'.1.2.2.2.share tk j = some v)
include hF hN hsh

theorem rfs_joined_framed {K : Kem} {β : Type} {view : β → Ending} {d : Duty G} {c : ℕ} (hc : o ≠ some c) {p : Paused G β}
    (h : Joined K view d os c p) : Joined K view d os' c p :=
  Joined.frame h (fun rest m => rf_mirrorE_framed hF hN hc m) (fun _ _ _ _ _ m => rf_mirrorL_framed hF hN hc m)
    (fun v e => hsh _ _ v e)

theorem rfs_joinedAny_framed {K : Kem} {β : Type} {view : β → Ending} {d : Duty G} {c : ℕ} (hc : o ≠ some c) {p : Paused G β}
    (h : JoinedAny K view d os c p) : JoinedAny K view d os' c p := by
  rcases h with ⟨hnh, hj⟩ | ⟨hh, rest, hm, hr⟩
  · exact .inl ⟨hnh, rfs_joined_framed hF hN hsh hc hj⟩
  · exact .inr ⟨hh, rest, rf_mirrorEH_framed hF hN hc hm, hr⟩

variable {B W : Type}
theorem rfs_chainTied_framed {pq : QParts B W} {K : Kem} {X : Tables} {rs : List (ℕ × Bytes × Bytes)} {r : RunOf G}
    {ch : Chain (DutyQ B W)} (hc : o ≠ some r.c) (h : ChainTied pq K X rs os r ch) : ChainTied pq K X rs os' r ch := by
  obtain ⟨γ, P, p, R, view, d, t, hR, hm, hat, hj, hhelp, hr, hns, hsw, hfp, hAt, hst, hl, hsp⟩ := h
  exact ⟨γ, P, p, R, view, d, t, hR, hm, hat, rfs_joinedAny_framed hF hN hsh hc hj, hhelp, hr, hns, hsw, hfp, hAt, hst, hl, hsp⟩

theorem rfs_runsTied_framed {pq : QParts B W} {K : Kem} {X : Tables} {rs : List (ℕ × Bytes × Bytes)} {p : Proc G}
    {q : PartyQ (DutyQ B W) B ApprovalsQ} (hc : ∀ e ∈ p.runs, o ≠ some e.2.c) (h : RunsTied pq K X rs os p q) :
    RunsTied pq K X rs os' p q :=
  fun c0 o0 f ch hw => let ⟨r, hr, e1, e2, e3, e4⟩ := h c0 o0 f ch hw
    ⟨r, hr, e1, e2, e3, rfs_chainTied_framed hF hN hsh (hc r hr) e4⟩

theorem rfs_procTied_framed {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d : Hosts G} {h : Party G}
    {p : Proc G} {q : SignerQ B W} (hp : ProcTied pq K X s d os h p q) (hc : ∀ e ∈ p.runs, o ≠ some e.2.c)
    (hlt : ∀ e ∈ p.runs, e.2.c < os.1.1.links.length) : ProcTied pq K X s d os' h p q := by
  refine { hp with
    runs := rfs_runsTied_framed hF hN hsh hc hp.runs
    closed := fun e he hw => ⟨fun l hl => ?_, (hp.closed e he hw).2⟩
    seeded := ?_ }
  · have hl0 : os.1.1.links[e.2.c]? = some (os.1.1.links[e.2.c]'(hlt e he)) := List.getElem?_eq_getElem _
    obtain ⟨hl1, -⟩ := hF.links e.2.c _ (hc e he) hl0
    rw [hl1] at hl; obtain rfl := Option.some_inj.mp hl
    exact (hp.closed e he hw).1 _ hl0
  · rw [hF.seeds]; exact hp.seeded
end

theorem replyMove_frame_store {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t t' : Beside k N fin out last}
    {hedge : Bytes} {cnt c : ℕ} {ch0 : Pick} {cm pr : Bytes} {f : Feed} {zc : Party G × KeyInfo × Vals}
    {yw : Party G × Bytes × KeyInfo × (Party G → ℕ)}
    (ht : Tied k N fin out last X pq n hist w t)
    (hbelow : t'.below = joined (wireAt k X ch0 (.reply c cm pr) (t.below.hedged hedge cnt).1.1
        ((t.below.hedged hedge cnt).1.2.2, (t.below.hedged hedge cnt).2) f).2.1)
    (hrec : t'.below.1.2.2.2.stored = zc :: t.below.1.2.2.2.stored) (hwrec : t'.below.1.1.stored = yw :: t.below.1.1.stored)
    (hzy : zc.1 = yw.1 ∧ zc.2.1 = yw.2.2.1) (hfresh : ∀ y ∈ t.state.stored, y.1 = zc.1 → y.2.1 ≠ zc.2.1) :
    (∀ tk j v, t.below.1.2.2.2.share tk j = some v → t'.below.1.2.2.2.share tk j = some v) ∧
    (t'.state.stored = zc :: t.state.stored ∧ t'.state.sessions = t.state.sessions ∧
      (∀ e ∈ t.state.runs, ∃ e' ∈ t'.state.runs, e'.transcript.task = e.transcript.task) ∧ ∀ x ∈ t.state.reports, x ∈ t'.state.reports) ∧
    t'.state.attemptsSpent ≤ 32 * (n + 1) ∧ t'.wires.links.length = t.wires.links.length ∧ t'.wires.stored = yw :: t.wires.stored ∧
    BelowTied k t.st t'.below t'.state w.pk := by
  obtain ⟨e1, e2, e3, e4, new, e5⟩ := wire_reply_keeps k X ch0 (s := t.below.hedged hedge cnt) ht.coreBare c cm pr f
  obtain ⟨b1, b2, b3, b4⟩ := wire_reply_below k X ch0 (s := t.below.hedged hedge cnt) ht.coreBare c cm pr f
  rw [← hbelow] at e1 e2 e3 e4 e5 b1 b2 b3 b4
  have hbt : BelowTied k t.st t'.below t'.state w.pk := by
    obtain ⟨r1, r2, r3, r4, r5⟩ := ht.below
    refine ⟨by rw [b1]; exact r1, fun c' => by rw [b2 (fun j tk => decide (tk.IsLeader j ∧ tk.cap.1 = c'))]; exact r2 c',
      fun y hy => ?_, by rw [b3]; exact r4, by rw [b4]; exact r5⟩
    rw [hwrec] at hy
    rcases List.mem_cons.1 hy with rfl | hy0
    · exact ⟨zc, by show zc ∈ t'.below.1.2.2.2.stored; rw [hrec]; exact List.mem_cons_self, hzy.1, hzy.2⟩
    · obtain ⟨z, hz, z1, z2⟩ := r3 y hy0
      exact ⟨z, by show z ∈ t'.below.1.2.2.2.stored; rw [hrec]; exact List.mem_cons_of_mem _ hz, z1, z2⟩
  refine ⟨fun tk j v hv => ?_, ⟨hrec, e2, e4, fun x hx => ?_⟩, ?_, e1, hwrec, hbt⟩
  · refine share_grows (new := [zc]) (by rw [hrec]; rfl) hv fun y hy y' hy' h1 h2 => ?_
    simp only [List.mem_singleton] at hy
    subst hy
    exact (hfresh y' hy' (h2.trans h1.symm)).symm
  · show x ∈ t'.below.1.2.2.2.reports
    rw [e5]; exact List.mem_append_right _ hx
  · show t'.below.1.2.2.2.attemptsSpent ≤ 32 * (n + 1)
    rw [e3]; have := ht.count.2.2; exact le_trans this (by omega)

structure StoreAdds (k : Kit G) (X : Tables) {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {P : Program G} (t : Beside k N fin out last) (w : World P X)
    (h : Party G) (e : KeptShare G) (bytes : Bytes) (r0 : Saved) (zc : Party G × KeyInfo × Vals)
    (yw : Party G × Bytes × KeyInfo × (Party G → ℕ)) (hist' : List Point) : Prop where
  host : e.host = h
  partyHost : k.host e.party = h
  honest : e.party ∉ G.corrupt
  key : e.key = X.keyHash e.rho e.t
  fresh : ∀ e' ∈ t.st.stored, e'.host = h → e'.committee ≠ e.committee
  lack : w.disk h (digOf e.committee) = none
  len : e.committee.length = 64
  fit : bytes.length < 2 ^ 64
  saved : savedIn X e.called bytes = some r0
  bytesOf : r0.Fits ∧ r0.bytes X = bytes
  read : diskKeyShare X (t.st.pk h) (update (w.disk h) (digOf e.committee) (some bytes)) e.committee e.called = some (r0, bytes)
  pt : r0.party = G.point e.party
  committeeBy : ∃ ρ, t.st.committeeBy e.committee = some (ρ, r0.committee)
  committee : hashOf X r0.committee = e.committee ∧ ∃ x ∈ t.st.committees, x.2.2 = e.committee
  rhoT : r0.rho = e.rho ∧ r0.t = e.t
  wireRec : yw.1 = e.party ∧ yw.2.1 = e.called ∧ yw.2.2.1.rho = e.rho ∧ yw.2.2.1.t = e.t ∧
    ∃ x ∈ t.st.committees, x.2.2 = e.committee ∧ yw.2.2.1.committee = x.1
  coreRec : zc.1 = yw.1 ∧ zc.2.1 = yw.2.2.1 ∧ zc.2.2 = r0.share
  pairs : ∀ i ∈ G.members yw.2.2.1.committee, i ≠ yw.1 →
    t.below.2.1.pairs.getD (yw.2.2.2 i) [] = r0.pair (G.point i) ∧ yw.2.2.2 i < t.below.2.1.pairs.length
  kh : k.host h = h
  dutyCommittee : (G.committee e.party, e.committee) ∈ t.held.committees
  reportSame : ∀ y ∈ t.held.disk, y.2.name = (r0.report X).name → y.2 = r0.report X
  recSame : ∀ h' a' r', w.HoldsShare k h' a' r' → r'.called = r0.called → r'.report X = r0.report X
  partyFresh : ∀ e' ∈ t.st.stored, e'.party ≠ e.party
  coreFresh : ∀ y ∈ t.state.stored, y.1 = zc.1 → y.2.1 ≠ zc.2.1
  keySeen : (Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn e.rho, packT e.t, X.imageOf e.rho e.t]))) : Point) ∈ hist'

theorem tied_reply_store {n : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    {h : Party G} {q q' : SignerQ B W} {p p' : Proc G} {x : Public} {z : Shown} {d' : Hosts G} {b' : Lower k last}
    {hedge : Bytes} {cnt lc : ℕ} {ch0 : Pick} {mv : ByteMove G} {f : Feed} {t' : Beside k N fin out last}
    {e : KeptShare G} {bytes : Bytes} {r0 : Saved} {zc : Party G × KeyInfo × Vals} {yw : Party G × Bytes × KeyInfo × (Party G → ℕ)}
    (ht' : t' = ((({ t.st with stored := e :: t.st.stored } : St G).put h p', d', unfeed b') : Beside k N fin out last))
    (ht : Tied k N fin out last X pq n hist w t) (hh : ∀ z ∈ hist, z ∈ hist') (hgood : ∀ z ∈ hist', ¬ Bad X z)
    (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (hf : q'.party.host.files = update (w.disk h) (digOf e.committee) (some bytes)) (hro : q'.party.committee = q.party.committee)
    (hkg : q'.keyGens ≤ n + 1 ∧ q'.party.keyGens ≤ n + 1) (htk : q'.Takes X) (hbd : q'.party.Bounded)
    (hstarted : q'.party.started = q.party.started)
    (hab : q'.party.approvals = q.party.approvals)
    (hcalls : p'.calls = p.calls + 1) (hnum : p'.number = p.number) (happr : ∀ x ∈ p'.approved, x ∈ p.approved)
    (hruns : ∀ e ∈ p'.runs, e ∈ p.runs ∨
      (e.2.c = lc ∧ k.host e.2.party = h ∧ e.2.party ∉ G.corrupt ∧ ((e.2.kind = 1 ∨ e.2.kind = 4) → e.2.storedUnder.length = 64) ∧
        ∀ e' ∈ p'.runs, e'.2.c = lc → e' = e))
    (hrd : ∀ b rd, p'.ready.lookup b = some rd → p.ready.lookup b = some rd)
    (hlc : ∃ e ∈ p.runs, e.2.c = lc)
    (hmv : movedAt mv = some lc)
    (hbelow : t'.below =
      joined (wireAt k X ch0 mv (t.below.hedged hedge cnt).1.1
        ((t.below.hedged hedge cnt).1.2.2, (t.below.hedged hedge cnt).2) f).2.1)
    (hshare : ∀ tk j v, t.below.1.2.2.2.share tk j = some v →
      t'.below.1.2.2.2.share tk j = some v)
    (hstate : t'.state.stored = zc :: t.state.stored ∧ t'.state.sessions = t.state.sessions ∧
      (∀ e ∈ t.state.runs, ∃ e' ∈ t'.state.runs, e'.transcript.task = e.transcript.task) ∧ ∀ x ∈ t.state.reports, x ∈ t'.state.reports)
    (hmet : t'.state.attemptsSpent ≤ 32 * (n + 1))
    (hwl : t'.wires.links.length = t.wires.links.length) (hwrecs : t'.wires.stored = yw :: t.wires.stored)
    (hbt : BelowTied k t.st t'.below t'.state w.pk)
    (hd : d'.pk = t.held.pk ∧ d'.committees = t.held.committees ∧ d'.grants = t.held.grants ∧ d'.approved = t.held.approved ∧
      d'.disk = (e.party, r0.report X) :: t.held.disk ∧ d'.spent = t.held.spent ∧ d'.opened = t.held.opened ∧ d'.vouched = t.held.vouched)
    (hlen : d'.traces.length = t.held.traces.length) (hother : ∀ c', c' ≠ lc → d'.traces[c']? = t.held.traces[c']?)
    (hpt : ProcTied pq k.K X (({ t.st with stored := e :: t.st.stored } : St G).put h p') d'
      t'.below h p' q')
    (hready : ReadyTied X pq d' t'.below p' q')
    (happ : ApprovedTied X hist' d' h p' q')
    (hz : ∀ y v, z ≠ .started (some y) v)
    (hzr : (∀ rb, z ≠ .report rb) ∨ ReportsNamed k t'.below d' (w.take h x (.ok (z, q'))).2)
    (hnamed : ∀ e ∈ p'.runs, e.2.c = lc → (q'.party.waiting e.1).isSome → RunNamed t'.below d' e.2)
    (hwait : ∀ e ∈ p'.runs, e ∈ p.runs → (q'.party.waiting e.1).isSome → (q.party.waiting e.1).isSome)
    (hx : ∀ (L : Ledger G) (e : Logged G), e.call = x → Ledger.step X L e = L.files e)
    (hsf : StoreAdds k X t w h e bytes r0 zc yw hist') {y0 : Handle} (hstep : ∃ cm pr' n', x = .step y0 cm pr' n')
    (hy0 : y0.2 ≤ q'.party.started)
    (hmade : r0.origin = [] → ∀ x ∈ w.committees, x.2 = r0.committee → ∃ e ∈ t'.state.runs, e.transcript.task = .keygen x.1)
    (hhanded : r0.origin ≠ [] → ∀ p y dd, (h, p, y, dd) ∈ w.ledger.runs → p = (w.started h).1 → y = y0 →
      ∃ e ∈ t'.state.runs, ∃ S key ρ, e.transcript.task = .reshare S key ρ ∧ (∀ j, j ∈ S ↔ w.SignsIn dd j) ∧
        key.rho = r0.rho ∧ key.t = r0.t ∧ (∃ x ∈ w.committees, x.1 = key.committee ∧ ∃ q ∈ decodeParts dd, hashOf X x.2 = q.getD 3 []) ∧
        ∃ x ∈ w.committees, x.1 = ρ ∧ x.2 = r0.committee)
    (hxs : ∀ d, x ≠ .start d ∧ x ≠ .join d := by intro d; exact ⟨nofun, nofun⟩) :
    Tied k N fin out last X pq (n + 1) hist' (w.take h x (.ok (z, q'))).2 t' := by
  obtain ⟨hpt0, hc0, hk1, hk2, hf0⟩ := (ht.procs h).2 q p hq hp
  have hA0 : Apart (t.below.hedged hedge cnt) := ht.apart
  have hN0 : NamesIn (t.below.hedged hedge cnt) := ht.runsIn
  obtain ⟨hA1, hN1, hF1⟩ := wire_framed k X ch0 hA0 hN0 mv f
  rw [hmv] at hF1
  rw [← hbelow] at hA1 hN1 hF1
  have hsh : ∀ tk j v, (t.below.hedged hedge cnt).1.2.2.2.share tk j = some v → t'.below.1.2.2.2.share tk j = some v :=
    hshare
  obtain ⟨e0, he0, hlc0⟩ := hlc
  obtain ⟨hlb, hl1, hl2⟩ := ht.linksOnce
  have hothr : ∀ h' p₁, h' ≠ h → t.st.procs h' = some p₁ → ∀ e ∈ p₁.runs, some lc ≠ some e.2.c := by
    intro h' p₁ hne hp₁ e he hce
    have := (hl1 h p h' p₁ hp hp₁ e0 he0 e he (by rw [hlc0]; exact (Option.some_inj.mp hce))).1
    exact hne this.symm
  have hothy : ∀ h' p₁, t.st.procs h' = some p₁ → ∀ b rd, p₁.ready.lookup b = some rd → some lc ≠ some rd.c := by
    intro h' p₁ hp₁ b rd hrd hce
    exact hl2 h p h' p₁ hp hp₁ e0 he0 b rd hrd (by rw [hlc0]; exact Option.some_inj.mp hce)
  have hlt : ∀ h' p₁, t.st.procs h' = some p₁ → ∀ e ∈ p₁.runs, e.2.c < (t.below.hedged hedge cnt).1.1.links.length := by
    intro h' p₁ hp₁ e he
    have := (hlb h' p₁ hp₁).1 e he
    have hw := ht.wire.links
    show e.2.c < t.wires.links.length
    rw [hw]; exact this
  have hcore : CoreBare t'.below := by
    rw [hbelow]; exact coreBare_wire k X ch0 (s := t.below.hedged hedge cnt) ht.coreBare mv f
  have hseeds : t'.below.2.2.1 = t.below.2.2.1 := hF1.seeds
  have hwire := hF1.wire (by simp)
  have hheld : t'.held = d' := by rw [ht']; rfl
  have hd1 : d'.grants = t.held.grants := hd.2.2.1
  have hled : LedgerTied k X (({ t.st with stored := e :: t.st.stored } : St G).put h p') d' t'.state
      (w.take h x (.ok (z, q'))).2 := by
    rw [take_store w h x z q' hf hsf.lack (ht.fit h) hsf.fit]
    have hlg : ({ w with
          proc := update w.proc h (some q')
          calls := update w.calls h (w.calls h + 1)
          disk := update w.disk h (update (w.disk h) (digOf e.committee) (some bytes))
          log := ⟨h, (w.started h).1, (w.started h).2, x, z, update (w.disk h) (digOf e.committee) (some bytes)⟩ :: w.log } :
          World (partyQ pq) X).ledger =
        w.ledger.files ⟨h, (w.started h).1, (w.started h).2, x, z, update (w.disk h) (digOf e.committee) (some bytes)⟩ := by
      rw [ledger_cons w _ _ rfl]
      exact hx _ _ rfl
    have hap := aprr_of ht.ledger (s' := ({ t.st with stored := e :: t.st.stored } : St G).put h p')
      (w' := ({ w with
          proc := update w.proc h (some q')
          calls := update w.calls h (w.calls h + 1)
          disk := update w.disk h (update (w.disk h) (digOf e.committee) (some bytes))
          log := ⟨h, (w.started h).1, (w.started h).2, x, z, update (w.disk h) (digOf e.committee) (some bytes)⟩ :: w.log } :
          World (partyQ pq) X))
      (hsp_put (s := ({ t.st with stored := e :: t.st.stored } : St G)) hp happr hrd hnum)
      (by rw [hlg]; rfl) (by rw [hlg]; rfl) rfl
    have ed : List.ofFn (digOf e.committee) = e.committee := ofFn_fix 64 e.committee hsf.len
    have hc0 : r0.called = e.called := (savedIn_eq_some.1 hsf.saved).2.2.1
    refine LedgerTied.store ht.ledger (h := h) (a := digOf e.committee) (b := bytes) (e := e) (r0 := r0) (zc := zc)
      (pr := (w.started h).1) (ro := (w.started h).2) (xc := x) (z := z) (y0 := y0) rfl rfl hsf.lack hstep hlg rfl
      hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.2 hd.2.2.2.2.1 hd.2.1 hstate.1 hstate.2.1 hstate.2.2.1 ?_ hap.1 hap.2
      hsf.host ed.symm hsf.partyHost hsf.kh hsf.saved (by rw [ed]; exact hsf.committee.1.symm) ?_ hsf.rhoT
      (fun e' he' hh => hsf.fresh e' he' hh.1 hh.2) ?_ hmade hhanded ?_ ?_ ?_
    · intro h' hne
      rw [hlg]
      show (w.ledger.grants.filter fun x => x.1 = h' ∧ x.2.1 = (w.started h').1).map (·.2.2) = _
      rw [hd1]
      refine ht.ledger.grants h' ?_
      by_cases e1 : h' = h
      · intro h0; rw [e1, hq] at h0; cases h0
      · simpa [update_of_ne e1] using hne
    · obtain ⟨a1, a2, a3, a4, -⟩ := hsf.wireRec
      obtain ⟨c1, c2, c3⟩ := hsf.coreRec
      exact ⟨c1.trans a1, by rw [c2]; exact a3, by rw [c2]; exact a4, c3⟩
    · intro h' a' r hw
      obtain ⟨-, -, b', hb', -⟩ := hw
      obtain ⟨e', he', u1, -, u3, -⟩ := (ht.disks h').toStored a' b' hb'
      rw [List.findIdx?_isSome, List.any_eq_true]
      exact ⟨e', he', by simp [u1, u3]⟩
    · refine ⟨by simpa [Saved.report, hashOf] using hsf.committee.1, by simp [Saved.report, hc0], by simp [Saved.report, hsf.rhoT.1],
        by simp [Saved.report, hsf.rhoT.2], hsf.dutyCommittee⟩
    · intro y hy _ hn; exact hsf.reportSame y hy hn
    · exact hsf.recSame
  subst ht'
  rw [take_store w h x z q' hf hsf.lack (ht.fit h) hsf.fit] at hled ⊢
  refine { ht with
    pk := ⟨ht.pk.1, hd.1.trans ht.pk.2.1, ht.pk.2.2⟩
    committees := ht.committees.congr rfl hd.2.1 hh
    procs := fun h' => ?_
    ready := fun h' q₁ p₁ h1 h2 => ?_
    disks := fun h' => by
      by_cases e1 : h' = h
      · subst e1
        show DiskTied k X _ d' h' (update w.disk h' (update (w.disk h') (digOf e.committee) (some bytes)) h')
        rw [update_self]
        exact DiskTied.store (ht.disks h') ⟨rfl, rfl, rfl⟩ hd.2.2.2.2.1 hsf.lack hsf.host hsf.partyHost hsf.len hsf.saved
          hsf.bytesOf hsf.committee.1 hsf.rhoT hsf.read hsf.pt hsf.committeeBy (fun e' he' hh => hsf.fresh e' he' hh)
      · show DiskTied k X _ d' h' (update w.disk h (update (w.disk h) (digOf e.committee) (some bytes)) h')
        rw [update_of_ne e1]
        exact DiskTied.store_other (ht.disks h') ⟨rfl, rfl, rfl⟩ hd.2.2.2.2.1 hsf.host hsf.partyHost e1
    count := ⟨by show d'.traces.length ≤ 2 * (n + 1); rw [hlen]; have := ht.count.1; omega,
      by show t.st.links ≤ 2 * (n + 1); have := ht.count.2.1; omega, hmet⟩
    ledger := hled
    wire := WireTied.store ht.wire ⟨rfl, rfl, rfl⟩ ⟨hwire.2.1, hwl, hwrecs⟩ hlen hsf.wireRec
    titles := fun g hg => ht.titles g (hd1 ▸ hg)
    grantFacts := by
      show GrantFacts k t.st.committees d'.grants d'.disk
      rw [hd1, hd.2.2.2.2.1]
      obtain ⟨ga, go, gn⟩ := ht.grantFacts
      refine ⟨ga, fun g hg hj hn => let ⟨y, hy, u⟩ := go g hg hj hn; ⟨y, List.mem_cons_of_mem _ hy, u⟩,
        fun y hy y' hy' hk hn => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy0 <;> rcases List.mem_cons.1 hy' with rfl | hy0'
      · rfl
      · exact (hsf.reportSame y' hy0' hn.symm).symm
      · exact hsf.reportSame y hy0 hn
      · exact gn y hy0 y' hy0' hk hn
    caps := caps_cons w (t.st.put h p') _ hxs ht.caps _ rfl rfl
    reports := hzr.elim (fun hzr' => ReportsNamed.mono ht.reports (fun y hy => by
        have e0 := hwrecs; simp only [Beside.wires, Beside.below] at e0 ⊢; rw [e0]; exact List.mem_cons_of_mem _ hy)
      hstate.2.2.2 (fun y hy => by show y ∈ d'.disk; rw [hd.2.2.2.2.1]; exact List.mem_cons_of_mem _ hy) (fun e he => by
        rcases List.mem_cons.1 he with rfl | he
        · exact Or.inr hzr'
        · exact Or.inl he)) (by rw [take_store w h x z q' hf hsf.lack (ht.fit h) hsf.fit]; exact id)
    named := fun h' q₁ p₁ hq₁ hp₁ e1 he1 hw1 => by
      have hrw : ∀ y ∈ t.below.1.1.stored, y ∈ (Beside.below (((({ t.st with stored := e :: t.st.stored } : St G).put h p'), d',
          unfeed b') : Beside k N fin out last)).1.1.stored :=
        fun y hy => by have e0 := hwrecs; simp only [Beside.wires, Beside.below] at e0 ⊢; rw [e0]; exact List.mem_cons_of_mem _ hy
      have hdk : ∀ y ∈ t.held.disk, y ∈ d'.disk := fun y hy => by rw [hd.2.2.2.2.1]; exact List.mem_cons_of_mem _ hy
      by_cases e : h' = h
      · subst e
        simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
        subst this
        by_cases hc : e1.2.c = lc
        · exact hnamed e1 he1 hc hw1
        · rcases hruns e1 he1 with u | ⟨u, -⟩
          · have h0 := ht.named h' q p hq hp e1 u (hwait e1 he1 u hw1)
            exact RunNamed.framed (os := t.below.hedged hedge cnt) h0 hF1 (fun h0 => hc (Option.some_inj.mp h0).symm)
              (hlt h' p hp e1 u) hrw hdk
          · exact absurd u hc
      · simp only [update_of_ne e] at hq₁
        have hp₁' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.put, update_of_ne e] using hp₁
        have h0 := ht.named h' q₁ p₁ hq₁ hp₁' e1 he1 hw1
        exact RunNamed.framed (os := t.below.hedged hedge cnt) h0 hF1 (hothr h' p₁ e hp₁' e1 he1) (hlt h' p₁ hp₁' e1 he1) hrw hdk
    good := hgood
    coreBare := hcore
    below := ⟨hbt.runs, hbt.leads, hbt.recs, hbt.ring, hbt.pk⟩
    apart := hA1
    runsIn := hN1
    ringSeeds := by show _ = w.seeds; rw [hseeds]; exact ht.ringSeeds
    wired := ⟨by show (Beside.below _).1.1.pk = w.pk; rw [hwire.1]; exact ht.wired.1,
      by show (Beside.below _).1.1.barred = []; rw [hwire.2.2]; exact ht.wired.2⟩
    fit := fun h' => by
      show Fit (update w.disk h (update (w.disk h) (digOf e.committee) (some bytes)) h')
      by_cases e1 : h' = h
      · subst e1; rw [update_self]
        intro a' b' hb
        by_cases e2 : a' = digOf e.committee
        · subst e2; rw [update_self] at hb; obtain rfl := Option.some_inj.mp hb; exact hsf.fit
        · rw [update_of_ne e2] at hb; exact ht.fit h' a' b' hb
      · rw [update_of_ne e1]; exact ht.fit h'
    stored := StoredTied.store ht.stored rfl hsf.key (fun e' he' hh => hsf.fresh e' he' (hh.trans hsf.host)) hsf.honest
    started := fun h' q₁ h1 => ?_
    approvals := fun h' q₁ p₁ h1 h2 => ?_
    numbered := ?_
    hosted := ?_
    linksOnce := ?_
    grantBytes := fun g hg hn => (ht.grantBytes g (hd1 ▸ hg) hn).mono hh
    approvalBytes := ?_
    startsHeld := ?_
    takes := ?_
    honestParties := ?_
    readyOnce := fun h₁ p₁ h₂ p₂ b rd b' rd' hp₁ hp₂ hb hb' hc => by
      have hold : ∀ h₀ p₀, (t.st.put h p').procs h₀ = some p₀ → ∀ b rd, p₀.ready.lookup b = some rd →
          ∃ p₀', t.st.procs h₀ = some p₀' ∧ p₀'.ready.lookup b = some rd := by
        intro h₀ p₀ hp₀ b rd hb
        by_cases e : h₀ = h
        · subst e
          have : p₀ = p' := by simpa [Beside.st, St.put] using hp₀.symm
          subst this; exact ⟨p, hp, hrd b rd hb⟩
        · exact ⟨p₀, by simpa [Beside.st, St.put, update_of_ne e] using hp₀, hb⟩
      obtain ⟨q₁, e1, f1⟩ := hold h₁ p₁ hp₁ b rd hb
      obtain ⟨q₂, e2, f2⟩ := hold h₂ p₂ hp₂ b' rd' hb'
      exact ht.readyOnce h₁ q₁ h₂ q₂ b rd b' rd' e1 e2 f1 f2 hc
    readyPhases := fun h₁ p₁ b rd hp₁ hb l e' a pool hl he ha hk => by
      obtain ⟨p₀, hp₀, hb₀, en⟩ : ∃ p₀, t.st.procs h₁ = some p₀ ∧ p₀.ready.lookup b = some rd ∧ p₁.number = p₀.number := by
        by_cases e0 : h₁ = h
        · subst e0
          have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
          subst this; exact ⟨p, hp, hrd b rd hb, hnum⟩
        · exact ⟨p₁, by simpa [Beside.st, St.put, update_of_ne e0] using hp₁, hb, rfl⟩
      have hc : rd.c < (t.below.hedged hedge cnt).1.1.links.length := by
        show rd.c < t.wires.links.length
        rw [ht.wire.links]; exact (hlb h₁ p₀ hp₀).2 b rd hb₀
      obtain ⟨f1, -, f3⟩ := hF1.links rd.c _ (hothy h₁ p₀ hp₀ b rd hb₀) (List.getElem?_eq_getElem hc)
      obtain rfl := Option.some_inj.mp (hl.symm.trans f1)
      obtain ⟨⟨d0, g1, g2, a', rc, g3, g4, g5, z0, g6, g7⟩, g8⟩ := ht.readyPhases h₁ p₀ b rd hp₀ hb₀ _ e' a pool
        (List.getElem?_eq_getElem hc) he ((f3 e' he).symm.trans ha) hk
      have hlg : ({ w with
          proc := update w.proc h (some q')
          calls := update w.calls h (w.calls h + 1)
          disk := update w.disk h (update (w.disk h) (digOf e.committee) (some bytes))
          log := ⟨h, (w.started h).1, (w.started h).2, x, z, update (w.disk h) (digOf e.committee) (some bytes)⟩ :: w.log } :
          World (partyQ pq) X).ledger.runs = w.ledger.runs := by
        rw [ledger_cons w _ _ rfl]
        show (Ledger.step X w.ledger _).runs = _
        rw [hx _ _ rfl]; rfl
      have hne : ¬ (h₁ = h ∧ a' = digOf e.committee) := by
        rintro ⟨rfl, rfl⟩; obtain ⟨-, -, b', u3, -⟩ := g3; rw [hsf.lack] at u3; cases u3
      have g3' : World.HoldsShare k ({ w with
          proc := update w.proc h (some q')
          calls := update w.calls h (w.calls h + 1)
          disk := update w.disk h (update (w.disk h) (digOf e.committee) (some bytes))
          log := ⟨h, (w.started h).1, (w.started h).2, x, z, update (w.disk h) (digOf e.committee) (some bytes)⟩ :: w.log } :
          World (partyQ pq) X) h₁ a' rc := by
        obtain ⟨u1, u2, b', u3, u4⟩ := g3
        refine ⟨u1, u2, b', ?_, u4⟩
        show update w.disk h (update (w.disk h) (digOf e.committee) (some bytes)) h₁ a' = some b'
        by_cases c1 : h₁ = h
        · subst c1
          have c2 : a' ≠ digOf e.committee := fun h0 => hne ⟨rfl, h0⟩
          rw [update_self, update_of_ne c2]; exact u3
        · rw [update_of_ne c1]; exact u3
      have hex : (t.st.stored.findIdx? fun e => e.host = h₁ ∧ e.committee = List.ofFn a').isSome := by
        obtain ⟨-, -, b', u3, -⟩ := g3
        obtain ⟨e'', he'', u1, -, u3', -⟩ := (ht.disks h₁).toStored a' b' u3
        rw [List.findIdx?_isSome, List.any_eq_true]
        exact ⟨e'', he'', by simp [u1, u3']⟩
      have hne' : ¬ (e.host = h₁ ∧ e.committee = List.ofFn a') := by
        rintro ⟨c1, c2⟩
        apply hne
        refine ⟨c1.symm.trans hsf.host, ?_⟩
        exact List.ofFn_injective (c2.symm.trans (ofFn_fix 64 e.committee hsf.len).symm)
      have hpl := placeOf_cons_of (s := t.st) (e := e) hex hne'
      refine ⟨⟨d0, by rw [en]; exact hlg ▸ g1, g2, a', rc, g3', g4, g5, z0, ?_, g7⟩, g8⟩
      show (Beside.state _).stored[(({ t.st with stored := e :: t.st.stored } : St G).put h p').placeOf h₁ a']? = some z0
      have hpl' : (({ t.st with stored := e :: t.st.stored } : St G).put h p').placeOf h₁ a' = t.st.placeOf h₁ a' + 1 := hpl
      rw [hpl', hstate.1]; simpa using g6
    recPairs := fun y hy e' he' hs1 hs2 a b0 rc hd0 hh0 hsv i hi hne => by
      have hwr := hwrecs; simp only [Beside.wires, Beside.below] at hwr hy; rw [hwr] at hy
      have ed : List.ofFn (digOf e.committee) = e.committee := ofFn_fix 64 e.committee hsf.len
      have hd0' : update w.disk h (update (w.disk h) (digOf e.committee) (some bytes)) e'.host a = some b0 := hd0
      rcases List.mem_cons.1 hy with hy1 | hy0 <;> rcases List.mem_cons.1 he' with he1 | he0
      · rw [he1] at hd0' hh0 hsv
        have ha : a = digOf e.committee := List.ofFn_injective (hh0.trans ed.symm)
        rw [ha, hsf.host, update_self, update_self] at hd0'
        have hb : b0 = bytes := (Option.some_inj.mp hd0').symm
        rw [hb] at hsv
        have hrc : rc = r0 := savedIn_same hsv hsf.saved
        rw [hrc, hy1]
        rw [hy1] at hi hne
        obtain ⟨u1, u2⟩ := hsf.pairs i hi hne
        exact ⟨(rf_getD_prefix hF1.pairs u2 _).trans u1, lt_of_lt_of_le u2 hF1.pairs.length_le⟩
      · rw [hy1] at hs1; exact absurd (hs1.symm.trans hsf.wireRec.1) (hsf.partyFresh e' he0)
      · rw [he1] at hs1
        obtain ⟨e'', he'', u1, -⟩ := ht.wire.recsOf y hy0
        exact absurd (u1.symm.trans hs1) (hsf.partyFresh e'' he'')
      · have hd1 : w.disk e'.host a = some b0 := by
          by_cases c1 : e'.host = h
          · by_cases c2 : a = digOf e.committee
            · exfalso
              have : e'.committee = e.committee := by rw [← hh0, c2, ed]
              exact hsf.fresh e' he0 c1 this
            · rw [c1, update_self, update_of_ne c2] at hd0'; rw [c1]; exact hd0'
          · rw [update_of_ne c1] at hd0'; exact hd0'
        obtain ⟨u1, u2⟩ := ht.recPairs y hy0 e' he0 hs1 hs2 a b0 rc hd1 hh0 hsv i hi hne
        exact ⟨(rf_getD_prefix hF1.pairs u2 _).trans u1, lt_of_lt_of_le u2 hF1.pairs.length_le⟩
    recShare := fun y hy z0 hz0 hz1 hz2 e' he' hs1 hs2 a b0 rc hd0 hh0 hsv => by
      have hwr := hwrecs; simp only [Beside.wires, Beside.below] at hwr hy; rw [hwr] at hy
      have hzr := hstate.1; simp only [Beside.state, Beside.below] at hzr hz0; rw [hzr] at hz0
      have ed : List.ofFn (digOf e.committee) = e.committee := ofFn_fix 64 e.committee hsf.len
      have hd0' : update w.disk h (update (w.disk h) (digOf e.committee) (some bytes)) e'.host a = some b0 := hd0
      obtain ⟨a1, a2, a3, a4, -⟩ := hsf.wireRec
      obtain ⟨c1, c2, c3⟩ := hsf.coreRec
      rcases List.mem_cons.1 hy with hy1 | hy0
      · rcases List.mem_cons.1 hz0 with hz01 | hz00
        · rcases List.mem_cons.1 he' with he1 | he0
          · rw [he1] at hd0' hh0 hsv
            have ha : a = digOf e.committee := List.ofFn_injective (hh0.trans ed.symm)
            rw [ha, hsf.host, update_self, update_self] at hd0'
            have hb : b0 = bytes := (Option.some_inj.mp hd0').symm
            rw [hb] at hsv
            have hrc : rc = r0 := savedIn_same hsv hsf.saved
            rw [hrc, hz01]; exact c3
          · rw [hy1] at hs1; exact absurd (hs1.symm.trans a1) (hsf.partyFresh e' he0)
        · exfalso
          rw [hy1] at hz1 hz2
          exact hsf.coreFresh z0 hz00 (hz1.trans c1.symm) (hz2.trans c2.symm)
      · rcases List.mem_cons.1 hz0 with hz01 | hz00
        · exfalso
          rw [hz01] at hz1 hz2
          obtain ⟨z1, hz1', u1, u2⟩ := ht.below.recs y hy0
          exact hsf.coreFresh z1 hz1' (u1.trans hz1.symm) (u2.trans hz2.symm)
        · rcases List.mem_cons.1 he' with he1 | he0
          · rw [he1] at hs1
            obtain ⟨e'', he'', u1, -⟩ := ht.wire.recsOf y hy0
            exact absurd (u1.symm.trans hs1) (hsf.partyFresh e'' he'')
          · have hd1 : w.disk e'.host a = some b0 := by
              by_cases cc1 : e'.host = h
              · by_cases cc2 : a = digOf e.committee
                · exfalso
                  have : e'.committee = e.committee := by rw [← hh0, cc2, ed]
                  exact hsf.fresh e' he0 cc1 this
                · rw [cc1, update_self, update_of_ne cc2] at hd0'; rw [cc1]; exact hd0'
              · rw [update_of_ne cc1] at hd0'; exact hd0'
            exact ht.recShare y hy0 z0 hz00 hz1 hz2 e' he0 hs1 hs2 a b0 rc hd1 hh0 hsv
    keysSeen := fun e' he' => by
      rcases List.mem_cons.1 he' with rfl | he''
      · exact hsf.keySeen
      · exact hh _ (ht.keysSeen e' he'')
    joinSeen := fun h' q₁ hq₁ a e he => by
      by_cases e0 : h' = h
      · subst e0; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        rw [hab] at he
        obtain ⟨rho, T, e1, e2⟩ := ht.joinSeen h' q hq a e he
        exact ⟨rho, T, e1, hh _ e2⟩
      · simp only [update_of_ne e0] at hq₁
        obtain ⟨rho, T, e1, e2⟩ := ht.joinSeen h' q₁ hq₁ a e he
        exact ⟨rho, T, e1, hh _ e2⟩
    bounded := fun h' q₁ hq₁ => by
      by_cases e : h' = h
      · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁; exact hbd
      · simp only [update_of_ne e] at hq₁; exact ht.bounded h' q₁ hq₁
    wroteFresh := fun h' q₁ a P y hq₁ hw hP => by
      have hlg : ({ w with
          proc := update w.proc h (some q')
          calls := update w.calls h (w.calls h + 1)
          disk := update w.disk h (update (w.disk h) (digOf e.committee) (some bytes))
          log := ⟨h, (w.started h).1, (w.started h).2, x, z, update (w.disk h) (digOf e.committee) (some bytes)⟩ :: w.log } :
          World (partyQ pq) X).ledger =
          w.ledger.files ⟨h, (w.started h).1, (w.started h).2, x, z, update (w.disk h) (digOf e.committee) (some bytes)⟩ := by
        rw [ledger_cons w _ _ rfl]
        exact hx _ _ rfl
      have hw1 := hw
      rw [hlg] at hw1
      obtain ⟨cm, pr', n', hxe⟩ := hstep
      simp only [Ledger.files, hxe] at hw1
      by_cases e1 : h' = h
      · subst e1
        simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
        rw [update_self, ht.ledger.disks] at hw1
        by_cases e2 : a = digOf e.committee
        · subst e2
          simp [hsf.lack] at hw1
          obtain ⟨-, rfl⟩ := hw1
          exact hy0
        · have hw2 := hw1
          simp only [update_of_ne e2] at hw2
          split_ifs at hw2 with hc
          · exfalso
            obtain ⟨hc1, hc2⟩ := hc
            simp only [Option.isNone_iff_eq_none] at hc1
            rw [hc1] at hc2; exact absurd hc2 (by simp)
          · rw [hstarted]; exact ht.wroteFresh h' q a P y hq hw2 hP
      · simp only [update_of_ne e1] at hq₁ hw1
        exact ht.wroteFresh h' q₁ a P y hq₁ hw1 hP
    homes := fun h' p₁ hp₁ e1 he1 hk1 => by
      by_cases e : h' = h
      · subst e
        have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
        subst this
        rcases hruns e1 he1 with u | ⟨-, -, -, u, -⟩
        · exact ht.homes h' p hp e1 u hk1
        · exact u hk1
      · exact ht.homes h' p₁ (by simpa [Beside.st, St.put, update_of_ne e] using hp₁) e1 he1 hk1 }
  · by_cases e : h' = h
    · subst e
      refine ⟨by simp [Beside.st, St.put], fun q₁ p₁ h1 h2 => ?_⟩
      simp only [update_self] at h1
      simp only [Beside.st, St.put, update_self] at h2
      obtain rfl := Option.some_inj.mp h1
      obtain rfl := Option.some_inj.mp h2
      refine ⟨hpt, ?_, hkg.1, hkg.2, by show _ = update w.disk h' _ h'; rw [update_self]; exact hf⟩
      simp only [update_self]; rw [hc0, hcalls]
    · refine ⟨?_, fun q₁ p₁ h1 h2 => ?_⟩
      · simp only [update_of_ne e, Beside.st, St.put]; exact (ht.procs h').1
      · simp only [update_of_ne e] at h1
        have h2' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.put, update_of_ne e] using h2
        obtain ⟨a, b, c, dd, ff⟩ := (ht.procs h').2 q₁ p₁ h1 h2'
        refine ⟨?_, by simp only [update_of_ne e]; exact b, by omega, by omega,
          by show _ = update w.disk h _ h'; rw [update_of_ne e]; exact ff⟩
        have a1 := procTied_held a hd1 (fun e1 he1 hw1 => by
          obtain ⟨τ, hτ, hT⟩ := a.traced e1 he1 hw1
          refine ⟨τ, ?_, hT⟩
          rw [hother e1.2.c (fun h0 => hothr h' p₁ e h2' e1 he1 (by rw [h0]))]; exact hτ)
        exact procTied_stored_other (procTied_congr (s' := t.st.put h p') (rfs_procTied_framed hF1 hN0 hsh
          (procTied_hedged a1 hedge cnt) (hothr h' p₁ e h2') (hlt h' p₁ h2')) ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩ rfl
          (by rw [hsf.host]; exact Ne.symm e)
  · by_cases e : h' = h
    · subst e; simp only [update_self] at h1
      have h2' : p₁ = p' := by simpa [Beside.st, St.put] using h2.symm
      obtain rfl := Option.some_inj.mp h1; subst h2'; exact hready
    · simp only [update_of_ne e] at h1
      have h2' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.put, update_of_ne e] using h2
      exact readyTied_moved hF1 hN0 (hothy h' p₁ h2') (readyTied_hedged (readyTied_traces_at (ht.ready h' q₁ p₁ h1 h2')
        (fun b rd hrd => hother rd.c (fun h0 => hothy h' p₁ h2' b rd hrd (by rw [h0])))) hedge cnt)
  · refine ⟨fun e he => ?_, fun h' hh' => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ht.numbered.2 h (by rw [hq]; exact Option.some_ne_none _)
      · exact ht.numbered.1 e he
    · by_cases e : h' = h
      · subst e; exact ht.numbered.2 h' (by rw [hq]; exact Option.some_ne_none _)
      · exact ht.numbered.2 h' (by simpa [update_of_ne e] using hh')
  · intro h' p₁ hp₁
    by_cases e : h' = h
    · subst e
      have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
      subst this
      refine ⟨fun e1 he1 => ?_, fun b rd hb => (ht.hosted h' p hp).2 b rd (hrd b rd hb)⟩
      rcases hruns e1 he1 with u | ⟨-, u, -, -, -⟩
      · exact (ht.hosted h' p hp).1 e1 u
      · exact u
    · exact ht.hosted h' p₁ (by simpa [Beside.st, St.put, update_of_ne e] using hp₁)
  · intro h₁ p₁ hp₁
    by_cases e : h₁ = h
    · subst e
      have : p₁ = p' := by simpa [Beside.st, St.put] using hp₁.symm
      subst this
      refine ⟨fun e1 he1 => ?_, fun b rd hb => (ht.honestParties h₁ p hp).2 b rd (hrd b rd hb)⟩
      rcases hruns e1 he1 with u | ⟨-, -, u, -, -⟩
      · exact (ht.honestParties h₁ p hp).1 e1 u
      · exact u
    · exact ht.honestParties h₁ p₁ (by simpa [Beside.st, St.put, update_of_ne e] using hp₁)
  · intro e he d hc
    rcases List.mem_cons.1 he with rfl | he
    · exact absurd hc (hxs d).1
    · exact ht.startsHeld e he d hc
  · intro h' q₁ hq₁
    by_cases e : h' = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁; exact htk
    · simp only [update_of_ne e] at hq₁; exact ht.takes h' q₁ hq₁
  · intro h' q₁ hq₁
    by_cases e : h' = h
    · subst e; simp only [update_self] at hq₁; obtain rfl := Option.some_inj.mp hq₁
      rw [hab]; exact (ht.approvalBytes h' q hq).mono hh
    · simp only [update_of_ne e] at hq₁; exact (ht.approvalBytes h' q₁ hq₁).mono hh
  · by_cases e : h' = h
    · subst e; simp only [update_self] at h1; obtain rfl := Option.some_inj.mp h1
      show (w.started h').2 = q'.party.committee; rw [hro]; exact ht.started h' q hq
    · simp only [update_of_ne e] at h1; exact ht.started h' q₁ h1
  · by_cases e : h' = h
    · subst e
      simp only [update_self] at h1
      have h2' : p₁ = p' := by simpa [Beside.st, St.put] using h2.symm
      obtain rfl := Option.some_inj.mp h1; subst h2'; exact happ
    · simp only [update_of_ne e] at h1
      have h2' : t.st.procs h' = some p₁ := by simpa [Beside.st, St.put, update_of_ne e] using h2
      exact (ht.approvals h' q₁ p₁ h1 h2').mono hh hd.2.2.2.1
  · have hpp : ∀ h₁ p₁, (t.st.put h p').procs h₁ = some p₁ →
        (h₁ = h ∧ p₁ = p') ∨ (h₁ ≠ h ∧ t.st.procs h₁ = some p₁) := by
      intro h₁ p₁ hp₁
      by_cases e : h₁ = h
      · subst e; left; exact ⟨rfl, by simpa [St.put] using hp₁.symm⟩
      · right; exact ⟨e, by simpa [St.put, update_of_ne e] using hp₁⟩
    have hlt0 : lc < t.st.links := hlc0 ▸ (hlb h p hp).1 e0 he0
    refine ⟨fun h₁ p₁ hp₁ => ?_, fun h₁ p₁ h₂ p₂ hp₁ hp₂ e he e' he' hc => ?_, fun h₁ p₁ h₂ p₂ hp₁ hp₂ e he b rd hrd => ?_⟩
    · rcases hpp h₁ p₁ hp₁ with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · refine ⟨fun e he => ?_, fun b rd hb => (hlb h₁ p hp).2 b rd (hrd b rd hb)⟩
        rcases hruns e he with u | ⟨u, -, -, -, -⟩
        · exact (hlb h₁ p hp).1 e u
        · rw [u]; exact hlt0
      · exact hlb h₁ p₁ h0
    · rcases hpp h₁ p₁ hp₁ with ⟨e1, e2⟩ | ⟨n1, h01⟩ <;> rcases hpp h₂ p₂ hp₂ with ⟨e3, e4⟩ | ⟨n2, h02⟩
      · subst e2; subst e4
        refine ⟨e1.trans e3.symm, ?_⟩
        rcases hruns e he with u | ⟨u1, -, -, -, u2⟩
        · rcases hruns e' he' with v | ⟨v1, -, -, -, v2⟩
          · exact (hl1 h p h p hp hp e u e' v hc).2
          · exact v2 e he (hc.trans v1)
        · exact (u2 e' he' (hc.symm.trans u1)).symm
      · subst e2
        rcases hruns e he with u | ⟨u1, -, -, -, -⟩
        · have := hl1 h p h₂ p₂ hp h02 e u e' he' hc
          exact ⟨e1.trans this.1, this.2⟩
        · exact absurd (show some lc = some e'.2.c by rw [← hc, u1]) (hothr h₂ p₂ n2 h02 e' he')
      · subst e4
        rcases hruns e' he' with v | ⟨v1, -, -, -, -⟩
        · have := hl1 h₁ p₁ h p h01 hp e he e' v hc
          exact ⟨this.1.trans e3.symm, this.2⟩
        · exact absurd (show some lc = some e.2.c by rw [hc, v1]) (hothr h₁ p₁ n1 h01 e he)
      · exact hl1 h₁ p₁ h₂ p₂ h01 h02 e he e' he' hc
    · have hy : ∀ h₀ p₀, (t.st.put h p').procs h₀ = some p₀ → ∀ b rd, p₀.ready.lookup b = some rd →
          ∃ p₀', t.st.procs h₀ = some p₀' ∧ p₀'.ready.lookup b = some rd := by
        intro h₀ p₀ hp₀ b rd hb
        rcases hpp h₀ p₀ hp₀ with ⟨e1, e2⟩ | ⟨-, h0⟩
        · subst e2; subst e1; exact ⟨p, hp, hrd b rd hb⟩
        · exact ⟨p₀, h0, hb⟩
      obtain ⟨p₂', h02, hb2⟩ := hy h₂ p₂ hp₂ b rd hrd
      rcases hpp h₁ p₁ hp₁ with ⟨e1, e2⟩ | ⟨-, h01⟩
      · subst e2
        rcases hruns e he with u | ⟨u1, -, -, -, -⟩
        · exact hl2 h p h₂ p₂' hp h02 e u b rd hb2
        · rw [u1]; exact fun h0 => hothy h₂ p₂' h02 b rd hb2 (by rw [h0])
      · exact hl2 h₁ p₁ h₂ p₂' h01 h02 e he b rd hb2

end Refine.MoulinMajorityFull
