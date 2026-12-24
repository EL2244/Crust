import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineLedger
import Refine.MoulinMajorityFull.Proof.JoinOnlineState
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {X : Tables}

theorem ledgerTied_onlineStarted {k : Kit G} {P : Program G} {s s' : St G} {d : Hosts G} {st st' : State G} {w : World P X}
    (hL : LedgerTied k X s d st w) (w' : World P X) (e : Logged G) (hlog : w'.log = e :: w.log) (hro : w'.committees = w.committees)
    (hdisk : w'.disk = w.disk) (hstd : w'.started = w.started) (hproc : ∀ h, w'.proc h ≠ none → w.proc h ≠ none)
    (b : Handle) (o : Bytes) (he : e.call = .openSigning b o) (hed : e.disk = w.disk e.host)
    (hs : s'.stored = s.stored) (hsr : s'.committees = s.committees)
    (hsp : ∀ h p, s'.procs h = some p → ∃ p0, s.procs h = some p0 ∧ (∀ x ∈ p.approved, x ∈ p0.approved) ∧
      (∀ b rd, p.ready.lookup b = some rd → p0.ready.lookup b = some rd) ∧ p.number = p0.number)
    (hrecs : st'.stored = st.stored) (hruns : ∀ x ∈ st.runs, ∃ x' ∈ st'.runs, x'.transcript = x.transcript)
    (j : Party G) (m : Bytes) (τ : Trace G)
    (hopen : ∃ y ∈ w.committees, y.1 = G.committee j ∧ (k.host j, hashOf X y.2, m) ∈ (Ledger.step X w.ledger e).opened)
    (hwv : ∀ y ∈ st'.sessions, y ∈ st.sessions ∨ ∃ x ∈ (Ledger.step X w.ledger e).sessions, ∃ dd, (x.1, x.2.1, x.2.2.1, dd) ∈ w.ledger.runs ∧
      x.2.2.2 = y.2.2.1 ∧ (∀ j, w.SignsIn dd j ↔ j ∈ y.2.1.task.parties) ∧ ∃ a' rec, w.HoldsShare k x.1 a' rec ∧
        (∃ q ∈ decodeParts dd, List.ofFn a' = q.getD 3 [] ∧ rec.called = q.getD 5 []) ∧
        ∃ z : Party G × KeyInfo × Vals, st.stored[s.placeOf x.1 a']? = some z ∧ z.2.1.keyNo = y.1) :
    LedgerTied k X s' { d with opened := (j, m) :: d.opened, traces := d.traces ++ [τ] } st' w' := by
  have hlc : w'.ledger = Ledger.step X w.ledger e := ledger_cons w w' e hlog
  have hdk : w.ledger.disks e.host = e.disk := by rw [hL.disks, hed]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := ledger_online (X := X) w.ledger e b o he hdk
  have hw9 : ∀ x ∈ w.ledger.sessions, x ∈ w'.ledger.sessions := by
    intro x hx; rw [hlc]; rcases s9 with s9 | ⟨-, -, -, s9⟩ <;> rw [s9]
    · exact hx
    · exact List.mem_cons_of_mem _ hx
  have hrecs' : ∀ h a r, w'.HoldsShare k h a r ↔ w.HoldsShare k h a r := by intro h a r; simp only [World.HoldsShare, hdisk]
  have hseats : ∀ dd j, w'.SignsIn dd j ↔ w.SignsIn dd j := by intro dd j; simp only [World.SignsIn, hro]
  have hplace : ∀ h a, s'.placeOf h a = s.placeOf h a := by intro h a; simp only [St.placeOf, hs]
  have hap := aprr_of hL hsp (by rw [hlc, s7]) (by rw [hlc, s3]) hstd (by intro x hx; rw [hsr]; exact hx)
  refine {
    opened := fun j' m' hm => ?_
    spent := fun j' gr hg => by rw [hlc, s1]; exact hL.spent j' gr hg
    vouched := fun j' rep hv => by rw [hlc, s2]; exact hL.vouched j' rep hv
    recs := ⟨by rw [hs, hrecs]; exact hL.recs.1, fun i e' he' => by rw [hrecs]; exact hL.recs.2 i e' (hs ▸ he')⟩
    shares := fun h a r hw => ?_
    phases := fun y hy => ?_
    committeesOnce := by rw [hro]; exact hL.committeesOnce
    filed := fun h a b' e' => ?_
    made := fun h a r hw ho x hx hxr => ?_
    reshared := fun h a r p y dd hw ho hwr hrn => ?_
    keyGrants := hL.keyGrants
    dutyRec := fun j' rep hj => ?_
    storedRep := fun e' he' => hL.storedRep e' (hs ▸ he')
    diskNames := hL.diskNames
    oneReport := fun h a r h' a' r' hw hw' => hL.oneReport h a r h' a' r' ((hrecs' _ _ _).1 hw) ((hrecs' _ _ _).1 hw')
    approved := hap.1
    readyRuns := hap.2
    disks := by rw [hlc, s5, hL.disks, hdisk]
    grants := grants_congr hL (hlc ▸ s6) rfl hstd hproc }
  · rcases List.mem_cons.1 hm with e1 | e1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      obtain ⟨y, hy, e2, e3⟩ := hopen
      exact ⟨y, hro ▸ hy, e2, hlc ▸ e3⟩
    · obtain ⟨y, hy, e2, e3⟩ := hL.opened j' m' e1
      exact ⟨y, hro ▸ hy, e2, by rw [hlc]; exact s8 _ e3⟩
  · obtain ⟨y, e1, e2⟩ := hL.shares h a r ((hrecs' h a r).1 hw)
    exact ⟨y, by rw [hplace, hrecs]; exact e1, e2⟩
  · rcases hwv y hy with hy' | ⟨x, hx, dd, hdd, e1, e2, a', rec', hrec, e3, z, e4, e5⟩
    · obtain ⟨x, hx, dd, hdd, e1, e2, a', rec', hrec, e3, z, e4, e5⟩ := hL.phases y hy'
      exact ⟨x, hw9 x hx, dd, by rw [hlc, s3]; exact hdd, e1, fun j => (hseats dd j).trans (e2 j), a', rec', (hrecs' _ _ _).2 hrec, e3, z,
        by rw [hplace, hrecs]; exact e4, e5⟩
    · exact ⟨x, hlc ▸ hx, dd, by rw [hlc, s3]; exact hdd, e1, fun j => (hseats dd j).trans (e2 j), a', rec', (hrecs' _ _ _).2 hrec, e3, z,
        by rw [hplace, hrecs]; exact e4, e5⟩
  · rw [hdisk] at e'; rw [hlc, s4]; exact hL.filed h a b' e'
  · obtain ⟨e1, he1, he2⟩ := hL.made h a r ((hrecs' h a r).1 hw) ho x (hro ▸ hx) hxr
    obtain ⟨e2, he3, he4⟩ := hruns e1 he1
    exact ⟨e2, he3, by rw [he4]; exact he2⟩
  · obtain ⟨e1, he1, S, key, ρ, e2, e3, e4, e5, ⟨x, hx, e6, e7⟩, ⟨x', hx', e8, e9⟩⟩ :=
      hL.reshared h a r p y dd ((hrecs' h a r).1 hw) ho (by rw [hlc, s4] at hwr; exact hwr) (by rw [hlc, s3] at hrn; exact hrn)
    obtain ⟨e1', he1', he2'⟩ := hruns e1 he1
    exact ⟨e1', he1', S, key, ρ, by rw [he2']; exact e2, fun j => (e3 j).trans (hseats dd j).symm, e4, e5, ⟨x, hro ▸ hx, e6, e7⟩,
      ⟨x', hro ▸ hx', e8, e9⟩⟩
  · obtain ⟨a, r, hw, e1⟩ := hL.dutyRec j' rep hj; exact ⟨a, r, (hrecs' _ _ _).2 hw, e1⟩

theorem onlineSettled_keeps (st : State G) (e : ℕ) (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes)
    (Kw : (Ask.spend pool.key pool.A msg).Ans → Broadcast G → (Party G → Vals) → PostCommit G Bool) (ha : st.runs[e]? = some a) :
    (onlineSettled X st e a pool ts msg Kw).stored = st.stored ∧ (onlineSettled X st e a pool ts msg Kw).reports = st.reports ∧
      (∀ x ∈ st.runs, ∃ x' ∈ (onlineSettled X st e a pool ts msg Kw).runs, x'.transcript = x.transcript) ∧
      (onlineSettled X st e a pool ts msg Kw).sessions =
        (pool.key.keyNo, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, msg,
          Tables.ev X.ora (digest MoulinMajority.hash (pool.key.pk pool.A) msg)) :: st.sessions := by
  refine ⟨rfl, rfl, fun x hx => ?_, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have he : e < st.runs.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at ha; cases ha
  by_cases hie : i = e
  · subst hie
    have hai : st.runs[i] = a := by rw [List.getElem?_eq_getElem hi] at ha; exact Option.some_inj.mp ha
    refine ⟨{ a with result := some (some { pool with image := fun x => if x ∈ ts then none else pool.image x }) }, ?_, by rw [hai]⟩
    apply List.mem_of_getElem? (i := i)
    simp only [onlineSettled, onlineState]
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_set_self (by omega)]
  · refine ⟨st.runs[i], ?_, rfl⟩
    apply List.mem_of_getElem? (i := i)
    simp only [onlineSettled, onlineState]
    rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (Ne.symm hie),
      List.getElem?_eq_getElem hi]

theorem ledger_online_phases (L : Ledger G) (e : Logged G) (b : Handle) (o : Bytes) (he : e.call = .openSigning b o)
    (hd : L.disks e.host = e.disk) (d0 : Bytes) (hrun : (e.host, e.proc, b, d0) ∈ L.runs)
    (huniq : ∀ d', (e.host, e.proc, b, d') ∈ L.runs → d' = d0) (hsh : ∃ r x, e.shown = .started (some r) x) :
    (e.host, e.proc, b, openingOf o) ∈ (Ledger.step X L e).sessions := by
  obtain ⟨r, x, hs⟩ := hsh
  simp only [Ledger.step, he, files_keep L e hd]
  cases hf : L.runs.find? (fun x => x.1 = e.host ∧ x.2.1 = e.proc ∧ x.2.2.1 = b) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf _ hrun
    simp at this
  | some y =>
    have hy := List.find?_some hf
    simp only [decide_eq_true_eq] at hy
    obtain ⟨y1, y2, y3, y4⟩ := y
    obtain ⟨rfl, rfl, rfl⟩ := hy
    dsimp only
    rw [hs]
    split_ifs <;> simp

theorem online_opening_noted {k : Kit G} {P : Program G} {s : St G} {d : Hosts G} {st : State G} {w : World P X}
    {hist : List Point} (hL : LedgerTied k X s d st w) (hRo : CommitteesTied X hist w.committees s d) (e : Logged G) (h : Party G)
    (p : Proc G) (hp : s.procs h = some p) (b : Handle) (o : Bytes) (he : e.call = .openSigning b o) (hh : e.host = h)
    (hpr : e.proc = (w.started h).1) (hed : e.disk = w.disk h) (hb : b.1 = p.number) (rd : ReadyOf G) (hl : p.ready.lookup b.2 = some rd)
    (m : Bytes) (hm : openingOf o = m) (hap : (rd.named, m) ∈ p.approved) (j : Party G) (hj : j = rd.party) (hjh : k.host j = h) :
    ∃ y ∈ w.committees, y.1 = G.committee j ∧ (k.host j, hashOf X y.2, m) ∈ (Ledger.step X w.ledger e).opened := by
  obtain ⟨d0, hr0, hq0, hu0, hn5, x, hx, hx1, hx3⟩ := hL.readyRuns h p hp b.2 rd hl
  have hb' : b = (p.number, b.2) := Prod.ext hb rfl
  subst hh
  refine ⟨(x.1, x.2.1), by rw [← hRo.world]; exact List.mem_map.2 ⟨x, hx, rfl⟩, by rw [hj]; exact hx1, ?_⟩
  have hop := ledger_online_opened (X := X) w.ledger e b o he (by rw [hL.disks, hed]) d0 (by rw [hpr, hb']; exact hr0)
    (fun d' hd' => hu0 d' (by rw [hpr, hb'] at hd'; exact hd')) rd.parts hq0
    (by rw [hpr, hm, ← hn5]; exact hL.approved e.host p hp rd.named m hap)
  rw [hm] at hop
  rw [hjh, ← hRo.hashes x hx, hx3]
  exact hop

theorem online_new_noted {k : Kit G} {P : Program G} {s : St G} {d : Hosts G} {st : State G} {w : World P X}
    (hL : LedgerTied k X s d st w) (e : Logged G) (h : Party G) (p : Proc G) (hp : s.procs h = some p) (b : Handle) (o : Bytes)
    (he : e.call = .openSigning b o) (hh : e.host = h) (hpr : e.proc = (w.started h).1) (hed : e.disk = w.disk h) (hb : b.1 = p.number)
    (hsh : ∃ r x, e.shown = .started (some r) x) (rd : ReadyOf G) (hl : p.ready.lookup b.2 = some rd) (m : Bytes)
    (hm : openingOf o = m) (y : ℕ × Transcript G × Bytes × Bytes) (hy3 : y.2.2.1 = m)
    (hrw : ∃ d0, (h, (w.started h).1, (p.number, b.2), d0) ∈ w.ledger.runs ∧ (∀ j, w.SignsIn d0 j ↔ j ∈ y.2.1.task.parties) ∧
      ∃ a' rec, w.HoldsShare k h a' rec ∧ List.ofFn a' = rd.parts.getD 3 [] ∧ rec.called = rd.parts.getD 5 [] ∧
        ∃ z : Party G × KeyInfo × Vals, st.stored[s.placeOf h a']? = some z ∧ z.2.1.keyNo = y.1) :
    ∃ x ∈ (Ledger.step X w.ledger e).sessions, ∃ dd, (x.1, x.2.1, x.2.2.1, dd) ∈ w.ledger.runs ∧ x.2.2.2 = y.2.2.1 ∧
      (∀ j, w.SignsIn dd j ↔ j ∈ y.2.1.task.parties) ∧ ∃ a' rec, w.HoldsShare k x.1 a' rec ∧
        (∃ q ∈ decodeParts dd, List.ofFn a' = q.getD 3 [] ∧ rec.called = q.getD 5 []) ∧
        ∃ z : Party G × KeyInfo × Vals, st.stored[s.placeOf x.1 a']? = some z ∧ z.2.1.keyNo = y.1 := by
  obtain ⟨d1, hr1, hq1, hu1, -, -⟩ := hL.readyRuns h p hp b.2 rd hl
  obtain ⟨d0, hr0, hseats, a', rec, hrec, ha3, ha5, z, hz1, hz2⟩ := hrw
  have e01 : d0 = d1 := hu1 d0 hr0
  subst e01
  have hb' : b = (p.number, b.2) := Prod.ext hb rfl
  subst hh
  have hw := ledger_online_phases (X := X) w.ledger e b o he (by rw [hL.disks, hed]) d0 (by rw [hpr, hb']; exact hr0)
    (fun d' hd' => hu1 d' (by rw [hpr, hb'] at hd'; exact hd')) hsh
  refine ⟨(e.host, e.proc, b, openingOf o), hw, d0, by rw [hpr, hb']; exact hr0, by rw [hm, hy3], hseats, a', rec, hrec,
    ⟨rd.parts, hq1, ha3, ha5⟩, z, hz1, hz2⟩
end Refine.MoulinMajorityFull
