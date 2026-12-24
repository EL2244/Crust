import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordR1Ledger
import Refine.MoulinMajorityFull.Proof.ClaimSideStep
import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreFedOnline
import Refine.MoulinMajorityFull.Proof.ClaimUnsignedMono
import Refine.MoulinMajorityFull.Proof.ClaimUnsignedSign
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W)

theorem committees_inj {X : Tables} {hist : List Point} {w : World (partyQ (G := G) pq) X} {s : St G} {d : Hosts G}
    (hR : CommitteesTied X hist w.committees s d) : ∀ x ∈ w.committees, ∀ x' ∈ w.committees, hashOf X x.2 = hashOf X x'.2 → x = x' := by
  intro x hx x' hx' e
  rw [← hR.world] at hx hx'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hx'
  rw [hR.inj y hy y' hy' (by rw [hR.hashes y hy, hR.hashes y' hy']; exact e)]

theorem rec_held {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {a : Dig} {r : Saved} (hr : w.HoldsShare k h a r) :
    ∃ x ∈ w.committees, hashOf X x.2 = List.ofFn a := by
  obtain ⟨b, hb, -⟩ := hr.2.2
  obtain ⟨e, he, ea⟩ := held_of_disk ht.ledger ht.committees (ht.disks h) hb
  rw [← ht.committees.world]
  exact ⟨(e.1, e.2.1), List.mem_map.2 ⟨e, he, rfl⟩, (ht.committees.hashes e he).symm.trans ea⟩

theorem tagged_keep {X : Tables} {n n' : ℕ} {hist hist' : List Point} {w w' : World (partyQ (G := G) pq) X}
    {t t' : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) (ht' : Tied k N fin out last X pq n' hist' w' t')
    (hgr : Grows' w w') (hrecs : ∀ z ∈ t.state.stored, z ∈ t'.state.stored) {τ : Tag G} {m : Bytes}
    (h : ∃ x ∈ w.ledger.sessions, x.1 = k.host τ.1 ∧ x.2.2.2 = m ∧
      ∃ dd, (x.1, x.2.1, x.2.2.1, dd) ∈ w.ledger.runs ∧ (∀ i, w.SignsIn dd i ↔ i ∈ τ.2.1.task.parties) ∧
        ∃ a' rec, w.HoldsShare k x.1 a' rec ∧ (∃ q ∈ decodeParts dd, List.ofFn a' = q.getD 3 [] ∧ rec.called = q.getD 5 []) ∧
          ∀ S key K, τ.2.1.task = .batch S key K → ∃ z ∈ t.state.stored, z.2.1.rho = rec.rho ∧ z.2.1.t = rec.t ∧ z.2.1.keyNo = key.keyNo) :
    ∃ x ∈ w'.ledger.sessions, x.1 = k.host τ.1 ∧ x.2.2.2 = m ∧
      ∃ dd, (x.1, x.2.1, x.2.2.1, dd) ∈ w'.ledger.runs ∧ (∀ i, w'.SignsIn dd i ↔ i ∈ τ.2.1.task.parties) ∧
        ∃ a' rec, w'.HoldsShare k x.1 a' rec ∧ (∃ q ∈ decodeParts dd, List.ofFn a' = q.getD 3 [] ∧ rec.called = q.getD 5 []) ∧
          ∀ S key K, τ.2.1.task = .batch S key K → ∃ z ∈ t'.state.stored, z.2.1.rho = rec.rho ∧ z.2.1.t = rec.t ∧ z.2.1.keyNo = key.keyNo := by
  obtain ⟨x, hx, e1, e2, dd, hdd, hseats, a', rec, hrec, ⟨q, hq, e3, e5⟩, hz⟩ := h
  obtain ⟨hruns, hwaves⟩ := hgr.ledger
  obtain ⟨y, hy, ey⟩ := rec_held k N fin out last pq ht hrec
  refine ⟨x, hwaves x hx, e1, e2, dd, hruns _ hdd, fun i => ?_, a', rec, hgr.keyShare k hrec, ⟨q, hq, e3, e5⟩,
    fun S key K e => let ⟨z, hz1, hz2⟩ := hz S key K e; ⟨z, hrecs z hz1, hz2⟩⟩
  refine (partiesOf_grows hgr.committees (committees_inj pq ht'.committees) dd (fun q' hq' => ?_) i).trans (hseats i)
  obtain rfl : q' = q := Option.some.inj ((Option.mem_def.1 hq').symm.trans (Option.mem_def.1 hq))
  exact ⟨y, hy, ey.trans e3⟩

theorem ledger_online_phases' {X : Tables} (L : Ledger G) (e : Logged G) (b : Handle) (o : Bytes) (he : e.call = .openSigning b o)
    (d0 : Bytes) (hrun : (e.host, e.proc, b, d0) ∈ L.runs)
    (huniq : ∀ d', (e.host, e.proc, b, d') ∈ L.runs → d' = d0) (hsh : ∃ r x, e.shown = .started (some r) x) :
    (e.host, e.proc, b, openingOf o) ∈ (Ledger.step X L e).sessions := by
  obtain ⟨r, x, hs⟩ := hsh
  have hf : (L.files e).runs = L.runs := rfl
  simp only [Ledger.step, he]
  cases hfd : (L.files e).runs.find? (fun x => x.1 = e.host ∧ x.2.1 = e.proc ∧ x.2.2.1 = b) with
  | none =>
    exfalso
    rw [hf] at hfd
    have := List.find?_eq_none.1 hfd _ hrun
    simp at this
  | some y =>
    have hy := List.find?_some hfd
    simp only [decide_eq_true_eq] at hy
    obtain ⟨y1, y2, y3, y4⟩ := y
    obtain ⟨rfl, rfl, rfl⟩ := hy
    dsimp only
    rw [hs]
    split_ifs <;> simp

theorem tagged_online {o} {X : Tables} {n n' : ℕ} {hist hist' : List Point} {w w' : World (partyQ (G := G) pq) X}
    {t t' : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t)
    (ht' : Tied k N fin out last X pq n' hist' w' t') (hgr : Grows' w w')
    {h : Party G} {p : Proc G} {b2 : ℕ} {rd : ReadyOf G} (hp : t.st.procs h = some p) (hl : p.ready.lookup b2 = some rd)
    {l : Link G} {e : ℕ} {a : OnlineRun G} {pool : ReadyBatch} (hlk : t.below.1.1.links[rd.c]? = some l) (hat : l.runBelow = .inr e)
    (ha : t.below.1.2.2.2.runs[e]? = some a) (hk : a.result = some (some pool))
    (en : Logged G) (hlog : w'.log = en :: w.log) (he : en.call = .openSigning (p.number, b2) o) (hh : en.host = h)
    (hpr : en.proc = (w.started h).1) (hsh : ∃ r x, en.shown = .started (some r) x) :
    ∃ x ∈ w'.ledger.sessions, x.1 = h ∧ x.2.2.2 = openingOf o ∧
      ∃ dd, (x.1, x.2.1, x.2.2.1, dd) ∈ w'.ledger.runs ∧ (∀ i, w'.SignsIn dd i ↔ i ∈ a.transcript.task.parties) ∧
        ∃ a' rec, w'.HoldsShare k x.1 a' rec ∧ (∃ q ∈ decodeParts dd, List.ofFn a' = q.getD 3 [] ∧ rec.called = q.getD 5 []) ∧
          ∃ z ∈ t.state.stored, z.2.1.rho = rec.rho ∧ z.2.1.t = rec.t ∧ z.2.1.keyNo = pool.key.keyNo := by
  obtain ⟨⟨d0, hd0, hseats, a', rec, hrec, e3, e5, z, hz, hzof⟩, -, -⟩ := ht.readyPhases h p b2 rd hp hl l e a pool hlk hat ha hk
  obtain ⟨y0, hy0, -, hrho0, hT0⟩ := ht.ledger.shares h a' rec hrec
  obtain rfl : y0 = z := Option.some.inj (hy0.symm.trans hz)
  obtain ⟨d1, hd1, hdec, huniq, -, -⟩ := ht.ledger.readyRuns h p hp b2 rd hl
  obtain rfl : d0 = d1 := huniq d0 hd0
  have hw := ledger_online_phases' (X := X) w.ledger en (p.number, b2) o he d0 (by rw [hh, hpr]; exact hd0)
    (fun d' hd' => huniq d' (by rw [hh, hpr] at hd'; exact hd')) hsh
  obtain ⟨hruns, -⟩ := hgr.ledger
  obtain ⟨y, hy, ey⟩ := rec_held k N fin out last pq ht hrec
  refine ⟨(en.host, en.proc, (p.number, b2), openingOf o), by rw [ledger_cons w w' en hlog]; exact hw, hh, rfl, d0,
    by rw [hh, hpr]; exact hruns _ hd0, fun i => ?_, a', rec, by rw [hh]; exact hgr.keyShare k hrec, ⟨rd.parts, hdec, e3, e5⟩,
    y0, List.mem_of_getElem? hy0, hrho0, hT0, hzof⟩
  refine (partiesOf_grows hgr.committees (committees_inj pq ht'.committees) d0 (fun q' hq' => ?_) i).trans (hseats i)
  obtain rfl : q' = rd.parts := Option.some.inj ((Option.mem_def.1 hq').symm.trans hdec)
  exact ⟨y, hy, ey.trans e3⟩

theorem move_started_log {X : Tables} (w : World (partyQ (G := G) pq) X) (u : Fin 3 → Sixty) (h : Party G) (x : Public)
    (f : Fault) (c : ℕ) {r : Handle} {y : Option Bytes}
    (hz : (World.move k N (partyQ pq) X u (.ask h x f c) w).1 = .started (some r) y) :
    ∃ en, (World.move k N (partyQ pq) X u (.ask h x f c) w).2.log = en :: w.log ∧ en.host = h ∧ en.proc = (w.started h).1 ∧
      en.call = x ∧ en.shown = .started (some r) y := by
  simp only [World.move] at hz ⊢
  split at hz
  · split_ifs at hz ⊢ with hp
    · unfold World.take at hz ⊢
      split at hz
      · split_ifs at hz ⊢ with hk
        all_goals first | exact ⟨_, rfl, rfl, rfl, rfl, hz⟩ | cases hz
      all_goals first | exact ⟨_, rfl, rfl, rfl, rfl, hz⟩ | cases hz
    all_goals first | exact ⟨_, rfl, rfl, rfl, rfl, hz⟩ | cases hz
  all_goals first | exact ⟨_, rfl, rfl, rfl, rfl, hz⟩ | cases hz

theorem tagged_new {X : Tables} {n n' : ℕ} {hist hist' : List Point} {w w' : World (partyQ (G := G) pq) X}
    {t t' : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t)
    (ht' : Tied k N fin out last X pq n' hist' w' t') (hgr : Grows' w w')
    {h : Party G} {p : Proc G} {b2 : ℕ} {rd : ReadyOf G} {o m' : Bytes} {τ : Tag G} (hp : t.st.procs h = some p)
    (hdead : p.dead = false) (hl : p.ready.lookup b2 = some rd)
    (hwa : Opening.OnlineAt t.below.1.1 t.state rd.c o τ.2.1 m' (some τ.1))
    (en : Logged G) (hlog : w'.log = en :: w.log) (he : en.call = .openSigning (p.number, b2) o) (hh : en.host = h)
    (hpr : en.proc = (w.started h).1) (hsh : ∃ r x, en.shown = .started (some r) x) :
    ∃ x ∈ w'.ledger.sessions, x.1 = k.host τ.1 ∧ x.2.2.2 = m' ∧
      ∃ dd, (x.1, x.2.1, x.2.2.1, dd) ∈ w'.ledger.runs ∧ (∀ i, w'.SignsIn dd i ↔ i ∈ τ.2.1.task.parties) ∧
        ∃ a' rec, w'.HoldsShare k x.1 a' rec ∧ (∃ q ∈ decodeParts dd, List.ofFn a' = q.getD 3 [] ∧ rec.called = q.getD 5 []) ∧
          ∀ S key K, τ.2.1.task = .batch S key K → ∃ z ∈ t.state.stored, z.2.1.rho = rec.rho ∧ z.2.1.t = rec.t ∧ z.2.1.keyNo = key.keyNo := by
  obtain ⟨l, e, rid, tsb, hlk, hat, hdec, -, a, ha, hdd, hseat⟩ := hwa
  have hτs : τ.1 = a.party := hseat τ.1 rfl
  obtain ⟨q, hq⟩ : ∃ q, w.proc h = some q := by
    cases hwq : w.proc h with
    | none => exact absurd ((ht.procs h).1.1 hwq) (by simp [hp])
    | some q => exact ⟨q, rfl⟩
  have hR := ht.ready h q p hq hp
  obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.1 (hR.2 b2 rd hdead hl)
  obtain ⟨rd', hl', -, -, ⟨H, keep, pool, hend, hHs, -, -, -, hpkey, -⟩, -⟩ := hR.1 b2 rb hrb
  have hrd : rd' = rd := Option.some.inj (hl'.symm.trans hl)
  rw [hrd] at hend hHs
  obtain ⟨l', e', a', hlk', -, -, hat', ha', ha's, -, hdgt, hkept, -⟩ := hend
  have hll : l' = l := Option.some.inj (hlk'.symm.trans hlk)
  subst hll
  have hee : e' = e := Sum.inr.inj (hat'.symm.trans hat)
  subst hee
  have haa : a' = a := Option.some.inj (ha'.symm.trans ha)
  subst haa
  have hm : openingOf o = m' := by simp [openingOf, hdec]
  obtain ⟨x, hx, hx1, hx2, dd, hrun, hseats, a1, rec, hrec, hq, z, hz, hzr, hzT, hzof⟩ :=
    tagged_online k N fin out last pq ht ht' hgr hp hl hlk hat ha' (by simpa using hkept) en hlog he hh hpr hsh
  refine ⟨x, hx, ?_, hx2.trans hm, dd, hrun, fun i => (hseats i).trans (by rw [hdd]), a1, rec, hrec, hq,
    fun S key K eK => ⟨z, hz, hzr, hzT, ?_⟩⟩
  · rw [hx1, hτs, ha's, hHs]
    exact ((ht.hosted h p hp).2 b2 rd hl).symm
  · have e1 : a'.transcript.task = .batch S key K := by rw [hdd] at eK; exact eK
    rw [hzof, hpkey S key K (hdgt.symm.trans e1)]

theorem recs_step {X : Tables} (x : Move G) (u : Fin 3 → Sixty) (t : Beside k N fin out last) :
    ∀ res ∈ ((fedQ k N fin out last).step X x u t).support, ∀ z ∈ t.state.stored,
      z ∈ (Beside.state (k := k) (N := N) res.2.1).stored := by
  intro res hres z hz
  obtain ⟨s', d', b', hpath, e⟩ := fed_path k N fin out last X x u t res hres
  rw [e]
  exact below_keeps k last (I := fun s : OnState G => z ∈ s.1.2.2.2.stored)
    (fun ch s x f hs => by
      obtain ⟨new, hn, -⟩ := wire_recs (k := k) (X := X) (ch := ch) s x f
      show z ∈ (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1.2.1.2.stored
      rw [hn]; exact List.mem_append_right _ hs) hpath hz

theorem ready_key {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {p : Proc G} {b2 : ℕ} {rd : ReadyOf G}
    (hp : t.st.procs h = some p) (hdead : p.dead = false) (hl : p.ready.lookup b2 = some rd) {l : Link G} {e : ℕ}
    {a : OnlineRun G} {pool : ReadyBatch} (hlk : t.below.1.1.links[rd.c]? = some l) (hat : l.runBelow = .inr e)
    (ha : t.state.runs[e]? = some a) (hk : a.result = some (some pool)) : ∃ S K, a.transcript.task = .batch S pool.key K := by
  obtain ⟨q, hq⟩ : ∃ q, w.proc h = some q := by
    cases hwq : w.proc h with
    | none => exact absurd ((ht.procs h).1.1 hwq) (by simp [hp])
    | some q => exact ⟨q, rfl⟩
  have hR := ht.ready h q p hq hp
  obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.1 (hR.2 b2 rd hdead hl)
  obtain ⟨rd', hl', -, -, ⟨H, keep, pool', hend, -, -, -, ⟨S, key, K, hb⟩, hpkey, -⟩, -⟩ := hR.1 b2 rb hrb
  have hrd : rd' = rd := Option.some.inj (hl'.symm.trans hl)
  rw [hrd] at hend
  obtain ⟨l', e', a', hlk', -, -, hat', ha', -, -, hdgt, hkept, -⟩ := hend
  have hll : l' = l := Option.some.inj (hlk'.symm.trans hlk)
  subst hll
  have hee : e' = e := Sum.inr.inj (hat'.symm.trans hat)
  subst hee
  have haa : a' = a := Option.some.inj (ha'.symm.trans ha)
  subst haa
  have hpp : pool' = pool := by
    rw [hk] at hkept; simpa using hkept.symm
  subst hpp
  exact ⟨S, K, by rw [hdgt, hb, hpkey S key K hb]⟩

theorem sign_step {X : Tables} {n n' : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (x : Move G) (u : Fin 3 → Sixty)
    (ht : Tied k N fin out last X pq n hist w t) (hs : Side k N fin out last pq X w t)
    (hg : SignTie k N fin out last pq X w t)
    (res : Move.Reply x × Beside k N fin out last × List Point) (hres : res ∈ ((fedQ k N fin out last).step X x u t).support)
    (e : (World.move k N (partyQ pq) X u x w).1 = res.1)
    (ht' : Tied k N fin out last X pq n' hist' (World.move k N (partyQ pq) X u x w).2 res.2.1) :
    SignTie k N fin out last pq X (World.move k N (partyQ pq) X u x w).2 res.2.1 := by
  have hgr := move_grows k N (partyQ pq) X u x w
  have hrecs := recs_step k N fin out last x u t res hres
  have hoh : ∀ (dd : Transcript G) m, dd.Opens m → dd.OpenHead := fun dd m ⟨c, hc, h1, _⟩ => ⟨c, hc, h1⟩
  by_cases hxw : ∃ h b o f c, x = .ask h (.openSigning b o) f c
  · obtain ⟨h, b, o, f, c, rfl⟩ := hxw
    obtain ⟨hclean, hopen⟩ := fed_open_online k last X N fin out h b o f c u t hg.clean res hres
    refine ⟨fun τ hτ hj m hop => ?_, fun y hy => ?_, hclean⟩
    · rcases hopen.1 τ hτ (hoh _ m hop) with hold | ⟨⟨r', y', hst⟩, p, rd, hp, hb1, hdead, hl, hwa⟩
      · exact tagged_keep k N fin out last pq ht ht' hgr hrecs (hg.tagged τ hold hj m hop)
      · have hmm : ((decodeParts o).getD []).getD 2 [] = m := by
          obtain ⟨l, e, rid, tsb, -, -, -, -, a, -, hdd, -⟩ := hwa
          obtain ⟨c0, hc0, -, hc2⟩ := hop
          rw [hdd] at hc0
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc0
          subst hc0
          exact hc2
        obtain ⟨en, hlog, hh, hpr, hcall, hshown⟩ := move_started_log k N pq w u h (.openSigning b o) f c (e.trans hst)
        have he : en.call = .openSigning (p.number, b.2) o := by rw [hcall, ← hb1]
        obtain ⟨x, hx, hx1, hx2, dd, hrun, hseats, a1, rec, hrec, hq, hz⟩ :=
          tagged_new k N fin out last pq ht ht' hgr hp hdead hl hwa en hlog he hh hpr ⟨r', y', hshown⟩
        exact ⟨x, hx, hx1, hx2.trans hmm, dd, hrun, hseats, a1, rec, hrec, hq,
          fun S key K eK => let ⟨z, hz1, hz2⟩ := hz S key K eK; ⟨z, hrecs z hz1, hz2⟩⟩
    · rcases hopen.2 y hy with hold | ⟨p, rd, hp, hb1, hdead, hl, hwa, hkey⟩
      · exact hg.phases y hold
      · obtain ⟨l, e, rid, tsb, hlk, hat, -, hne, a, ha, hdd, -⟩ := hwa
        obtain ⟨l2, e2, a2, pool, hlk2, hat2, ha2, hk2, hy1⟩ := hkey
        obtain rfl : l2 = l := Option.some.inj (hlk2.symm.trans hlk)
        obtain rfl : e2 = e := Sum.inr.inj (hat2.symm.trans hat)
        obtain rfl : a2 = a := Option.some.inj (ha2.symm.trans ha)
        obtain ⟨S, K, hS⟩ := ready_key k N fin out last pq ht hp hdead hl hlk hat ha hk2
        exact ⟨⟨_, by rw [hdd]; rfl, hne, rfl⟩, S, pool.key, K, by rw [hdd]; exact hS, hy1.symm⟩
  · have hx : ∀ h b o f c, x ≠ .ask h (.openSigning b o) f c := fun h b o f c e => hxw ⟨h, b, o, f, c, e⟩
    obtain ⟨hclean, hopen⟩ := fed_open k last X N fin out x hx u t hg.clean res hres
    refine ⟨fun τ hτ hj m hop => ?_, fun y hy => ?_, hclean⟩
    · rcases hopen.1 τ hτ (hoh _ m hop) with hold | hF
      · exact tagged_keep k N fin out last pq ht ht' hgr hrecs (hg.tagged τ hold hj m hop)
      · exact hF.elim
    · rcases hopen.2 y hy with hold | hF
      · exact hg.phases y hold
      · exact hF.elim
end Refine.MoulinMajorityFull
