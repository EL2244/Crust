import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineRefused
import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineStart
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordA1Seen
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W}

theorem Tied.bump {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) : Tied k N fin out last X pq (n + 1) hist w t := by
  refine { ht with
    procs := fun h => ⟨(ht.procs h).1, fun q p hq hp => ?_⟩
    count := ⟨by have := ht.count.1; omega, by have := ht.count.2; omega⟩ }
  obtain ⟨a, b, c, d, e⟩ := (ht.procs h).2 q p hq hp
  exact ⟨a, b, by omega, by omega, e⟩

theorem ask_none' {s : St G} {h : Party G} (hs : s.procs h = none) (x : Public) (f : Fault) (c : ℕ) :
    St.ask k N s h x f c = pure (.word false, s) := by simp [St.ask, hs]

theorem online_passes_iff {w : World (partyQ (G := G) pq) X} {s : St G} {h : Party G} {p : Proc G} (hc : w.calls h = p.calls)
    (b : Handle) (o : Bytes) : w.Passes k N h (.openSigning b o) ↔ s.Passes k N h p (.openSigning b o) := by
  simp [World.Passes, St.Passes, World.Admits, St.Admits, World.Caps, St.Caps, hc]

theorem online_wp_quiet {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {s : St G} {h : Party G} {p : Proc G}
    {c : ℕ} {b : Handle} {o : Bytes} (z : Hosts G × Lower k last × List Point)
    (hno : ∀ rd rid ts m, (if p.dead ∨ b.1 ≠ p.number then none else p.ready.lookup b.2) = some rd →
      decodeParts o = some [rid, ts, m] → ¬ (rd.sid = rid ∧ (rd.named, m) ∈ p.approved)) :
    WpRun k last X (s.sign h p c b o) z (fun r z' => r = (no, s) ∧ z'.1 = z.1 ∧ z'.2.1 = z.2.1 ∧ (∃ q, z'.2.2 = z.2.2 ++ q) ∧
      ∀ rd rid ts m, (if p.dead ∨ b.1 ≠ p.number then none else p.ready.lookup b.2) = some rd →
        decodeParts o = some [rid, ts, m] → approvalPt rd.named m ∈ z'.2.2) := by
  obtain ⟨z1, z2, z3⟩ := z
  unfold St.sign
  split
  · rename_i rd rid ts m h1 h2
    rw [wpRun_bind]
    refine wpRun_approvalAt rd.named m ?_
    rw [if_neg (hno rd rid ts m h1 h2), wpRun_pure]
    refine ⟨rfl, rfl, rfl, ⟨[_], rfl⟩, fun rd' rid' ts' m' h1' h2' => ?_⟩
    rw [h1] at h1'; rw [h2] at h2'
    obtain rfl := Option.some_inj.mp h1'
    obtain ⟨-, -, rfl⟩ : rid = rid' ∧ ts = ts' ∧ m = m' := by simpa using h2'
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · rename_i hx
    rw [wpRun_pure]
    refine ⟨rfl, rfl, rfl, ⟨[], by simp⟩, fun rd rid ts m h1 h2 => ?_⟩
    exact (hx rd rid ts m h1 h2).elim

theorem online_refused {M} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (hR : Reach k M) (hnM : n < M) (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hwq : w.proc h = some q) (hp : t.st.procs h = some p) (b : Handle) (o : Bytes) (f : Fault) (c : ℕ) (u : Fin 3 → Sixty)
    (hpass : t.st.Passes k N h p (.openSigning b o) ∧ c < 2 ^ 64)
    {res : Shown × Beside k N fin out last × List Point} {s' : St G} {d' : Hosts G} {b' : Lower k last}
    (hpath : Approvals.Path (GateRun k last X) ((t.st.put h { p with calls := p.calls + 1 }).sign h { p with calls := p.calls + 1 } c b o)
      (t.held, feedBelow t u, []) (res.1, s') (d', b', res.2.2))
    (hres2 : res.2.1 = (s', d', unfeed b')) (hst : ¬ Stop X (.ask h (.openSigning b o) f c) u hist res.2.2)
    (rd : ReadyOf G) (rid ts m : Bytes) (hl : p.ready.lookup b.2 = some rd) (hdead : p.dead = false) (hnum : b.1 = p.number)
    (h2 : decodeParts o = some [rid, ts, m]) (h3 : rd.sid = rid ∧ (rd.named, m) ∈ p.approved) (rb : B)
    (hrb : q.party.ready b.2 = some rb)
    (e : EndQ) (htake : (pq.ops X).take rb true ts m = some (.error e)) (hw64 : System.Platform.numBits = 64) :
    (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).1 = res.1 ∧
      Tied k N fin out last X pq (n + 1) (hist ++ res.2.2) (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).2
        res.2.1 := by
  have hq39 : q.calls < 2 ^ 39 := by
    obtain ⟨hpt, hc, -, -, -⟩ := (ht.procs h).2 q p hwq hp
    rw [hpt.qcalls, ← hc]; exact World.Passes.calls39 ((online_passes_iff hc b o).2 hpass.1)
  have hrun : ∃ d0, (h, (w.started h).1, (p.number, b.2), d0) ∈ w.ledger.runs ∧ decodeParts d0 = some rd.parts ∧
      (∀ d', (h, (w.started h).1, (p.number, b.2), d') ∈ w.ledger.runs → d' = d0) ∧ rd.named = rd.parts.getD 5 [] ∧
      ∃ x ∈ t.st.committees, x.1 = G.committee rd.party ∧ x.2.2 = rd.parts.getD 3 [] := ht.ledger.readyRuns h p hp b.2 rd hl
  exact online_refused_core hR hnM ht hwq hp b o f c u hpass hpath hres2 hst rd rid ts m hl hdead hnum h2 h3 rb hrb e htake hq39 hw64 hrun

theorem online_started {M} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (hR : Reach k M) (hnM : n < M) (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hwq : w.proc h = some q) (hp : t.st.procs h = some p) (b : Handle) (o : Bytes) (f : Fault) (c : ℕ) (u : Fin 3 → Sixty)
    (hpass : t.st.Passes k N h p (.openSigning b o) ∧ c < 2 ^ 64)
    {res : Shown × Beside k N fin out last × List Point} {s' : St G} {d' : Hosts G} {b' : Lower k last}
    (hpath : Approvals.Path (GateRun k last X) ((t.st.put h { p with calls := p.calls + 1 }).sign h { p with calls := p.calls + 1 } c b o)
      (t.held, feedBelow t u, []) (res.1, s') (d', b', res.2.2))
    (hres2 : res.2.1 = (s', d', unfeed b')) (hst : ¬ Stop X (.ask h (.openSigning b o) f c) u hist res.2.2)
    (rd : ReadyOf G) (rid ts m : Bytes) (hl : p.ready.lookup b.2 = some rd) (hdead : p.dead = false) (hnum : b.1 = p.number)
    (h2 : decodeParts o = some [rid, ts, m]) (h3 : rd.sid = rid ∧ (rd.named, m) ∈ p.approved) (rb : B)
    (hrb : q.party.ready b.2 = some rb)
    (wv : W) (rb' : B) (htake : (pq.ops X).take rb true ts m = some (.ok (wv, rb')))
    (hG : G.Ok) (hK : X.K = k.K) (hle : p.started ≤ t.st.links) (hpq : pq.Sound) (hw64 : System.Platform.numBits = 64) :
    (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).1 = res.1 ∧
      Tied k N fin out last X pq (n + 1) (hist ++ res.2.2) (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).2
        res.2.1 := by
  exact online_started' hR hnM ht hwq hp b o f c u hpass hpath hres2 hst rd rid ts m hl hdead hnum h2 h3 rb hrb wv rb' htake hG hK hle hpq hw64

theorem online_open {M} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (hR : Reach k M) (hnM : n < M) (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hwq : w.proc h = some q) (hp : t.st.procs h = some p) (b : Handle) (o : Bytes) (f : Fault) (c : ℕ) (u : Fin 3 → Sixty)
    (hpass : t.st.Passes k N h p (.openSigning b o) ∧ c < 2 ^ 64)
    {res : Shown × Beside k N fin out last × List Point} {s' : St G} {d' : Hosts G} {b' : Lower k last}
    (hpath : Approvals.Path (GateRun k last X) ((t.st.put h { p with calls := p.calls + 1 }).sign h { p with calls := p.calls + 1 } c b o)
      (t.held, feedBelow t u, []) (res.1, s') (d', b', res.2.2))
    (hres2 : res.2.1 = (s', d', unfeed b')) (hst : ¬ Stop X (.ask h (.openSigning b o) f c) u hist res.2.2)
    (hopen : ∃ rd rid ts m, (if p.dead ∨ b.1 ≠ p.number then none else p.ready.lookup b.2) = some rd ∧
      decodeParts o = some [rid, ts, m] ∧ rd.sid = rid ∧ (rd.named, m) ∈ p.approved)
    (hG : G.Ok) (hK : X.K = k.K) (hle : p.started ≤ t.st.links) (hpq : pq.Sound) (hw64 : System.Platform.numBits = 64) :
    (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).1 = res.1 ∧
      Tied k N fin out last X pq (n + 1) (hist ++ res.2.2) (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).2
        res.2.1 := by
  obtain ⟨rd, rid, ts, m, h1, h2, h3⟩ := hopen
  have hx : p.dead = false ∧ b.1 = p.number ∧ p.ready.lookup b.2 = some rd := by
    by_cases hc : p.dead = true ∨ b.1 ≠ p.number
    · rw [if_pos hc] at h1; cases h1
    · rw [if_neg hc] at h1; push_neg at hc; exact ⟨by simpa using hc.1, hc.2, h1⟩
  obtain ⟨hdead, hnum, hl⟩ := hx
  have hRd := ht.ready h q p hwq hp
  obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.1 (hRd.2 b.2 rd hdead hl)
  obtain ⟨-, -, -, -, ⟨H, keep, pool, -, -, -, ⟨Inv, hI, hInv⟩, -⟩, -⟩ := hRd.1 b.2 rb hrb
  have hU : Aeneas.Std.Usize.max = 2 ^ 64 - 1 := by simp [Aeneas.Std.Usize.max, Aeneas.Std.Usize.numBits, hw64]
  have ho : o.length < 2 ^ 60 := hpass.1.2.1 o (by simp [Public.strings])
  have hm : m.length ≤ Aeneas.Std.Usize.max := by
    have := decodeParts_part_le h2 (x := m) (by simp); rw [hU]; omega
  have hts : ts.length ≤ Aeneas.Std.Usize.max := by
    have := decodeParts_part_le h2 (x := ts) (by simp); rw [hU]; omega
  have hsome := (hInv rb pool hI ts m hm hts).1
  cases htk : (pq.ops X).take rb true ts m with
  | none => rw [htk] at hsome; cases hsome
  | some x =>
    cases x with
    | error e => exact online_refused hR hnM ht hwq hp b o f c u hpass hpath hres2 hst rd rid ts m hl hdead hnum h2 h3 rb hrb e htk hw64
    | ok y => exact online_started hR hnM ht hwq hp b o f c u hpass hpath hres2 hst rd rid ts m hl hdead hnum h2 h3 rb hrb y.1 y.2 htk hG hK hle hpq hw64

theorem online_live {M} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (hR : Reach k M) (hnM : n < M) (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hwq : w.proc h = some q) (hp : t.st.procs h = some p) (b : Handle) (o : Bytes) (f : Fault) (c : ℕ) (u : Fin 3 → Sixty)
    (hpass : t.st.Passes k N h p (.openSigning b o) ∧ c < 2 ^ 64)
    {res : Shown × Beside k N fin out last × List Point} {s' : St G} {d' : Hosts G} {b' : Lower k last}
    (hpath : Approvals.Path (GateRun k last X) ((t.st.put h { p with calls := p.calls + 1 }).sign h { p with calls := p.calls + 1 } c b o)
      (t.held, feedBelow t u, []) (res.1, s') (d', b', res.2.2))
    (hres2 : res.2.1 = (s', d', unfeed b')) (hst : ¬ Stop X (.ask h (.openSigning b o) f c) u hist res.2.2)
    (hG : G.Ok) (hK : X.K = k.K) (hle : p.started ≤ t.st.links) (hpq : pq.Sound) (hw64 : System.Platform.numBits = 64) :
    (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).1 = res.1 ∧
      Tied k N fin out last X pq (n + 1) (hist ++ res.2.2) (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).2
        res.2.1 := by
  by_cases hopen : ∃ rd rid ts m, (if p.dead ∨ b.1 ≠ p.number then none else p.ready.lookup b.2) = some rd ∧
      decodeParts o = some [rid, ts, m] ∧ rd.sid = rid ∧ (rd.named, m) ∈ p.approved
  · exact online_open hR hnM ht hwq hp b o f c u hpass hpath hres2 hst hopen hG hK hle hpq hw64
  have hno : ∀ rd rid ts m, (if ({ p with calls := p.calls + 1 } : Proc G).dead ∨ b.1 ≠ ({ p with calls := p.calls + 1 } : Proc G).number
      then none else ({ p with calls := p.calls + 1 } : Proc G).ready.lookup b.2) = some rd → decodeParts o = some [rid, ts, m] →
      ¬ (rd.sid = rid ∧ (rd.named, m) ∈ ({ p with calls := p.calls + 1 } : Proc G).approved) :=
    fun rd rid ts m h1 h2 h3 => hopen ⟨rd, rid, ts, m, h1, h2, h3⟩
  obtain ⟨e1, e2, e3, ⟨pts, e4⟩, e5⟩ := online_wp_quiet (X := X) (t.held, feedBelow t u, []) hno _ _ hpath
  obtain ⟨e1a, -⟩ := Prod.mk.inj e1
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hwq hp
  have hA := ht.approvals h q p hwq hp
  have hRd := ht.ready h q p hwq hp
  have hq39 : q.calls < 2 ^ 39 := by
    obtain ⟨-, hc, -, -, -⟩ := (ht.procs h).2 q p hwq hp
    rw [hpt.qcalls, ← hc]
    exact World.Passes.calls39 ((online_passes_iff hc b o).2 hpass.1)
  have hq : SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q =
      .ok (.started none none,
        { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 }) := by
    unfold SignerQ.call
    rw [if_neg (not_not.2 hq39)]
    refine openOnline_quiet (pq.ops X) (pq.run X) _ b o hpt.cleared ?_
    intro hs bn rid tries m rb h1 h2 h3 ⟨h4, h5⟩
    have hnum : b.1 = p.number ∧ bn = b.2 := by
      unfold SignerQ.own at h1; split_ifs at h1 with e
      · exact ⟨e.trans hpt.number, (Option.some_inj.mp h1).symm⟩
    have hdec : decodeParts o = some [rid, tries, m] := by
      cases hd : decodeParts o with
      | none => rw [hd] at h2; cases h2
      | some l => rw [hd] at h2; exact (Option.filter_eq_some_iff.mp h2).1 ▸ rfl
    obtain ⟨rd, hl, hrid, hnamed, -, -⟩ := hRd.1 bn rb h3
    have hs' : q.party.host.sound = true := hs
    have hdead : p.dead = false := by rw [hpt.mem.dead, hs']; rfl
    refine hopen ⟨rd, rid, tries, m, ?_, hdec, hrid.trans h4, ?_⟩
    · rw [if_neg (by simp [hdead, hnum.1]), ← hnum.2, hl]
    · have hc : ¬ Collides X hist res.2.2 := fun hcol => hst ⟨rfl, Or.inr (Or.inr hcol)⟩
      have hpt' : approvalPt rd.named m ∈ res.2.2 := e5 rd rid tries m (by rw [if_neg (by simp [hdead, hnum.1]), ← hnum.2, hl]) hdec
      have hmlen : m.length < 2 ^ 100 := by
        have h1 := hpass.1.2.1 o (by simp [Public.strings])
        have h2 := decodeParts_part_le hdec (by simp : m ∈ [rid, tries, m])
        omega
      rw [hnamed] at hpt' ⊢
      exact approved_of_apart hc hA (by simp) hmlen hpt' h5
  rw [hq]
  simp only at e2 e3 e4
  refine ⟨(congrArg Prod.fst (take_keep w h (.openSigning b o) _ _ rfl (ht.fit h))).trans e1a.symm, ?_⟩
  rw [hres2, e2, e3, e4, List.nil_append, (Prod.mk.inj e1).2]
  have hg := good_keep ht.good (.ask h (.openSigning b o) f c) u res.2.2 hst
  have hk : (Move.ask h (.openSigning b o) f c : Move G).keep hist res.2.2 = hist ++ pts := by simp [Move.keep, Move.isOra, e4]
  exact online_quiet_finish ht hwq hp b o ⟨u, f, w.disk h, c⟩ rfl pts _ (fun r x e => by cases e) (fun rb e => by cases e) (hk ▸ hg)

variable (k N fin out last pq) (r : Rest) (M : ℕ)
theorem keeps_online (hpq : pq.Sound) (hG : G.Ok) (hw64 : System.Platform.numBits = 64) (hR : Reach k M) (d : Drawn) (h : Party G) (b : Handle) (o : Bytes) (f : Fault) (c : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h (.openSigning b o) f c) := by
  intro n w t hist u ht hn res hres hst
  have hnM : n < M := hn rfl
  obtain ⟨s', d', b', hpath, hres2⟩ := fed_path k N fin out last (Tables.of k r d) _ u t res hres
  change Approvals.Path _ (t.st.ask k N h (.openSigning b o) f c) _ _ _ at hpath
  cases hwq : w.proc h with
  | none =>
    have hsp : t.st.procs h = none := (ht.procs h).1.1 hwq
    rw [ask_none' hsp] at hpath
    obtain ⟨e1, e2⟩ := hpath
    obtain ⟨e3, e4⟩ := Prod.mk.inj e1
    obtain ⟨e5, e6, e7⟩ : d' = t.held ∧ b' = feedBelow t u ∧ res.2.2 = [] := by
      have := e2; simp only [Prod.mk.injEq] at this; exact ⟨this.1, this.2.1, this.2.2⟩
    have hE : res.2.1 = t := by rw [hres2, e4, e5, e6]; rfl
    simp only [World.move, hwq]
    refine ⟨e3.symm, ?_⟩
    show Tied k N fin out last (Tables.of k r d) pq (n + 1) (hist ++ res.2.2) w res.2.1
    rw [hE, e7, List.append_nil]
    exact ht.bump
  | some q =>
    obtain ⟨p, hp⟩ : ∃ p, t.st.procs h = some p := by
      cases hsp : t.st.procs h with
      | none => exact absurd ((ht.procs h).1.2 hsp) (by simp [hwq])
      | some p => exact ⟨p, rfl⟩
    obtain ⟨-, hcalls, -, -, -⟩ := (ht.procs h).2 q p hwq hp
    simp only [World.move, hwq]
    have hx : (f.fails = true → ∀ d', Public.openSigning b o ≠ .start d' ∧ Public.openSigning b o ≠ .join d') := fun _ _ => ⟨nofun, nofun⟩
    by_cases hpass : t.st.Passes k N h p (.openSigning b o) ∧ c < 2 ^ 64
    · have hW : w.Passes k N h (.openSigning b o) ∧ c < 2 ^ 64 ∧
          (f.fails = true → ∀ d', Public.openSigning b o ≠ .start d' ∧ Public.openSigning b o ≠ .join d') :=
        ⟨(online_passes_iff hcalls b o).2 hpass.1, hpass.2, hx⟩
      have hS : St.Passes k N t.st h p (.openSigning b o) ∧ c < 2 ^ 64 ∧
          (f.fails = true → ∀ d', Public.openSigning b o ≠ .start d' ∧ Public.openSigning b o ≠ .join d') := ⟨hpass.1, hpass.2, hx⟩
      rw [if_pos hW]
      simp only [St.ask, hp] at hpath
      rw [if_pos hS] at hpath
      have hle : p.started ≤ t.st.links := ((ht.procs h).2 q p hwq hp).1.startedLe
      exact online_live hR hnM ht hwq hp b o f c u hpass hpath hres2 hst hG rfl hle hpq hw64
    · have hW : ¬ (w.Passes k N h (.openSigning b o) ∧ c < 2 ^ 64 ∧
          (f.fails = true → ∀ d', Public.openSigning b o ≠ .start d' ∧ Public.openSigning b o ≠ .join d')) :=
        fun u' => hpass ⟨(online_passes_iff hcalls b o).1 u'.1, u'.2.1⟩
      have hS : ¬ (St.Passes k N t.st h p (.openSigning b o) ∧ c < 2 ^ 64 ∧
          (f.fails = true → ∀ d', Public.openSigning b o ≠ .start d' ∧ Public.openSigning b o ≠ .join d')) := fun u' => hpass ⟨u'.1, u'.2.1⟩
      rw [if_neg hW]
      simp only [St.ask, hp] at hpath
      rw [if_neg hS] at hpath
      obtain ⟨e1, e2⟩ := hpath
      obtain ⟨e3, e4⟩ := Prod.mk.inj e1
      obtain ⟨e5, e6, e7⟩ : d' = t.held ∧ b' = feedBelow t u ∧ res.2.2 = [] := by
        have := e2; simp only [Prod.mk.injEq] at this; exact ⟨this.1, this.2.1, this.2.2⟩
      have hE : res.2.1 = t := by rw [hres2, e4, e5, e6]; rfl
      refine ⟨e3.symm, ?_⟩
      show Tied k N fin out last (Tables.of k r d) pq (n + 1) (hist ++ res.2.2) w res.2.1
      rw [hE, e7, List.append_nil]
      exact ht.bump
end Refine.MoulinMajorityFull
