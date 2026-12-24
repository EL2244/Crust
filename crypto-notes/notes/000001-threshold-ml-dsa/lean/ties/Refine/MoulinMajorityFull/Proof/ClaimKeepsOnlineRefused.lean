import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineLedger
import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineOpen
import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineQ
import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineRefuse
import Refine.MoulinMajorityFull.Proof.PartyBoundsAll
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W} {M : ℕ}

theorem online_refused_core {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (hR : Reach k M) (hnM : n < M) (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hwq : w.proc h = some q) (hp : t.st.procs h = some p) (b : Handle) (o : Bytes) (f : Fault) (c : ℕ) (u : Fin 3 → Sixty)
    (hpass : t.st.Passes k N h p (.openSigning b o) ∧ c < 2 ^ 64)
    {res : Shown × Beside k N fin out last × List Point} {s' : St G} {d' : Hosts G} {b' : Lower k last}
    (hpath : Approvals.Path (GateRun k last X) ((t.st.put h { p with calls := p.calls + 1 }).sign h { p with calls := p.calls + 1 } c b o)
      (t.held, feedBelow t u, []) (res.1, s') (d', b', res.2.2))
    (hres2 : res.2.1 = (s', d', unfeed b')) (hst : ¬ Stop X (.ask h (.openSigning b o) f c) u hist res.2.2)
    (rd : ReadyOf G) (rid ts m : Bytes) (hl : p.ready.lookup b.2 = some rd) (hdead : p.dead = false) (hnum : b.1 = p.number)
    (h2 : decodeParts o = some [rid, ts, m]) (h3 : rd.sid = rid ∧ (rd.named, m) ∈ p.approved) (rb : B)
    (hrb : q.party.ready b.2 = some rb) (e : EndQ) (htake : (pq.ops X).take rb true ts m = some (.error e))
    (hq39 : q.calls < 2 ^ 39) (hw64 : System.Platform.numBits = 64)
    (hrun : ∃ d0, (h, (w.started h).1, (p.number, b.2), d0) ∈ w.ledger.runs ∧ decodeParts d0 = some rd.parts ∧
      (∀ d', (h, (w.started h).1, (p.number, b.2), d') ∈ w.ledger.runs → d' = d0) ∧ rd.named = rd.parts.getD 5 [] ∧
      ∃ x ∈ t.st.committees, x.1 = G.committee rd.party ∧ x.2.2 = rd.parts.getD 3 []) :
    (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).1 = res.1 ∧
      Tied k N fin out last X pq (n + 1) (hist ++ res.2.2) (w.take h (.openSigning b o) (SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q)).2
        res.2.1 := by
  obtain ⟨hpt, hc, hkg0, hkg1, hfiles⟩ := (ht.procs h).2 q p hwq hp
  have hA := ht.approvals h q p hwq hp
  have hRd := ht.ready h q p hwq hp
  obtain ⟨rd', hl', hrid', hnamed, ⟨H, keep, pool, hE, -, hHr, hAs, -⟩, τ, hτ, hτl, hτj, hτs, hτn⟩ := hRd.1 b.2 rb hrb
  have erd : rd' = rd := by rw [hl] at hl'; exact (Option.some_inj.mp hl').symm
  subst rd'
  have hhost : k.host rd.party = h := (ht.hosted h p hp).2 b.2 rd hl
  have hdap : (k.host τ.party, τ.r.name, m) ∈ t.held.approved := by
    rw [hτs, hhost, hτn]; exact (hA.duty rd.named m).1 h3.2
  have h1 : (if ({ p with calls := p.calls + 1 } : Proc G).dead ∨ b.1 ≠ ({ p with calls := p.calls + 1 } : Proc G).number then none
      else ({ p with calls := p.calls + 1 } : Proc G).ready.lookup b.2) = some rd := by
    rw [if_neg (by simp [hdead, hnum])]; exact hl
  obtain ⟨q0, y, b3, l3, hlow, hz', hr'⟩ :=
    online_wp_open (X := X) t.held (feedBelow t u) [] rd rid ts m h1 h2 h3 τ hτ ⟨hτl, hτj, hdap⟩ _ _ hpath
  have hno : ¬ ∃ ts', AttemptsOk pool ts ts' := by
    obtain ⟨Inv, hI, hInv⟩ := hAs
    intro hex
    have hU : Aeneas.Std.Usize.max = 2 ^ 64 - 1 := by simp [Aeneas.Std.Usize.max, Aeneas.Std.Usize.numBits, hw64]
    have ho : o.length < 2 ^ 60 := hpass.1.2.1 o (by simp [Public.strings])
    have hm : m.length ≤ Aeneas.Std.Usize.max := by
      have := decodeParts_part_le h2 (x := m) (by simp); rw [hU]; omega
    have hts : ts.length ≤ Aeneas.Std.Usize.max := by
      have := decodeParts_part_le h2 (x := ts) (by simp); rw [hU]; omega
    obtain ⟨wv, rb', hok⟩ := (hInv rb pool hI ts m hm hts).2.1.2 hex
    rw [htake] at hok; cases hok
  have hw := online_wire_refused k X (endedL_hedged hE p.hedge c) h2 (h3.1.symm.trans hHr.symm) hno
  obtain ⟨rfl, rfl, -⟩ := lowerAct_online_refused k X (fun s y => safe_uniform k s y) (fun ch fd => hw ch fd) hlow
  have hs1 : q.party.host.sound = true := by
    have hd' := hpt.mem.dead
    rw [hdead] at hd'
    cases hh : q.party.host.sound
    · rw [hh] at hd'; cases hd'
    · rfl
  have hap1 : (q.messages (SignerQ.approval X ((pq.ops X).keyShare rb) m)).isSome = true := by
    have := hA.pairs (rd.named, m) h3.2
    rw [hnamed] at this; exact this
  have hmem : q.party.messages (SignerQ.approval X ((pq.ops X).keyShare rb) m) = true := by
    rw [hA.party]; exact hap1
  have hq : SignerQ.call pq X (.openSigning b o) ⟨u, f, w.disk h, c⟩ q = .ok (.started none none,
      { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 }) := by
    unfold SignerQ.call
    rw [if_neg (not_not.2 hq39)]
    refine openOnline_refused (X := X) (pq.ops X) (pq.run X) _ b o rid ts m rb e hs1 ?_ h2 hrb (hrid'.symm.trans h3.1) hap1 ?_
    · show (if b.1 = q.number then some b.2 else none) = some b.2
      rw [if_pos (hnum.trans hpt.number.symm)]
    · show (pq.ops X).take rb (q.party.messages (SignerQ.approval X ((pq.ops X).keyShare rb) m)) ts m = some (.error e)
      rw [hmem]; exact htake
  rw [hq]
  simp only [Option.isSome_none, Bool.false_eq_true, if_false] at hz'
  obtain ⟨rfl, rfl, hl3⟩ : d' = _ ∧ b' = _ ∧ res.2.2 = l3 := by simpa only [Prod.mk.injEq] using hz'
  simp only [onlineAfter] at hr'
  obtain ⟨hr1, rfl⟩ := Prod.mk.inj hr'
  refine ⟨(congrArg Prod.fst (take_keep w h (.openSigning b o) _ _ rfl (ht.fit h))).trans hr1.symm, ?_⟩
  rw [hres2]
  have ht' := tied_hedged ht p.hedge c
  have hkeep : ∀ z ∈ hist, z ∈ hist ++ res.2.2 := fun z hz => List.mem_append_left _ hz
  have hb : (⟨u, f, w.disk h, c⟩ : Box).disk = q.party.host.files := hfiles.symm
  have hpt1 := procTied_enter (s' := t.st.put h ({ p with calls := p.calls + 1 } : Proc G)) hpt
    ⟨u, f, w.disk h, c⟩ hb ⟨rfl, rfl, rfl⟩ (p.calls + 1)
  have hpt2 := procTied_hedged hpt1 p.hedge c
  have hready := readyTied_hedged (ht.ready h q p hwq hp) p.hedge c
  have happ := (approvedTied_enter hA ⟨u, f, w.disk h, c⟩ (p.calls + 1)).mono hkeep
    (d' := { t.held with opened := (τ.party, m) :: t.held.opened }) rfl
  have hgood : ∀ z ∈ hist ++ res.2.2, ¬ Bad X z := by
    have hg := good_keep ht.good (.ask h (.openSigning b o) f c) u res.2.2 hst
    simpa [Move.keep, Move.isOra] using hg
  have hproc : ∀ h', (update w.proc h (some ({ q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 } : SignerQ B W))) h' ≠ none → w.proc h' ≠ none := by
    intro h' hh
    by_cases e' : h' = h
    · subst e'; intro e; rw [e] at hwq; cases hwq
    · simpa [update_of_ne e'] using hh
  have hled : LedgerTied k X (t.st.put h ({ p with calls := p.calls + 1 } : Proc G))
      { t.held with opened := (τ.party, m) :: t.held.opened } t.state
      (w.take h (.openSigning b o) (.ok (.started none none, { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 }))).2 := by
    rw [take_keep w h (.openSigning b o) _ _ rfl (ht.fit h)]
    have base := ledger_after_online (s' := t.st.put h ({ p with calls := p.calls + 1 } : Proc G)) ht.ledger
      { w with proc := update w.proc h (some ({ q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 } : SignerQ B W)), calls := update w.calls h (w.calls h + 1), log := ⟨h, (w.started h).1, (w.started h).2, .openSigning b o, .started none none, w.disk h⟩ :: w.log }
      ⟨h, (w.started h).1, (w.started h).2, .openSigning b o, .started none none, w.disk h⟩
      rfl rfl rfl rfl hproc b o rfl rfl (fun r x e => by cases e) rfl
      (hsp_put (p1 := ({ p with calls := p.calls + 1 } : Proc G)) hp (fun _ h => h) (fun _ _ h => h) rfl)
    refine base.opening τ.party m ?_
    obtain ⟨d0, hr0, hq0, hu0, hn5, x, hx, hx1, hx3⟩ := hrun
    refine ⟨(x.1, x.2.1), ?_, by rw [hτs]; exact hx1, ?_⟩
    · show (x.1, x.2.1) ∈ w.committees
      rw [← ht.committees.world]; exact List.mem_map.2 ⟨x, hx, rfl⟩
    · rw [ledger_cons w _ ⟨h, (w.started h).1, (w.started h).2, .openSigning b o, .started none none, w.disk h⟩ rfl]
      have hb' : b = (p.number, b.2) := Prod.ext hnum rfl
      have hop := ledger_online_opened (X := X) w.ledger ⟨h, (w.started h).1, (w.started h).2, .openSigning b o, .started none none, w.disk h⟩
        b o rfl (by rw [ht.ledger.disks]) d0 (by rw [hb'] at hr0 ⊢; exact hr0) (fun d' hd' => hu0 d' (by rw [hb'] at hd'; exact hd'))
        rd.parts hq0 (by rw [openingOf_of h2, ← hn5]; exact ht.ledger.approved h p hp rd.named m h3.2)
      rw [openingOf_of h2] at hop
      rw [hτs, hhost, ← ht.committees.hashes x hx, hx3]
      exact hop
  exact tied_word ht' hkeep hwq hp rfl rfl (readyTied_traces hready rfl) happ (fun h' _ q₁ p₁ _ _ hA' => hA'.mono hkeep rfl)
    rfl ⟨Nat.le_succ_of_le hkg0, Nat.le_succ_of_le hkg1⟩ { hpt2 with }
    (fun h' _ q₁ p₁ _ _ hP => { procTied_congr (s' := t.st.put h ({ p with calls := p.calls + 1 } : Proc G)) hP ⟨rfl, rfl, rfl⟩ with }) ⟨rfl, rfl, rfl, rfl⟩ hled hgood
    (fun y v e => by cases e) ht.titles (fun rb e => by cases e) (ht.hosted h p hp) (ht.takes h q hwq)
end Refine.MoulinMajorityFull
