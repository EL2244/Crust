import Refine.MoulinMajorityFull.Proof.ClaimUnsignedStep
import Refine.MoulinMajorityFull.Stock.Statement.Verdict
/-! # Consent on the ledger

A session that started under a standing approval is noted on the ledger as a session and as an opening. So the clauses of Won
and Unsigned exclude Consented. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup} {P : Program G} {g : Tables}

theorem ledgerOf_cons (e : Logged G) (l : List (Logged G)) : ledgerOf g (e :: l) = Ledger.step g (ledgerOf g l) e := by
  unfold ledgerOf; rw [List.reverse_cons, List.foldl_append]; rfl
theorem step_opened (L : Ledger G) (e : Logged G) : ∀ x ∈ L.opened, x ∈ (Ledger.step g L e).opened := by
  intro x hx
  have hs : ∀ (L' : Ledger G) h p j nm new, (L'.spend h p j nm new).opened = L'.opened := by
    intro L' h p j nm new; unfold Ledger.spend; split <;> rfl
  unfold Ledger.step
  cases e.call <;> simp only [] <;> (repeat' split) <;> simp_all [hs, Ledger.files, Ledger.drop]
theorem ledgerOf_grows (newer l : List (Logged G)) : (∀ x ∈ (ledgerOf g l).runs, x ∈ (ledgerOf g (newer ++ l)).runs) ∧
    (∀ x ∈ (ledgerOf g l).sessions, x ∈ (ledgerOf g (newer ++ l)).sessions) ∧
    ∀ x ∈ (ledgerOf g l).opened, x ∈ (ledgerOf g (newer ++ l)).opened := by
  induction newer with
  | nil => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  | cons e newer ih =>
    rw [List.cons_append, ledgerOf_cons]
    exact ⟨fun x h => step_runs_mono _ e x (ih.1 x h), fun x h => step_phases_mono _ e x (ih.2.1 x h),
      fun x h => step_opened _ e x (ih.2.2 x h)⟩
/-- What the ledger notes of a session that started under a standing approval. -/
theorem Starts.noted {k : Kit G} {w : World P g} {h : Party G} {s : Saved} {S : Finset (Party G)} {m : Bytes}
    (hs : Starts k w h s S m) : ∃ p b d a, (h, p, b, m) ∈ w.ledger.sessions ∧ (h, p, b, d) ∈ w.ledger.runs ∧
      (h, List.ofFn a, m) ∈ w.ledger.opened ∧ (∀ i, w.SignsIn d i ↔ i ∈ S) ∧ w.HoldsShare k h a s ∧
      ∃ q ∈ decodeParts d, List.ofFn a = q.getD 3 [] ∧ s.called = q.getD 5 [] := by
  obtain ⟨newer, e, older, b, o, d, a, hlog, rfl, hc, rfl, ⟨r, y, hsh⟩, hf, hS, hr, ⟨q, hq, e3, e5⟩, ha⟩ := hs
  have grow := ledgerOf_grows (g := g) newer (e :: older)
  rw [← hlog, ledgerOf_cons] at grow
  have step : Ledger.step g (ledgerOf g older) e = { (ledgerOf g older).files e with
      opened := (e.host, List.ofFn a, openingOf o) :: (ledgerOf g older).opened
      sessions := (e.host, e.proc, b, openingOf o) :: (ledgerOf g older).sessions } := by
    have hf' : ((ledgerOf g older).files e).runs.find? (fun x => x.1 = e.host ∧ x.2.1 = e.proc ∧ x.2.2.1 = b) =
        some (e.host, e.proc, b, d) := hf
    have ha' : (e.host, e.proc, q.getD 5 [], openingOf o) ∈ ((ledgerOf g older).files e).approved := e5 ▸ ha
    simp only [Ledger.step, hc, hf', Option.mem_def.1 hq, Option.getD_some, if_pos ha', hsh, e3]
    rfl
  rw [step] at grow
  exact ⟨e.proc, b, d, a, grow.2.1 _ List.mem_cons_self, grow.1 _ (List.mem_of_find?_eq_some hf), grow.2.2 _ List.mem_cons_self, hS, hr,
    q, hq, e3, e5⟩
theorem honest_signer (ok : G.Ok) {ρ : ℕ} {S : Finset (Party G)} (h1 : S ⊆ G.members ρ) (h2 : S.Nonempty)
    (h3 : G.threshold ρ ≤ S.card) : (S \ G.corrupt).Nonempty := by
  have a : (S ∩ G.corrupt).card ≤ G.f ρ := (Finset.card_le_card (Finset.inter_subset_inter_right h1)).trans (ok.2 ρ).2.1
  have b := Finset.card_sdiff_add_card_inter S G.corrupt
  have c := h2.card_pos
  unfold Setup.f at a
  exact Finset.card_pos.1 (by omega)
theorem not_consented (k : Kit G) (w : World P g) (r : Saved) (m : Bytes) (ok : G.Ok) (h : Unopened k w r m ∨ Unjoined k w r m) :
    ¬ Consented k w r m := by
  rintro ⟨ρ, S, h1, h2, h3, all⟩
  obtain ⟨j0, hj0⟩ := honest_signer ok h1 h2 h3
  obtain ⟨s0, r0, t0, st0⟩ := all j0 hj0
  obtain ⟨p0, b0, d0, a0, x0, y0, -, S0, hr0, q0⟩ := st0.noted
  rcases h with h | h
  · obtain ⟨j, hj, hjc, no⟩ := h _ x0 rfl d0 y0 ⟨a0, s0, hr0, r0, t0, q0⟩
    obtain ⟨s, -, -, st⟩ := all j (Finset.mem_sdiff.2 ⟨(S0 j).1 hj, hjc⟩)
    obtain ⟨p, b, d, a, -, -, op, hS, -, q, hq, e3, -⟩ := st.noted
    obtain ⟨q', hq', x, hx, ex, ej, -⟩ := (hS j).2 ((S0 j).1 hj)
    obtain rfl : q' = q := Option.some.inj ((Option.mem_def.1 hq').symm.trans (Option.mem_def.1 hq))
    exact no x hx ej.symm (by rw [ex, ← e3]; exact op)
  · refine h _ y0 ⟨a0, s0, hr0, r0, t0, q0⟩ fun j hj hjc => ?_
    obtain ⟨s, rs, ts, st⟩ := all j (Finset.mem_sdiff.2 ⟨(S0 j).1 hj, hjc⟩)
    obtain ⟨p, b, d, a, x, y, -, hS, hr, q⟩ := st.noted
    exact ⟨_, x, rfl, rfl, d, y, fun i => (hS i).trans (S0 i).symm, a, s, hr, rs, ts, q⟩

/-! ## Beside the tie -/
variable {α β B W : Type} (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : Approvals.LayerOutput G β → State G → Box.X Bool) (pq : QParts B W)
/-- Each first message of an honest signer in the game comes from a session that started on code under a standing approval,
on a stored share of the key of its batch. -/
def ConsentTie (X : Tables) (w : World (partyQ (G := G) pq) X) (t : Beside k N fin out last) : Prop :=
  ∀ τ ∈ t.state.tags, τ.1 ∉ G.corrupt → ∀ m, τ.2.1.Opens m → ∃ s, Starts k w (k.host τ.1) s τ.2.1.task.parties m ∧
    ∀ S key K, τ.2.1.task = .batch S key K → ∃ z ∈ t.state.stored, z.2.1.rho = s.rho ∧ z.2.1.t = s.t ∧ z.2.1.keyNo = key.keyNo
theorem starts_keep {X : Tables} {n n' : ℕ} {hist hist' : List Point} {w w' : World (partyQ (G := G) pq) X}
    {t t' : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) (ht' : Tied k N fin out last X pq n' hist' w' t')
    (hgr : Grows' w w') {h : Party G} {s : Saved} {S : Finset (Party G)} {m : Bytes} (hs : Starts k w h s S m) :
    Starts k w' h s S m := by
  obtain ⟨newer, e, older, b, o, d, a, hlog, hh, hc, hm, hsh, hf, hS, hr, ⟨q, hq, e3, e5⟩, ha⟩ := hs
  obtain ⟨y, hy, ey⟩ := rec_held k N fin out last pq ht hr
  obtain ⟨newer', hlog'⟩ : ∃ newer', w'.log = newer' ++ e :: older := by
    rcases hgr.log with e' | ⟨en, e'⟩
    · exact ⟨newer, e'.trans hlog⟩
    · exact ⟨en :: newer, by rw [e', hlog]; rfl⟩
  refine ⟨newer', e, older, b, o, d, a, hlog', hh, hc, hm, hsh, hf, fun i => ?_, hgr.keyShare k hr, ⟨q, hq, e3, e5⟩, ha⟩
  refine (partiesOf_grows hgr.committees (committees_inj pq ht'.committees) d (fun q' hq' => ?_) i).trans (hS i)
  obtain rfl : q' = q := Option.some.inj ((Option.mem_def.1 hq').symm.trans (Option.mem_def.1 hq))
  exact ⟨y, hy, ey.trans e3⟩
theorem consent_step {X : Tables} {n n' : ℕ} {hist hist' : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (x : Move G) (u : Fin 3 → Sixty) (ht : Tied k N fin out last X pq n hist w t)
    (hg : SignTie k N fin out last pq X w t) (hc : ConsentTie k N fin out last pq X w t)
    (res : Move.Reply x × Beside k N fin out last × List Point) (hres : res ∈ ((fedQ k N fin out last).step X x u t).support)
    (e : (World.move k N (partyQ pq) X u x w).1 = res.1)
    (ht' : Tied k N fin out last X pq n' hist' (World.move k N (partyQ pq) X u x w).2 res.2.1) :
    ConsentTie k N fin out last pq X (World.move k N (partyQ pq) X u x w).2 res.2.1 := by
  have hgr := move_grows k N (partyQ pq) X u x w
  have hrecs := recs_step k N fin out last x u t res hres
  intro τ hτ hj m hop
  have head : τ.2.1.OpenHead := let ⟨c, hc, h1, _⟩ := hop; ⟨c, hc, h1⟩
  have old (hold : τ ∈ t.state.tags) : ∃ s, Starts k (World.move k N (partyQ pq) X u x w).2 (k.host τ.1) s τ.2.1.task.parties m ∧
      ∀ S (key : KeyInfo) K, τ.2.1.task = MoulinMajority.Task.batch S key K →
        ∃ z ∈ (Beside.state (k := k) (N := N) res.2.1).stored, z.2.1.rho = s.rho ∧ z.2.1.t = s.t ∧ z.2.1.keyNo = key.keyNo :=
    let ⟨s, st, hz⟩ := hc τ hold hj m hop
    ⟨s, starts_keep k N fin out last pq ht ht' hgr st, fun S key K eK => let ⟨z, z1, z2⟩ := hz S key K eK; ⟨z, hrecs z z1, z2⟩⟩
  by_cases hxw : ∃ h b o f c, x = .ask h (.openSigning b o) f c
  swap
  · obtain ⟨-, hopen⟩ := fed_open k last X N fin out x (fun h b o f c e => hxw ⟨h, b, o, f, c, e⟩) u t hg.clean res hres
    exact (hopen.1 τ hτ head).elim old False.elim
  obtain ⟨h, b, o, f, c, rfl⟩ := hxw
  by_cases hw : OnlineStarts k N t.st h b o
  swap
  · exact ((fed_open_unstarted k last X N fin out h b o f c u t hg.clean hw res hres).2.1 τ hτ head).elim old False.elim
  obtain ⟨-, hopen⟩ := fed_open_online k last X N fin out h b o f c u t hg.clean res hres
  rcases hopen.1 τ hτ head with hold | ⟨⟨r', y', hst⟩, p, rd, hp, hb1, hdead, hl, hwa⟩
  · exact old hold
  obtain ⟨p', rd', rid', ts, m', hp', -, -, -, hl', hdec', -, happ⟩ := hw
  obtain rfl : p' = p := Option.some.inj (hp'.symm.trans hp)
  obtain rfl : rd' = rd := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨l, e0, rid, tsb, hlk, hat, -, -, a, ha, hdd, hseat⟩ := hwa
  have hm : openingOf o = m := by
    obtain ⟨c0, hc0, -, hc2⟩ := hop
    rw [hdd] at hc0
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc0
    subst hc0
    exact hc2
  obtain rfl : m' = m := by rw [← hm]; simp [openingOf, hdec']
  obtain ⟨en, hlog, hh, hpr, hcall, hshown⟩ := move_started_log k N pq w u h (.openSigning b o) f c (e.trans hst)
  obtain ⟨q, hq⟩ : ∃ q, w.proc h = some q := by
    cases hwq : w.proc h with
    | none => exact absurd ((ht.procs h).1.1 hwq) (by simp [hp])
    | some q => exact ⟨q, rfl⟩
  have hR := ht.ready h q p' hq hp
  obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.1 (hR.2 b.2 rd' hdead hl)
  obtain ⟨rd2, hl2, -, -, ⟨H, keep, pool, hend, hHs, -, -, -, hpkey, -⟩, -⟩ := hR.1 b.2 rb hrb
  obtain rfl : rd2 = rd' := Option.some.inj (hl2.symm.trans hl)
  obtain ⟨l', e', a', hlk', -, -, hat', ha', ha's, -, hdgt, hkept, -⟩ := hend
  obtain rfl : l' = l := Option.some.inj (hlk'.symm.trans hlk)
  obtain rfl : e' = e0 := Sum.inr.inj (hat'.symm.trans hat)
  obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
  obtain ⟨⟨d0, hd0, hseats, a1, rec, hrec, e3, e5, z, hz, hzof⟩, -, -⟩ :=
    ht.readyPhases h p' b.2 rd2 hp hl l' e' a' pool hlk hat ha' (by simpa using hkept)
  obtain ⟨y0, hy0, -, hrho0, hT0⟩ := ht.ledger.shares h a1 rec hrec
  obtain rfl : y0 = z := Option.some.inj (hy0.symm.trans hz)
  obtain ⟨d1, hd1, hdec, huniq, hname, -⟩ := ht.ledger.readyRuns h p' hp b.2 rd2 hl
  obtain rfl : d0 = d1 := huniq d0 hd0
  have host : k.host τ.1 = h := by rw [hseat τ.1 rfl, ha's, hHs]; exact (ht.hosted h p' hp).2 b.2 rd2 hl
  have hb : (p'.number, b.2) = b := by rw [← hb1]
  rw [hb] at hd0 huniq
  obtain ⟨y, hy, ey⟩ := rec_held k N fin out last pq ht hrec
  refine ⟨rec, ⟨[], en, w.log, b, o, d0, a1, hlog, hh.trans host.symm, hcall, hm, ⟨r', y', hshown⟩, ?_, fun i => ?_,
    host ▸ hgr.keyShare k hrec, ⟨rd2.parts, hdec, e3, e5⟩, ?_⟩, fun S key K eK => ⟨y0, hrecs _ (List.mem_of_getElem? hy0), hrho0, hT0, ?_⟩⟩
  · rw [host, hpr]
    cases hf : (ledgerOf X w.log).runs.find? (fun x => x.1 = h ∧ x.2.1 = (w.started h).1 ∧ x.2.2.1 = b) with
    | none => exact absurd (List.find?_eq_none.1 hf _ hd0) (by simp)
    | some v =>
      have hv := List.find?_some hf
      simp only [decide_eq_true_eq] at hv
      have ev : v = (h, (w.started h).1, b, v.2.2.2) := Prod.ext hv.1 (Prod.ext hv.2.1 (Prod.ext hv.2.2 rfl))
      rw [ev, huniq v.2.2.2 (ev ▸ List.mem_of_find?_eq_some hf)]
  · refine (partiesOf_grows hgr.committees (committees_inj pq ht'.committees) d0 (fun q' hq' => ?_) i).trans
      ((hseats i).trans (by rw [hdd]))
    obtain rfl : q' = rd2.parts := Option.some.inj ((Option.mem_def.1 hq').symm.trans hdec)
    exact ⟨y, hy, ey.trans e3⟩
  · rw [host, hpr, e5, ← hname]
    exact ht.ledger.approved h p' hp _ _ happ
  · have e1 : a'.transcript.task = .batch S key K := by rw [hdd] at eK; exact eK
    rw [hzof, hpkey S key K (hdgt.symm.trans e1)]
end Refine.MoulinMajorityFull.Stock
