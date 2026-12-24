import SigningProofs.AuthorityProofs
import SigningProofs.RecursiveAuthority
/-! The authority object as the recursive design's authority instance: items L_j and R_j = (kw_j, f_j) refine the box S; the recursive design's ledger and authority theorems follow. -/
set_option linter.unusedSectionVars false
namespace EitherOrderSigning.FreeLink
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} [DecidableEq W] (E : Env W) (G : Cls W) (P : Par)
/-- an answered row: the recursive design's request, the cell j it names, the words that are hashed to au -/
structure KPEither (E : Env W) where
  y : KP E
  j : Nat
  aw : List W
/-- tabL, tabR: the witness that the back end yields for an item L_j, and for an entry (kw, f) of R's list -/
structure World (E : Env W) where
  hist : List (KPEither E)
  shut : List E.I
  accts : List (Acc W)
  ch : Ch E
  kt : List W → W
  tabL : W → Lw E
  tabR : W × W → Rw E
def World.run (w : World E) (b : Hd W) (kw : Nat → W) : RunEither E :=
  ⟨w.hist.map fun p => ⟨p.y.pz E P, p.j, false, p.aw⟩, w.shut, w.accts, hdOf E P b, kw,
    fun k => w.tabL (E.o.H TermJoins.DL [b.As.getD k (zero E.o), kw k, (val E.o).n (.ofNat k), b.prev E.o k]),
    fun k => w.tabR (kw k, itemS (val E.o) (b.spub E.o P k)), w.ch, w.kt⟩
def World.Sg (w : World E) (p : W × W) : Prop := ∀ a ∈ w.accts, a.au E G [] = p.1 →
  ∃ m lo hi, p.2 = msgOf (val E.o) P m (.ofNat lo) (.ofNat hi) ∧ ∀ b kw, (w.run E P b kw).Met E G [] a m lo hi
def swOf (l : Lw E) : SWit W U Bool := ⟨side E l.ax (l.au E G []), l.cur.al, l.cur.rest, l.cur.blinds, .ofNat l.lo, .ofNat l.hi, []⟩
def World.box (w : World E) (b : Hd W) (kw : Nat → W) : List (ChainCircuits.Fact W × Wit W) :=
  (range b.As.length).map fun k => (.s (b.spub E.o P k), .s (swOf E G ((w.run E P b kw).l k)))
structure Prof (w : World E) : Prop where
  on : G.off = none' ∧ G.M = false
  C : G.C = P.C ∧ 0 < G.T
  enc : ∀ h h', E.enc h = E.enc h' → h = h'
  th : ∀ a ∈ w.accts, a.th < 2 ^ 64 ∧ a.sp < 2 ^ 64
/-- the body's L and R items are covered under its words kw; calls are listed and clean -/
structure Cov (w : World E) (D : List (Call W)) (b : Hd W) (kw : Nat → W) : Prop where
  len : b.As.length ≤ 2 ^ 16
  ok : (w.run E P b kw).Accept E G []
  calls : (w.run E P b kw).calls E G [] ⊆ D
  msg : ∀ k < b.As.length, (DomainTagNumber.msg, [b.m E.o P, (val E.o).n2 (.ofNat ((w.run E P b kw).l k).lo) (.ofNat ((w.run E P b kw).l k).hi)]) ∈ D
  nk : NK ((w.run E P b kw).kcalls E G)
  kt : let x := w.run E P b kw; ∀ j < b.As.length, let a := (x.r j).ks; let c := (x.l j).kds E G; w.kt a = w.kt c → a = c
variable {E G P} {w : World E} {D : List (Call W)} {Hs : Hist} {N : Slot E.o P Hs} (pf : Prof E G P w)
include pf
/-- mu reads the recursive design's S item; L is looked up by its own item; an unsplit account's word is the recursive design's -/
theorem items (b : Hd W) (kw k) : (w.run E P b kw).b.f E G k = itemS (val E.o) (b.spub E.o P k) ∧
    (w.run E P b kw).l k = w.tabL (hs E ((w.run E P b kw).itC E [] k)) ∧
    ∀ (p : Quo W) ops, Acc.au E G [] ⟨p.t.toNat, 0, p.lv E.o, p.hv, ops⟩ = p.au E.o G.d (.ofNat G.alg) :=
  ⟨by simp only [Head.f, Head.fC, dsC, u_on pf.on.1, pf.on.2, Bool.false_eq_true, ite_false]; rfl, rfl, fun p _ => by
    simp only [Acc.au, Acc.auC, auEither, UInt64.ofNat_toNat, Quo.au, root_eq]; rfl⟩
variable (c : Cx E.o P D)
include c
theorem refines_run {b} (kw l' r' kt) : let x : RunEither E := { w.run E P b kw with l := l', r := r', kt := kt }
    b.As.length ≤ 2 ^ 16 → x.Accept E G [] → x.calls E G [] ⊆ D →
    (∀ k < b.As.length, (DomainTagNumber.msg, [b.m E.o P, (val E.o).n2 (.ofNat (x.l k).lo) (.ofNat (x.l k).hi)]) ∈ D) → NK (x.kcalls E G) →
    (∀ j < b.As.length, let a := (x.r j).ks; let c := (x.l j).kds E G; kt a = kt c → a = c) → x.Forged E G [] ∨
    ∀ k < b.As.length, let u := (.s (b.spub E.o P k), .s (swOf E G (x.l k))); True1 E.o P Hs box (w.Sg E G P) u ∧ witC N.sc u ⊆ D := by
  intro x ln ok cs msg nk kt
  have s1 : x.calls E G [] ++ [] ⊆ D := by simpa using cs
  have cl : x.Clean E G [] [] [] := ⟨pf.on, c.num, pf.enc, ⟨pf.C.1 ▸ c.ok.C.1, pf.C.2⟩,
    ⟨show b.As.length ≤ _ by omega, pf.th⟩, c.nc.mono s1, by simpa using nk, kt⟩
  refine (refineOwn W E G _ _ _ cl ok).imp_right fun r k l => ?_
  obtain ⟨a1, a2, _, a5, a6, a8⟩ := r k l
  have h := cok cl ok l
  obtain ⟨_, _, _, a7, s⟩ := h.own.mono s1
  have a3 := h.len; have s4 := msg k l
  simp only [Lw.own, cons_subset] at s a7
  have s3 := Open.sub s.2.2
  generalize x.l k = v at *
  have os : v.cur.blinds.map (owOf (val E.o) (side E v.ax (v.au E G []))) = v.cur.os := a2.symm
  have rk : rkOf (val E.o) P v.cur.al v.cur.os = hs E v.cur.rkC := by
    simp [rkOf, funext (Safe.u_on (o := E.o) c.ok.on .i_rk_o), hs, Open.rkC]
  refine ⟨⟨?_, fun x s' e e' a ma q => ?_⟩, ?_⟩
  · have : v.cur.blinds.length = P.C := by rw [← pf.C.1, ← a3, ← os, length_map]
    simp only [ChainCircuits.R, swOf, this, box, ChainCircuits.S, Par.ok, Chk.ok, os, rk, Hd.spub, c.ok.on]
    simp [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    exact ⟨a1, by omega, by omega⟩
  · cases e; cases e'
    obtain ⟨q1, q2⟩ := side_inj (E := E) c.nc (b := false) (cs (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨a, ma, .head _⟩)))) s.1
      nofun (fun _ => s.2.1) q
    have := a8 a ma q1
    rw [← q2] at this; exact ⟨_, _, _, rfl, fun _ _ => this⟩
  · simp only [witC, callsS, swOf, os, rk, cons_append, nil_append, cons_subset]
    exact ⟨s3.1, s3.2.1, s4, fun _ m => let ⟨b, p, e⟩ := mem_map.1 m; e ▸ s3.2.2.2 b p⟩
theorem refinesCover {b kw} (cv : Cov E G P w D b kw) : (w.run E P b kw).Forged E G [] ∨
    ∀ y ∈ w.box E G P b kw, True1 E.o P Hs box (w.Sg E G P) y ∧ witC N.sc y ⊆ D :=
  (refines_run pf c kw _ _ _ cv.len cv.ok cv.calls cv.msg cv.nk cv.kt).imp_right fun r _ m =>
    let ⟨k, mk, e⟩ := mem_map.1 m; e ▸ r k (mem_range.1 mk)
/-- the recursive design's ledger premise under the authority object; kw y = the words that body y keeps -/
theorem ledgerEither {ch s} {X : List (ChainCircuits.Fact W × Wit W)} (kw : Body W → Nat → W) (h : Chain E.o P Hs ch s) (u : OneUse ch) (cD : chainC N.sc ch ⊆ D)
    (t : ∀ y ∈ X, (∃ x, y.1 = .v x) ∧ (ChainCircuits.R E.o P Hs box y.1 y.2).isSome ∧ witC N.sc y ⊆ D)
    (cV : ∀ b ∈ ch, ∀ y ∈ b.flatten, ∀ k < y.1.As.length, .v (y.1.vpub E.o P y.2.2 k) ∈ X.map (·.1))
    (cS : ∀ b ∈ ch, ∀ y ∈ b.flatten, Cov E G P w D y.1.toHd (kw y.1)) :
    (∃ b ∈ ch, ∃ y ∈ b.flatten, (w.run E P y.1.toHd (kw y.1)).Forged E G []) ∨ WitChain box N (w.Sg E G P) D ch := (em _).imp_right fun nf =>
  wit_of_tab (X := X ++ ch.flatMap (·.flatten.flatMap fun y => w.box E G P y.1.toHd (kw y.1))) c h u cD (fun y m => by
    rcases mem_append.1 m with m | m
    · obtain ⟨⟨x, e⟩, a, b⟩ := t y m
      exact ⟨⟨a, fun _ _ q => by rw [e] at q; cases q⟩, b⟩
    · obtain ⟨b, mb, m⟩ := mem_flatMap.1 m; obtain ⟨v, mv, m⟩ := mem_flatMap.1 m
      exact (refinesCover pf c (cS b mb v mv)).resolve_left (fun f => nf ⟨b, mb, v, mv, f⟩) y m) fun b mb y my f mf => by
    obtain ⟨k, mk, mf⟩ := mem_flatMap.1 mf
    simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at mf
    rw [map_append, mem_append]
    rcases mf with rfl | rfl
    · exact .inl (cV b mb y my k (mem_range.1 mk))
    · exact .inr (mem_map.2 ⟨_, mem_flatMap.2 ⟨b, mb, mem_flatMap.2 ⟨y, my, mem_map_of_mem mk⟩⟩, rfl⟩)
omit pf in
/-- AUTHORITY: a spend on an enrolled account has tw places (clauses), each bad or holding a shut key that was pressed on this body,
    shown the note and the whole range -/
theorem authorityEither {v : WB W} (h : BOk box N (w.Sg E G P) D v) {s} {K : PK W} (m : s ∈ v.sps E.o P) (kc : Safe.keyC E.o K ⊆ D)
    (pk : (s.note E.o P).pk = K.pk E.o P) {a} (ma : a ∈ w.accts) (au : a.au E G [] = K.au) (dv : ∀ y ∈ w.hist, devC N.sc y.y.au y.y.q ⊆ D) (kw) :
    ∃ ps : List Nat, ps.Nodup ∧ twOf a.th a.sp ≤ ps.length ∧ ∀ p ∈ ps, (w.run E P v.b.toHd kw).bad E G a (a.ks.getD p (z E)) ∨
      ∃ q ∈ a.ops, pwOf E q.1 q.2 = a.ks.getD p (z E) ∧ ∃ y ∈ w.hist, y.y.i ∈ w.shut ∧ ak E G y.y.i = q.1 ∧ y.y.en = true ∧
        y.y.au = K.au ∧ y.y.q.hd = v.b.toHd ∧ s.note E.o P ∈ y.y.q.acts true ∧ Shown E.o P v y.y.q := by
  obtain ⟨msg, sg, dev⟩ := c.authority h m kc pk
  obtain ⟨m', lo, hi, rfl, met⟩ := sg a ma au
  refine ⟨_, nodup_range.filter _, met v.b.toHd kw, fun p mp => (Bool.or_eq_true .. ▸ (mem_filter.1 mp).2 : _ ∨ _).imp_right fun g => ?_⟩
  simp only [RunEither.pressed, any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at g
  obtain ⟨q, mq, pe, _, my, ⟨⟨sh, ke⟩, lg⟩, e⟩ := g
  obtain ⟨y, mh, rfl⟩ := mem_map.1 my
  simp only [RowPress.logged, okEither, not_mem_nil, decide_false, Bool.false_or, all_cons, KP.pz, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Option.isSome_iff_exists] at lg
  obtain ⟨⟨⟨_, ⟨en, tau⟩, ⟨Dp, ss⟩, sn⟩, _⟩, _⟩ := lg
  simp only [Pz.log, KP.pz, hdOf, length_map, Prod.mk.injEq] at e
  obtain ⟨_, b, d⟩ := dev _ _ _ (c.sign sn (dv y mh)).2.2 tau (by rw [SReq.msg, SReq.hi, e.2.2.2, e.2.2.1, e.2.1])
  exact ⟨q, mq, pe, y, mh, sh, ke, en, e.1.trans au, b, d⟩
end EitherOrderSigning.FreeLink
#print axioms EitherOrderSigning.FreeLink.items
#print axioms EitherOrderSigning.FreeLink.refinesCover
#print axioms EitherOrderSigning.FreeLink.ledgerEither
#print axioms EitherOrderSigning.FreeLink.authorityEither
