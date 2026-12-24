import SigningProofs.Authority
import LedgerRules.SafeDevice
import LedgerRules.GameFreeEnd
import LedgerRules.AuthorityQuorumRows
/-! The profile as the recursive design's authority instance: its evidence refines the box; the design's ledger and authority theorems follow. -/
set_option linter.unusedSectionVars false
namespace EitherOrderSigning
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} [DecidableEq W] (E : Env W) (G : Cls W) (P : Par)
def hdOf (b : Hd W) : Head W := ⟨b.m E.o P, b.As⟩
/-- the recursive design's device, run under the word au -/
def idA : LedgerRules.ChainCircuits.Auth := { box with au := fun _ sd => sd }
/-- a press: the recursive design's request and checks (chk: the payment protocol's), en, and the profile's fields -/
structure KP (E : Env W) where
  q : SReq W
  chk : W → SReq W → Bool
  en : Bool
  i : E.I
  (bd pid au kd : W)
  n : Nat
  theta : E.Z
  a : Nat
def KP.pz (y : KP E) : Pz E := let lo : U := .ofNat y.q.lo; let hi : U := .ofNat y.q.hi
  ⟨y.i, y.bd, hdOf E P y.q.hd, y.q.lo, y.q.hi, y.q.cells.map fun c => ⟨c.z, alOf E.o P c.z lo hi,
      (c.link E.o P y.au lo hi).rest (val E.o) P, c.blinds.map (owOf (val E.o) y.au), c.blinds⟩,
    y.en && y.q.tau.isNone && (sign E.o P idA y.chk y.au y.q).isSome, y.pid, y.au, y.kd, y.n, y.theta, y.a⟩
/-- presses, shut keys, accounts, Hc, and the witness that the proof system yields for each item -/
structure World (E : Env W) where
  hist : List (KP E)
  shut : List E.I
  accts : List (Acct W)
  ch : Ch E
  tab : W → Ev E
def World.run (w : World E) (b : Hd W) : Run E :=
  ⟨w.hist.map (·.pz E P), w.shut, w.accts, hdOf E P b, fun k => w.tab (itemS (val E.o) (b.spub E.o P k)), w.ch⟩
/-- what the box lets pass -/
def World.Sg (w : World E) (p : W × W) : Prop := ∀ a ∈ w.accts, a.au E G = p.1 →
  ∃ m lo hi, p.2 = msgOf (val E.o) P m (.ofNat lo) (.ofNat hi) ∧ ∀ b, (w.run E P b).Met E G a m lo hi
def swOf (l : LWit E) : SWit W U Bool := ⟨l.au, l.cur.al, l.cur.rest, l.cur.blinds, .ofNat l.lo, .ofNat l.hi, []⟩
/-- the box facts of a body, with the witnesses read from L -/
def World.box (w : World E) (b : Hd W) : List (ChainCircuits.Fact W × Wit W) :=
  (range b.As.length).map fun k => (.s (b.spub E.o P k), .s (swOf E ((w.run E P b).ev k).l))
def World.calls (w : World E) (b : Hd W) : List (Call W) := (w.run E P b).calls E G ++ (range b.As.length).map fun k =>
  (DomainTagNumber.msg, [b.m E.o P, (val E.o).n2 (.ofNat ((w.run E P b).ev k).l.lo) (.ofNat ((w.run E P b).ev k).l.hi)])
/-- The configuration (profile) used with the recursive design: every rule is on, the link reads the sighash (M = false), and a group has that design's number C of actions. -/
structure Prof (w : World E) : Prop where
  on : G.off = none'
  M : G.M = false
  C : G.C = P.C
  T : 0 < G.T
  enc : ∀ h h', E.enc h = E.enc h' → h = h'
  th : ∀ a ∈ w.accts, a.th < 2 ^ 64
/-- every item of b has a slot object that passes; its calls are listed and clean -/
structure Cov (w : World E) (D : List (Call W)) (b : Hd W) : Prop where
  ok : ∀ k < b.As.length, let f := itemS (val E.o) (b.spub E.o P k); S E G w.ch f f (w.tab f) = true
  calls : w.calls E G P b ⊆ D
  nk : NK ((w.run E P b).kcalls E G)

variable {E G P} {w : World E} {D : List (Call W)} {Hs : Hist} {N : Slot E.o P Hs} (pf : Prof E G P w)
include pf
theorem f_item (b : Hd W) (k) : (hdOf E P b).f E G k = itemS (val E.o) (b.spub E.o P k) ∧
    (hdOf E P b).g E G k = itemS (val E.o) (b.spub E.o P k) := by
  simp only [Head.g, gOf, Head.f, Head.fC, dsC, u_on pf.on, pf.M, Bool.false_eq_true, ite_false, and_self]; rfl
/-- the recursive design's account word is the profile's -/
theorem au_quo (p : Quo W) : Acct.au E G ⟨p.t.toNat, p.lv E.o, p.hv⟩ = p.au E.o G.d (.ofNat G.alg) := by
  simp only [Acct.au, Acct.auC, auC, u_on pf.on, UInt64.ofNat_toNat, Quo.au, root_eq]; rfl
variable (c : Cx E.o P D)
include c
/-- REFINEMENT: all evidence of a body gives each cell's box, or a win of gameT -/
theorem refines {b} (cv : Cov E G P w D b) : (w.run E P b).Forged E G ∨
    ∀ y ∈ w.box E P b, True1 E.o P Hs box (w.Sg E G P) y ∧ witC N.sc y ⊆ D := by
  obtain ⟨s1, s2⟩ := append_subset.1 cv.calls
  have nc : NC E.o.H (z E) ((w.run E P b).calls E G ++ []) := c.nc.mono (by simpa using s1)
  have acc : (w.run E P b).Accept E G := fun j l => by
    show S E G w.ch ((hdOf E P b).f E G j) ((hdOf E P b).g E G j) _ = true
    rw [(f_item pf b j).1, (f_item pf b j).2]; exact cv.ok j l
  have len : (w.run E P b).c E ≤ 2 ^ 16 := Nat.le_of_not_lt fun l => by
    have h := ((S_iff pf.on).1 (acc _ l)).2.1
    have := h.num.1
    have := (ds_inj pf.on c.num nc ((Run.subs _ G []).1 _ l).1 (LWit.sub ((Run.subs _ G []).1 _ l).2).1 h.item (by omega) (by omega)).2.2.2
    omega
  refine (refine W E G _ [] pf.on ⟨c.num, pf.enc, ⟨pf.C ▸ c.ok.C.1, pf.T⟩, ⟨by omega, pf.th⟩, nc, cv.nk⟩ acc).imp_right fun r y m => ?_
  obtain ⟨k, mk, rfl⟩ := mem_map.1 m
  have l := mem_range.1 mk
  obtain ⟨a1, a2, a3, _, a5, a6, a7, a8⟩ := r k l
  have s3 := Open.sub (LWit.sub (D := D) fun _ m => s1 (by simpa using ((Run.subs (w.run E P b) G []).1 k l).2 m)).2.2.2.1
  have s4 := s2 (mem_map_of_mem mk)
  generalize ((w.run E P b).ev k).l = v at *
  have os : v.cur.blinds.map (owOf (val E.o) v.au) = v.cur.os := a2.symm
  have rk : rkOf (val E.o) P v.cur.al v.cur.os = hs E v.cur.rkC := by
    simp [rkOf, funext (Safe.u_on (o := E.o) c.ok.on .i_rk_o), hs, Open.rkC]
  refine ⟨⟨?_, fun x s e e' a ma q => ?_⟩, ?_⟩
  · have : v.cur.blinds.length = P.C := by rw [← pf.C, ← a3, ← os, length_map]
    simp only [ChainCircuits.R, swOf, this, box, ChainCircuits.S, Par.ok, Chk.ok, os, rk, Hd.spub, c.ok.on]
    simp [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    exact ⟨a1, by omega, by omega⟩
  · cases e; cases e'; exact ⟨_, _, _, rfl, fun _ => a8 a ma q⟩
  · simp only [witC, callsS, swOf, os, rk, cons_append, nil_append, cons_subset]
    exact ⟨s3.1, s3.2.1, s4, fun _ m => let ⟨b, p, e⟩ := mem_map.1 m; e ▸ s3.2.2.2 b p⟩
/-- the recursive design's ledger premise (supply, one spend, and the rest of its chain, authority and device theorems) holds under the profile, unless some body of the chain is forged -/
theorem ledger {ch s} {X : List (ChainCircuits.Fact W × Wit W)} (h : Chain E.o P Hs ch s) (u : OneUse ch) (cD : chainC N.sc ch ⊆ D)
    (t : ∀ y ∈ X, (∃ x, y.1 = .v x) ∧ (ChainCircuits.R E.o P Hs box y.1 y.2).isSome ∧ witC N.sc y ⊆ D)
    (cV : ∀ b ∈ ch, ∀ y ∈ b.flatten, ∀ k < y.1.As.length, .v (y.1.vpub E.o P y.2.2 k) ∈ X.map (·.1))
    (cS : ∀ b ∈ ch, ∀ y ∈ b.flatten, Cov E G P w D y.1.toHd) :
    (∃ b ∈ ch, ∃ y ∈ b.flatten, (w.run E P y.1.toHd).Forged E G) ∨ WitChain box N (w.Sg E G P) D ch := (em _).imp_right fun nf =>
  wit_of_tab (X := X ++ ch.flatMap (·.flatten.flatMap fun y => w.box E P y.1.toHd)) c h u cD (fun y m => by
    rcases mem_append.1 m with m | m
    · obtain ⟨⟨x, e⟩, a, b⟩ := t y m
      exact ⟨⟨a, fun _ _ q => by rw [e] at q; cases q⟩, b⟩
    · obtain ⟨b, mb, m⟩ := mem_flatMap.1 m; obtain ⟨v, mv, m⟩ := mem_flatMap.1 m
      exact (refines pf c (cS b mb v mv)).resolve_left (fun f => nf ⟨b, mb, v, mv, f⟩) y m) fun b mb y my f mf => by
    obtain ⟨k, mk, mf⟩ := mem_flatMap.1 mf
    simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at mf
    rw [map_append, mem_append]
    rcases mf with rfl | rfl
    · exact .inl (cV b mb y my k (mem_range.1 mk))
    · exact .inr (mem_map.2 ⟨_, mem_flatMap.2 ⟨b, mb, mem_flatMap.2 ⟨y, my, mem_map_of_mem mk⟩⟩, rfl⟩)
/-- AUTHORITY, end to end on witnesses: a spend of a note on an enrolled account was shown, with its whole range, to
    max(1, th) - (bad places) distinct shut keys of the list, each of which was pressed on this body. -/
theorem authority {v : WB W} (h : BOk box N (w.Sg E G P) D v) {s} {K : PK W} (m : s ∈ v.sps E.o P) (kc : Safe.keyC E.o K ⊆ D)
    (pk : (s.note E.o P).pk = K.pk E.o P) {a} (ma : a ∈ w.accts) (au : a.au E G = K.au)
    (inj : ∀ p p', a.ks.getD p (z E) = a.ks.getD p' (z E) → a.ks.getD p (z E) = z E ∨ p = p')
    (s1 : (w.run E P v.b.toHd).calls E G ⊆ D) (dv : ∀ y ∈ w.hist, devC N.sc y.au y.q ⊆ D) :
    ∃ is : List E.I, is.Nodup ∧ max 1 a.th ≤ is.length + ((range (2 ^ G.d)).filter fun p =>
        (w.run E P v.b.toHd).bad E G (a.ks.getD p (z E))).length ∧
      ∀ i ∈ is, i ∈ w.shut ∧ pw E G i ∈ a.ks ∧ ∃ y ∈ w.hist, y.i = i ∧ y.en = true ∧ y.au = K.au ∧ y.q.hd = v.b.toHd ∧
        s.note E.o P ∈ y.q.acts true ∧ Shown E.o P v y.q := by
  obtain ⟨msg, sg, dev⟩ := c.authority h m kc pk
  obtain ⟨m', lo, hi, rfl, met⟩ := sg a ma au
  obtain ⟨ys, nd, cnt, f⟩ := honest W E G _ a m' lo hi (fun i mi => c.nc.ne (s1 (by
    simpa using ((Run.subs _ G []).2.2.2 i mi).2 (.head _)))) inj (met v.b.toHd)
  refine ⟨_, nd, by rwa [length_map], fun i mi => ?_⟩
  obtain ⟨_, my, rfl⟩ := mem_map.1 mi
  obtain ⟨mh', sh, ks, lg, e⟩ := f _ my
  obtain ⟨y, mh, rfl⟩ := mem_map.1 mh'
  have mo := ((logged_iff pf.on).1 lg).more
  simp only [KP.pz, Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_exists] at mo
  obtain ⟨⟨en, tau⟩, ⟨Dp, ss⟩, sn⟩ := mo
  simp only [Pz.log, KP.pz, hdOf, length_map, Prod.mk.injEq] at e
  obtain ⟨_, b, d⟩ := dev _ _ _ (c.sign sn (dv y mh)).2.2 tau (by rw [SReq.msg, SReq.hi, e.2.2.2, e.2.2.1, e.2.1])
  exact ⟨sh, ks, y, mh, rfl, en, e.1.trans au, b, d⟩
omit c in
/-- the profile's device rules add nothing to the recursive design's device but en, a non-empty range and no tau -/
theorem logged_core (ok : P.Ok) (y : KP E) : (y.pz E P).logged E G = true ↔
    y.en = true ∧ y.q.tau = none ∧ y.q.cells ≠ [] ∧ (sign E.o P idA y.chk y.au y.q).isSome = true := by
  rw [logged_iff pf.on]
  constructor
  · rintro ⟨_, b, _, d, e, _⟩
    simp only [KP.pz, Bool.and_eq_true, Option.isNone_iff_eq_none] at b e
    exact ⟨b.1.1, b.1.2, fun n => by simp [n] at e, b.2⟩
  · rintro ⟨a, b, d, e⟩
    have e' := e
    simp only [sign, SReq.cks, ok.on, all_cons, Bool.false_or, Bool.and_eq_true, b, Option.getD_none, all_eq_true, beq_iff_eq,
      Option.isSome_ite, Hd.short, decide_eq_true_eq] at e'
    have cl : ∀ k x, y.q.cells[k]? = some x → _ := fun k x h => e'.1 (x, k) (mem_zipIdx_iff_getElem?.2 h)
    have ln := length_pos_iff.2 d
    have := (List.getElem?_eq_some_iff.1 (cl (y.q.cells.length - 1) _ (getElem?_eq_getElem (by omega)))).1
    refine ⟨⟨by simp only [KP.pz, SReq.hi]; omega, by simp [KP.pz, SReq.hi]⟩, by simp [KP.pz, a, b, e], fun k x h => ?_, ?_⟩
    · simp only [KP.pz, getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨x, h, rfl⟩ := h
      refine ⟨(cl k x h).trans ?_, by simp [alOf, alC, hs, u_on pf.on, Safe.u_on ok.on, KP.pz]⟩
      simp [ChainCircuits.Link.cell, cellOf, Cell.link, rkOf, funext (Safe.u_on (o := E.o) ok.on .i_rk_o), Open.word, Open.aC, Open.rkC, hs, idA, Function.comp_def]
    · cases q : y.q.cells with
      | nil => exact (d q).elim
      | cons x r => exact ⟨_, by simp only [KP.pz, q]; rfl, rfl⟩
end EitherOrderSigning
#print axioms EitherOrderSigning.refines
#print axioms EitherOrderSigning.ledger
#print axioms EitherOrderSigning.authority
#print axioms EitherOrderSigning.logged_core
#print axioms EitherOrderSigning.au_quo
