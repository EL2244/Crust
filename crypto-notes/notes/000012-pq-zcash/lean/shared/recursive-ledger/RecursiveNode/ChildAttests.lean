import RecursiveNode.ConstantPremises
import ServiceChild.FinderPasses
import ServiceChild.ClosedServiceTest
import ServiceChild.ChildRowsPass
/-! hs and hv with what their child attests; the premise Wd of the ends. D = the ledger's calls and pay's rows; C = D and the cache's calls. -/
set_option autoImplicit false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.FrameRows List
variable (c : Cfg) (h : c.ts = 1) (D C : Cs W4)
def CkS (R : Rel Ck) (x : Ob) (p : Prog) (L : Lay) : Prop := ∃ j gh m g, c.checkSv R x.1.b x.1.cap j p L gh m g = true
/-- the calls that count: the keyed step only on chains from KA0 -/
noncomputable abbrev rtS : Cs W4 := rt (c.IQ h).x.o ChildRows.KA0 C
def BtL (x : Ob) : Prop := FrameRows.Fill x ∧ ∃ (sv : Bool) (p : Prog) (L : Lay), (if sv then c.CkS else c.CkQ) (hR sv) x p L ∧ let u := wit L decW x.2
  Bot x (c.IQ h).x C c.P c.Eb sv ((p.port.map (·.2)).take 4) u ∧ CachedHistory.Kid (c.IQ h).x.o c.P true 13 (c.rtS h C) (u.w 0) ((range 8).map (frow u)) sv
/-- the branch runs c's files; bd starts where the service does -/
structure Fits (net : UInt64) (chid : W4) (P : LedgerRules.ChainCircuits.Par) (v : Dial) : Prop where
  fit : c.nt = net ∧ c.chid = chid ∧ c.P = P ∧ c.two = 0 ∧ 13 = v.d ∧ 8 = v.m
  ka : c.Eb 9 = ChildRows.KA0
  sub : D ⊆ C
/-- and no collision among the calls that count, tag 1044 read as the keyed step -/
structure Wd (net : UInt64) (chid : W4) (P : LedgerRules.ChainCircuits.Par) (v : Dial) : Prop extends Fits c D C net chid P v where
  nc : NC (c.IQ h).x.o.H (zero (c.IQ h).o) (c.rtS h C)
/-- the finder, run on the calls that count, outputs two calls with one value or a preimage of 0 (two keyed steps: CachedHistory.rt_coll) -/
def Found : Prop := let x := (c.IQ h).x.o; ∃ b, find x.H (zero x) (rtc x (·.a) ChildRows.KA0 C) = some b ∧ b.Valid x.H (zero x)
variable {c h D C}
theorem nc_of {H z} {X : Cs W4} (n : ¬ ∃ b, find H z X = some b ∧ b.Valid H z) : NC H z X := find_none.1 (Option.eq_none_iff_forall_ne_some.2 fun b e => n ⟨b, e, find_valid e⟩)
theorem Fits.wd {net chid P v} (f : Fits c D C net chid P v) (n : ¬ c.Found h C) : Wd c h D C net chid P v :=
  ⟨f, by have := nc_of n; rwa [rtc_eq (o := (c.IQ h).x.o) fun w => congrArg (·.a) (n2_quad c.nt c.chid c.chid QuadByteHash.p12 w 0)] at this⟩
attribute [local irreducible] ServiceTables.text ServiceTables.checkAsk ServiceTables.okAll ServicePolyTest.omOk Rel.checkCL
theorem cwQuad (k) : CachedHistory.cw (val (c.IQ h).x.o) c.Eb k = c.Eb k := by rw [CachedHistory.cw]; generalize c.Eb k = w; exact ((c.IQ h).real.num (encW w)).trans ((c.IQ h).real.de w)
theorem shows_x {I : Inst} {x p L Gs j gs} (s : FrameRows.Fill x) (a : (hR false).checkCL I.cv Gs x.1.b x.1.cap j false p L gs = true) : Shows x ((p.port.map (·.2)).take 4) ((hR false).out (val I.x.o) (wit L decW x.2)) := (s.leaf (h_nat false) a).2
variable {net chid P v} (w : Wd c h D C net chid P v)
include w
theorem Wd.bt (hP : c.P.Ok) (x) (b : c.BtL h C x) : FrameRows.Fill x ∧ ∀ ns, Frm x ns → x.Keeps (CachedHistory.Der (c.IQ h).x.o c.P true 13 5 (c.rtS h C)) := by
  obtain ⟨s, sv, p, L, k, b, u⟩ := b
  refine ⟨s, fun _ r => (bot_rt b).keeps s (freeQuad ..) r (empQuad c h) hP w.nc ?_ u⟩
  cases sv
  · obtain ⟨-, -, -, _, _, _, k⟩ := CkQ.cut w.fit.2.2.2.1 k; exact shows_x s k
  · obtain ⟨_, _, _, _, k⟩ := k; simp only [checkSv, Bool.and_eq_true] at k; exact (s.leaf (I := (c.IQ h).x) (h_nat true) k.1.1.1.1).2
theorem Wd.real : RealOn (opsQuadK net chid chid QuadByteHash.p12) realC c.cv decW encW := by obtain ⟨rfl, rfl, -⟩ := w.fit; exact (c.IQ h).real
theorem Wd.stamp {sg lk rr a vs as m} {ob cl : List O2} : let o := opsQuadK net chid chid QuadByteHash.p12; Ctx o P v.d v.m 5 D vs as → (∀ y ∈ ob, c.Obj h C (c.PayL h D) sg lk rr a cl y) → (∀ y ∈ cl, c.CObj h C c.Eb (c.BtL h C) y) → Links (cl.map (·.1)) →
    liftC o (lifts ((ob.flatMap (·.2.2)).flatMap (·.base))) ⊆ D → ¬ LostHeader kA m (ob ++ cl) →
    (∀ cv re, ∀ y ∈ ob, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ P (outQuad P true v.d v.m) sg lk rr a 1 kA y) ∧ TwoLoose o P v.d v.m 5 D vs as ((ob.flatMap (·.2.2)).flatMap (·.base)) := by
  obtain ⟨rfl, rfl, rfl, t, d, e⟩ := w.fit; rw [← d, ← e]
  exact fun x g k l f n => have y := (x.mono w.sub).rt
    (Cfg.stamp t x.1 w.nc (empQuad c h) (w.bt x.1) y (fun _ m => y.2.2.2.1 (files_px (o := (c.IQ h).o) _ _ _ ▸ m)) (fun y m => (g y m).rt) (fun y m => (k y m).rt ((cwQuad 9).trans w.ka)) l f n).imp_left fun z _ _ => z
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.Wd.stamp
