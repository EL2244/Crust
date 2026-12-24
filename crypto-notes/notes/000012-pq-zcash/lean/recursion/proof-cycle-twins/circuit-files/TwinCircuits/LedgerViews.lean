import TwinCircuits.TreeIsDerivation
import TwinCircuits.RegistryEnds
/-! The views: children's tables, the root of a stamp; the row and the test of one row of the recursive design. No probability is involved. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace RecursiveGate.Gt
open TowerField LedgerRules.ChainCircuits CompiledCircuits DerivationTables List TwinCircuits.FileTests RecursiveVerifier Ck RecursiveVerifier.ProductDecider
variable [DerivationTables.Shp] (c : CompiledCircuits.Cfg) (z : Fs) (sv : AdQ) (x : Hx) (G : Cfg.Lg)
/-- the advice on the views -/
def vw (y b : ℕ → ByteArray) (xb : ℕ → ℕ → Bool) : Fs := { z with b := fun i => if wide i then y i else b i, d := { z.d with xb } }
/-- the children's statement words are not moved -/
def stays : Bool := x.H.all fun i => (range 55).all fun j => let y := (x.a i).hm.c (193 + j); x.μ i y = y ∧ y % 256 ≠ 167 ∧ spCols y = false
/-- T is decoded from the logged run of the child that w shows -/
def DecT (i : ℕ) (w : Asg) (T : ℕ → ℕ → UInt64) : Prop := i ∈ x.H → (if x.sv i then c.DecSK else c.DecK) G (clr (x.μ i) (x.n i) w ∘ (x.a i).hm.c) T
variable {c z sv x G} {g : Gt} {kg : Bool} {O : WholeMessageStep.Wi → TowerProofs.ChildLayoutSteps.Cell} {D : Finset (WholeMessageStep.Wi × TowerProofs.ChildLayoutSteps.Cell)}
attribute [local irreducible] sliceOk restOk isTwin histOk auxOk auxOk2 cOkF shOf glueC okT twinOf TwinCircuits.FileTests.clr tableC in
theorem thruM (t : g.closedH kg c x = true) {y} (f : g.Fine kg O (g.ExM x G) D y) (m : y.id ∈ x.H) : MaskedVerifierText.Tb (MaskedVerifierText.Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ G))) (tableC (x.b y.id)) (g.cap y.id) (clr (x.μ y.id) (x.n y.id) (g.tab D y)) := by
  have sl := all_eq_true.1 (Bool.and_eq_true_iff.1 t).1 _ m; obtain ⟨⟨t, k⟩, -⟩ := spH t; have p := f.2.2.1.2 m; have r := Classical.epsilon_spec f.1.2.exists
  simp only [twinOfH, hisOk, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at k; obtain ⟨⟨⟨j, ⟨⟨u, l⟩, k⟩, ⟨a1, d⟩, -⟩, -⟩, -, rs⟩ := k.2 _ m
  rw [← show g.tab D y = _ from if_neg (by simp [u])] at r; obtain ⟨_, _, -, e, r, -⟩ := r; rw [e] at r; clear f; generalize y.id = i at *
  obtain ⟨o, n, -⟩ := spT t; obtain ⟨s, q, rfl, e⟩ := rowT t j; obtain ⟨-, z, -⟩ := okB_id (okR_b o) q; obtain ⟨-, -, -, M, y, -, v, -⟩ := okR_root o q (e ▸ u)
  have z1 : g.cap s.id + (g.R.s s.id).zb ≤ 2 ^ (g.R.s s.id).nb := by rw [cap, e, ← z.2.2.2] at l ⊢; exact (Nat.sub_add_cancel (Nat.sub_pos_iff_lt.1 l).le).trans_le z.2.2.1
  rw [e, ← z.2.2.2, ← show (g.R.s s.id).nb = s.e[0]! by rw [Rg.s, show g.R.sh s.id = _ from y]; exact congrArg (·.nb) v] at k
  exact (only n.1 ⟨cOkF_ok k, ((okR_ok o).2.2 _ j).2.2.1⟩ a1 d ⟨l, z1⟩ rs sl (by rw [Rg.kl, show g.R.sh s.id = _ from y] at r; exact r) p).imp_right (.imp_right tableC_holds)
attribute [local irreducible] ServiceTables.text ServiceTables.checkAsk HiddenChild.text HiddenChild.checkAsk ServiceTables.Got HiddenChild.Got HiddenChild.okAll ServiceTables.okAll CompiledPolyTest.omOk ServicePolyTest.omOk Rel.checkCL glueC tableC closedH DerivationTables.fix Fine tab MaskedVerifierText.Tb in
theorem kid {y b xb} (t : g.closedH kg c (hxH c z sv x) = true) (k : stays (hxH c z sv x) = true) (a : Cfg.AllK c.chid G) (s : Cfg.AllSK c.chid G) (r) {n} (f : g.Fine kg O (g.ExM (hxH c z sv x) G) D n) :
    ∃ T, DecT c (hxH c z sv x) G n.id (g.tab D n) T ∧ His c (vw z y b xb) sv n.id (DerivationTables.fix r (g.tab D n)) T := by
  by_cases m : n.id ∈ (hxH c z sv x).H; swap; · exact ⟨default, (absurd · m), fun e => (m (e ▸ .tail _ (.tail _ (.head _)))).elim, fun e => (m (e ▸ .head _)).elim, fun e => (m (e ▸ .tail _ (.head _))).elim⟩
  have y := thruM t f m; have q := (spH t).2.2 _ m; generalize n.id = i, g.tab D n = w at *
  have v : ∀ j < 55, (DerivationTables.fix r w ∘ ((hxH c z sv x).a i).hm.c) (193 + j) = clr (x.μ i) (x.n i) w (((hxH c z sv x).a i).hm.c (193 + j)) := fun j l =>
    have v := of_decide_eq_true (all_eq_true.1 (all_eq_true.1 k i m) j (mem_range.2 l)); (fix_eq v.2.2).trans ((if_neg fun u => v.2.1 u.1).trans (congrArg w v.1)).symm
  have hq : i ≠ 3 → ∃ T, DecT c (hxH c z sv x) G i w T ∧ HasQ c (DerivationTables.fix r w ∘ ((hxH c z sv x).a i).hm.c) T := fun e => by
    replace e : ¬ (hxH c z sv x).sv i = true := mt of_decide_eq_true e
    simp only [kidOk, DecT, if_neg e, Cfg.checkQ, Bool.and_eq_true] at q ⊢; obtain ⟨-, ab, f, ca, H⟩ := (a q.1.1.1.2).2 _ y; refine ⟨_, fun _ => ⟨f, ca, rfl⟩, fun b => ?_⟩
    generalize List.map _ (HiddenChild.pc _) = x at ab H
    have px := fun i l => show ChildWeights.port x i = ⟨_⟩ from congrArg UInt64.ofBitVec ((v i l).trans (ab i l)).symm
    exact Cfg.holds_congr (fun i l => px i (by omega)) (H fun j l => by rw [px _ (by omega), show 193 + (11 + 6 * j) = 204 + 6 * j by omega]; exact (b j l).imp (congrArg _) (congrArg _))
  by_cases e : i = 3; swap; · exact (hq e).imp fun _ => .imp_right fun y => ⟨fun e => by subst e; exact y, fun e => by subst e; exact y, (absurd · e)⟩
  subst e; replace q : c.checkSv .. = true := q; simp only [Cfg.checkSv, Bool.and_eq_true] at q; obtain ⟨-, ab, f, ca, H⟩ := (s q.1.1.1.2).2 _ y
  exact ⟨_, fun _ => ⟨f, ca, rfl⟩, nofun, nofun, fun _ => ⟨_, fun i l => congrArg UInt64.ofBitVec ((v i l).trans (ab i l)).symm, H⟩⟩
omit [DerivationTables.Shp] in
theorem root_of {h R V e o a ws d} {r : LedgerRules.RecursiveRows.Rgy} (q : r.n = 10 + d) : CompiledCircuits.dg (RootCheck.name h R V e o r 0 0 true a ws).m 6 = encW (o.H DomainTagNumber.it [LedgerRules.RecursiveRows.tree1 o ws, a]) := by
  rw [RootCheck.name, RootCheck.nm, RootCheck.head, q, NodeText.R_add]; rfl
omit [DerivationTables.Shp] in
attribute [local irreducible] RootCheck.name RootCheck.calls RootCheck.checkW RootCheck.Top Rg.Acc Rg.np okT VT wd in
theorem stamp (t : g.okT kg = true) {h kk e o a ws B} {r : LedgerRules.RecursiveRows.Rgy} (f : g.top r 65 = true) (i : r.top = 65) (k : RootCheck.checkW h e o r 0 0 (RootCheck.Vf h g.R (g.VT kk)) true a ws = true) (b : ∀ x ∈ RootCheck.calls h g.R (g.VT kk) e o r 0 0 true a ws, RootCheck.Has h B x) :
    let n := RootCheck.name h g.R (g.VT kk) e o r 0 0 true a ws; g.R.Acc B n ∧ 4 < n.id ∧ CompiledCircuits.dg n.m 6 = encW (o.H DomainTagNumber.it [LedgerRules.RecursiveRows.tree1 o ws, a]) := by
  have y := RootCheck.checkW_ok (by rw [RootCheck.idH, if_pos rfl, i]; exact topT kk t f) k b; rw [RootCheck.idH, if_pos rfl, i] at y; exact ⟨y.2.2.1, by omega, root_of (of_decide_eq_true f).2.2.2.1⟩
end RecursiveGate.Gt
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.DerivationTables
open RecursiveGate hiding Asg Rg
/-- A rule set: options, the twin's key, extras, counts, lengths; the fixed key, files and the ledger model's advice; advice: the twin's files y, their views b, words r, u of the own header, the rest as for the views -/
structure Lo where
  c : Cfg
  p : TowerProofs.Rows.D
  e : Ex
  (cp cap cbLn : ℕ)
  m : PS W4
  L : Lim
  sh : Rgy
  key : W4
  z : Fs
  sv : AdQ
  (y b : ℕ → ByteArray)
  (r u : ℕ → ℕ → ℕ)
  (ct ct' : ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct)
  a : ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC
  xb : ℕ → ℕ → Bool
  x : Gt.Hx
namespace Lo
variable [Shp] (v : Lo) (kg : Bool)
def twinKey : W4 := decW ⟨v.p.a, v.p.b, v.p.c, v.p.d⟩
def g : Gt := gtT v.c v.z v.ct' v.a v.twinKey v.y v.xb v.x.ν
def w : Fs := Gt.vw v.z v.y v.b v.xb
def h : Gt.Hx := hxH v.c v.z v.sv v.x
def br : Branch W4 := { v.c.toBranch v.p v.e with cap := v.cp, nst := 32 }
def tb : Table W4 := ⟨[v.br], v.m, v.cap⟩
/-- the ledger model's tests of a row of the recursive design -/
def rowOk : Bool := let c := v.c; ((c.next c && LedgerRules.ChainCircuits.start c.P c.Hs) && (v.tb.ok && v.tb.live)) && ((c.exOk .recSig v.cbLn v.L.body v.e && !v.e.cc) && decide (2 ^ c.d ≤ c.r ∧ c.C ≤ c.m ∧ c.room ≤ wideQuad c.P false c.dQuad ∧ v.cp ≤ 4095 ∧ c.age = 0))
/-- the ledger's part -/
def led : Bool := (v.rowOk && ledOk v.c v.w v.r v.sv) && ((fitB && seeOk v.w v.r v.y v.u v.g.F) && (Gt.stays v.h && v.g.top v.sh 65 && v.sh.top = 65))
def ok : Bool := v.led && testGates v.c v.z v.ct v.ct' v.a v.key v.twinKey v.y v.xb v.sv v.x kg
end Lo
end CompiledCircuits.Cfg
