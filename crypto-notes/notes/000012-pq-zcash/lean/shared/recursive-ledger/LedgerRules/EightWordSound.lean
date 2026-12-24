import LedgerRules.NamedAssignment
import LedgerRules.EightWordTest
/-! V in the eight-word form, for any cut and any child text H: rows => V with public (D, anchor); the named assignment fills the rows and shows both words. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum
open Leaf (d4)
variable {I : Inst} {P : Par} {Hs : Hist} {u : Cut P Hs} {Au : Auth} {H : Stm} {p : Prog} {L : Lay} {gh : Prog × Lay}
theorem Cut.Ok.naturalQ {o} (h : u.Ok o) : u.RQ.Natural := fun {_ _ _ _ _ _ f A A'} k v => by
  have a := h.natural k v
  have e : u.inp (after f v) = Tr.vin.map f (u.inp v) := (Tr.vin.map_ofVars _ v f).symm
  refine ⟨a.1, ?_, ?_⟩
  · show (u.inp (after f v)).1.D A' = f.w ((u.inp v).1.D A)
    rw [e, k.H, words_hom k, k.cN]; rfl
  · show u.R.port A' (after f v) ++ [(u.inp (after f v)).1.anc] = (u.R.port A v ++ [(u.inp v).1.anc]).map f.w
    rw [a.2.2, e, List.map_append]; rfl
/-- for any compression function c whose graph holds the calls Lg -/
theorem q_sound {o c cv Lg ex n w} (ok : u.Ok o) (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) (h : RealOn o c cv decW encW)
    (k : u.RQ.checkL cv [H, anS] ex n p L [gh, (anP, anL)] = true) (one : w 168 = 1#64) (bk : ∀ b < (parse ex).NB, Leaf.BK Lg (RowChecker.blk w b)) (rows : ∀ r ∈ table (parse ex) n, r.Holds w) : let i := u.inp (wit L decW w)
    i.1.D (val o) = decW (d4 w 169) ∧ i.1.anc = decW (d4 w 176) ∧ P.ok (V (val o) P u.out i.1 i.2) = true ∧ H.Met c (limbsW (u.port (val o) i)) fun i => ev w (gh.2.var i) := by
  obtain ⟨_, ⟨a, b, rfl⟩, m1, m2, m3⟩ := relL_sound ok.naturalQ hL h k one bk rows
  have z : ((u.RQ.port (val o) (wit L decW w)).flatMap fun y => (encW y).l) = limbsW (u.port (val o) (u.inp (wit L decW w))) ++ (encW (u.inp (wit L decW w)).1.anc).l := List.flatMap_append.trans (congrArg _ (List.append_nil _))
  generalize List.flatMap _ _ = q at m1 m2 m3 z
  have e : q.drop H.port.length = (d4 w 176).l := by
    rw [← List.take_append_drop anS.port.length (q.drop _), show List.drop _ _ = [] from m3, List.append_nil, ← m2.2]
    show [ev w (vr 176), ev w (vr 177), ev w (vr 178), ev w (vr 179)] = _
    simp only [ev_vr]; rfl
  obtain ⟨x, y⟩ := List.append_inj' ((List.take_append_drop H.port.length q).trans z) (by rw [e]; rfl)
  refine ⟨b, ?_, (live_ok P).1 a, x ▸ m1⟩
  rw [e] at y; simp only [Leaf.D.l, List.cons.injEq, and_true] at y
  exact (h.de _).symm.trans (congrArg decW (Leaf.D.ext y.1.symm y.2.1.symm y.2.2.1.symm y.2.2.2.symm))
variable (I P Hs Au) in
/-- z is a true V fact with digest y under the anchor A -/
def VOkQ (y A : W4) (z : Fact W4 × Wit W4) : Prop := ∃ x w, z = (.v x, w) ∧ x.D (val I.o) = y ∧ x.anc = A ∧ R I.o P Hs Au (.v x) w = some []
theorem VOkQ.item {y A z} : VOkQ I P Hs Au y A z → VOk I P Hs Au (I.o.H DomainTagNumber.it [y, A]) z := fun ⟨x, w, a, b, c, d⟩ => ⟨x, w, a, by rw [← b, ← c]; rfl, d⟩
variable (o : u.Ok I.o)
include o
/-- ROWS => V: real BLAKE3 blocks; what the child's proof system owes is Kid -/
theorem unitQ_ok {ex n id y A w rs} (k : u.RQ.checkL I.cv [H, anS] ex n p L [gh, (anP, anL)] = true) (kid : Kid I u H (fun i => ev w (gh.2.var i)) (rs w))
    (t : OnTab (table (parse ex) n) (parse ex).NB id (encW y) w) (a : d4 w 176 = encW A) : VOkQ I P Hs Au y A (unitP u L rs w) :=
  have ⟨x, z, v, m⟩ := q_sound o real_graph I.real k t.one t.bk t.rows
  ⟨_, _, rfl, x.trans (congrArg decW t.pub), z.trans (congrArg decW a), o.join _ _ _ ((VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _)) v (kid _ m)⟩
/-- V => ROWS: outer checks true and a child proof that passes H; outside the planes the assignment is the program Rel.asg -/
theorem q_named {ex n q} {a : Adv} (k : u.RQ.fullL I.cv ex n p [(H, q), (anS, anP)] a.q8 = true) (i : VIn W4 UInt64 Bool) (s : i.shape P u.out = true) (t : P.ok (V (val I.o) P u.out i.1 i.2) = true)
    {σ} (m : H.Met realC (limbsW (u.port (val I.o) i)) σ) (id X) : ∃ w, Fills ex n id (encW (i.1.D (val I.o))) X w ∧ d4 w 176 = encW i.1.anc ∧
      Io w (u.RQ.asg I.o realC I.cv decW encW p [(H, q), (anS, anP)] a.q8 off0 ((Tr.vin.flat i).fn .z 0 false) [σ, ((encW i.1.anc).l.getD · 0)] (i.1.D (val I.o)) fun j => if j = 173 then .ofNat 64 id else X j) := by
  have e : u.inp ((Tr.vin.flat i).fn .z 0 false) = i := Tr.vin.ofVars_flat i ((VIn.shape_iff P _ i).1 s) ..
  have l := congrArg List.length m.2; rw [List.length_map] at l
  have z : limbsW (u.port (val I.o) i ++ [i.1.anc]) = limbsW (u.port (val I.o) i) ++ (encW i.1.anc).l := List.flatMap_append.trans (congrArg _ (List.append_nil _))
  obtain ⟨w, f, g⟩ := rel_named (σ := [σ, ((encW i.1.anc).l.getD · 0)]) (q := u.port (val I.o) i ++ [i.1.anc]) o.naturalQ k ⟨(live_ok P).2 ((congrArg (fun j : VIn _ _ _ => P.ok (V (val I.o) P u.out j.1 j.2)) e).trans t),
    congrArg (fun j : VIn _ _ _ => j.1.D (val I.o)) e, congrArg (fun j => u.port (val I.o) j ++ [j.1.anc]) e⟩
    (by rw [z]; exact ⟨(List.take_left' l.symm).symm ▸ m, by show Mets _ _ (List.drop H.port.length _) _; rw [List.drop_left' l.symm]; exact ⟨⟨nofun, rfl⟩, rfl⟩⟩) id X
  have h0 : a.q8.oh 0 = none := by simp only [Rel.fullL, full, fullP, Bool.and_eq_true, decide_eq_true_eq] at k; exact k.2.1.2
  have v : ∀ j < 4, w (176 + j) = (encW i.1.anc).l.getD j 0 := fun j c => by
    rw [g _ (by omega), Rel.asg, w_u h0 (by simp only [Adv.der, decide_eq_false_iff_not]; omega), uOf, Adv.dl, if_neg (by omega), if_pos (by omega), show (176 + j) / 256 = 0 by omega, h0]
    dsimp only; rw [if_neg (by omega), show a.q8.fr (176 + j) = vr (256 * (176 + j - 176) + (200 + 2)) from if_pos (by omega), ev_vr, w0_v (by omega), Nat.add_sub_cancel_left]; rfl
  exact ⟨w, f, Leaf.D.ext (v 0 (by omega)) (v 1 (by omega)) (v 2 (by omega)) (v 3 (by omega)), g⟩
omit o
namespace Cfg
variable {c : Cfg} (F : c.Fit I) {c0 ex : ByteArray} {a : Adv} (k : c.checkPWide c0 ex p L gh a = true)
include k
theorem okQ : c.ok = true ∧ c.ts = 1 ∧ c.dQuad = 13 ∧ c.m = 8 ∧ c.K = 16384 := by simp only [checkPWide, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, and_true] at k; exact ⟨k.1.1.1.1, k.1.1.2⟩
/-- the file that the prover loads has the rows of the table; no row lies beyond the instances that are read -/
theorem file_q : (parse ex).NI ≤ 13 ∧ exact ex = true ∧ ∀ w, (glueC c0).Sat w ↔ ∀ r ∈ table (parse ex) 8192, r.Holds w := by
  simp only [checkPWide, Bool.and_eq_true, decide_eq_true_eq] at k; exact ⟨k.1.1.1.2.1, Rel.exact (Bool.and_eq_true_iff.1 k.1.2).1, loads_iff k.1.1.1.2.2⟩
include F
theorem partsQ : c.cut.RQ.checkL I.cv [c.H, anS] ex 8192 p L [gh, (anP, anL)] = true ∧ c.cut.RQ.fullL I.cv ex 8192 p [(c.H, gh.1), (anS, anP)] a.q8 = true := by
  simp only [checkPWide, Bool.and_eq_true] at k; rw [F.cv]; exact ⟨k.1.2, k.2⟩
/-- COMPLETE: a true V fact under hQuad with any number n of read rows, and a child proof that passes H -/
theorem named_q {n x w l σ} (r : LedgerRules.ChainCircuits.R I.o c.P (hQuad c.P (c.two == 1) (c.ts == 1) c.dQuad c.m n) c.Au (.v x) (.v [] w) = some l)
    (m : c.H.Met realC (limbsW (wordsQuad (val I.o) w.hr (w.hist.take c.m))) σ) (id X) : ∃ v, Fills ex 8192 id (encW (x.D (val I.o))) X v ∧ d4 v 176 = encW x.anc ∧
      Io v (c.cut.RQ.asg I.o realC I.cv decW encW p [(c.H, gh.1), (anS, anP)] a.q8 off0 ((Tr.vin.flat (x, cutW (c.m + c.P.C) w)).fn .z 0 false) [σ, ((encW x.anc).l.getD · 0)] (x.D (val I.o)) fun j => if j = 173 then .ofNat 64 id else X j) :=
  have s := cutQuad_split (n' := c.K) r
  q_named (cutQuad_ok c.vt_nat) (partsQ F k).2 (x, cutW _ w) s.1 s.2.1 (σ := σ) (by simpa only [Cfg.cut, Cfg.cutP, cutQuad, cutW, List.take_take, Nat.le_add_right, Nat.min_eq_left] using m) id X
end Cfg
#print axioms q_sound
#print axioms unitQ_ok
#print axioms Cfg.file_q
#print axioms Cfg.named_q
end CompiledCircuits
