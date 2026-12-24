import LedgerRules.SafePaid
import LedgerRules.NonMalleability
import LedgerRules.BranchPress
/-! Closed on bytes, from few units: approval from one bundle, non-malleability from TWO. Only BLAKE3 is met. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)}
theorem body_any {t as t' y} (b : BodyOk o (F.at' t) Hs as t' y) (hd : hdC o y.1.toHd ⊆ D) (k : ∀ f ∈ y.1.facts o (F.at' t) y.2.2,
    ∃ w, True1 o (F.at' t) (upH Hs (F.h t)) (F.Au t) Sg (f, w) ∧ witC (F.N t).sc.core (f, w) ⊆ D) : ∃ z, z.b = y.1 ∧ F.dead.B Sg D z := by
  classical
  refine ⟨wbOf o (F.at' t) (fun f => if h : ∃ w, True1 o (F.at' t) (upH Hs (F.h t)) (F.Au t) Sg (f, w) ∧ witC (F.N t).sc.core (f, w) ⊆ D
    then some h.choose else none) y.1 y.2.2 t 0, rfl, wb_body (F.ok t) b.count b.nodup b.vbal b.short hd fun f mf => ?_⟩
  have g := k f mf
  refine ⟨_, dite_eq_left g, g.choose_spec.1.1, fun _ q => g.choose_spec.2 ?_, g.choose_spec.1.2⟩
  generalize g.choose = w at q; cases f <;> cases w <;> exact q
theorem Hon.ran {a J} {h : Hon W} (c : Cx o P D) (ok : h.Ok a F) (k : h.calls a F J ⊆ D) : ∀ p ∈ h.runs.map (·.2), Ran o P D p :=
  forall_mem_map.2 fun r m => by
    obtain ⟨_, _, _, _, s, e⟩ := ok.2 r m
    have := c.ran (N := F.N r.1.1) (cx c r.1.1) s fun _ q => k (mem_append_right _ (mem_flatMap.2 ⟨r, m, e ▸ q⟩))
    rwa [e] at this
/-- The device, its table holding rows of the schedule: a run in the sense of Hon.Ok, under the rules of the request's branch -/
theorem pressB_run {R d sd tab chk k en i own q x r} (hP : P.Ok) (row : ∀ Q ∈ tab, ∃ t, Q = F.at' t) (e : pressB o d sd R tab chk k en i own q x = some r) :
    ∃ t, (F.at' t).branch = q.hd.branch ∧ pressL o (F.at' t) d sd R (chk (F.at' t)) k en i own q x = some r ∧
      (∃ Au ck s out, ChainCircuits.sign o (F.at' t) Au ck s q = some out ∧ Au.au o s = k.avk o d sd) ∧ ∀ y ∈ r.1.1.2.2, q.tau = none ∧ y = (k.key, q.msg o P) := by
  obtain ⟨_, m, b, e⟩ := pressB_inv _ _ _ _ e
  obtain ⟨t, rfl⟩ := row _ m
  exact ⟨t, b, e, press_run hP.on (pressL_inv _ (F.at' t) _ _ _ (hP.on _) e).1⟩
end
variable {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {Ver : W4 × W4 → Prop} {X : List (Ub W4)} (tr : AllTrue (famQ net chid pk Kp a k) Ver X)
  {B : List (Call W4)} (hB : Tg B) {hon : Hon W4} (ho : hon.Ok a (famQ net chid pk Kp a k)) {J t t' as} {y : Body W4 × Nat × W4}
  (b : BodyOk (opsQuadK net chid pk Kp) ((famQ net chid pk Kp a k).at' t) ((v 0).h P) as t' y)
include tr hB ho b
/-- One bundle: under a shown nullifier, max(1, t) places have a signature on one message of the txid, each from a run by that key
    that agrees and lists the note (at some value w), or from no run by that key. -/
theorem theftQuad {x g} (mx : x ∈ hon.notes) (mg : g ∈ y.1.pairs) (e : x.1.hit (opsQuadK net chid pk Kp) P ((v 0).h P) J g = true) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let C := hdC o y.1.toHd ++ (B ++ hon.calls a F J)
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → ∀ f ∈ y.1.facts o (F.at' t) y.2.2, Backed F X t f) →
    OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F) (∃ w lo hi, let m := msgOf (val o) P (y.1.m o P) lo hi
      Met x.2 fun k => Ver (k, m) ∧ ((∃ r ∈ hon.runs, r.1.2 = k ∧ r.2.1 = x.1.1.au ∧ Agree o P y.1 r.2.2 ∧ { x.1.2 with v := w } ∈ r.2.2.acts true) ∨
        ∀ r ∈ hon.runs, r.1.2 = k → r.2.2.tau = none → r.2.2.msg o P ≠ m)) := by
  intro o F C u
  refine (orBad fun nc => ?_).b3 (readsQuad ..).b3 (Tg_app.2 ⟨hdC_tg _, Tg_app.2 ⟨hB, Hon.tg (scQuad k) _ _⟩⟩) fun x _ => tgCl k x
  have c : Cx o P _ := ⟨nc, opsQuad_num _ _ _ _, k.base.1⟩
  have hc : hon.calls a F J ⊆ C ++ X.flatMap (cl1 a F) := fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))
  have n := append_subset.1 fun _ q => hc (mem_append_left _ (mem_flatMap.2 ⟨x, mx, q⟩))
  obtain ⟨z, ez, h⟩ := body_any b (fun _ q => mem_append_left _ (mem_append_left _ q)) fun f mf =>
    ((u nc f mf).cover (C2 := []) fun _ y m => trueCalls k tr nc m y).imp fun _ q => ⟨q.1, q.2.1⟩
  obtain ⟨p, mp, rfl⟩ := h.pair (cx c _) (ez ▸ mg)
  obtain ⟨lo, hi, s, g⟩ := Fam.theft (J := J) c h (ho.1 x mx).1 n.1 (Hon.ran c ho hc) mp e
  rw [ez] at s g
  exact ⟨_, lo, hi, (s _ n.2 (ho.1 x mx).2).imp fun _ q => ⟨q, Classical.or_iff_not_imp_left.2 fun i r mr j l d => i ⟨r, mr, j, g _ (mem_map_of_mem mr) l d⟩⟩⟩
/-- Two bundles with one txid, on any branches. Ns: notes known to honest parties. -/
theorem nonmalQ {u u' as' y' Ns} (b' : BodyOk (opsQuadK net chid pk Kp) ((famQ net chid pk Kp a k).at' u) ((v 0).h P) as' u' y')
    (e : y.1.m (opsQuadK net chid pk Kp) P = y'.1.m (opsQuadK net chid pk Kp) P) (hJ : y'.1.x.toNat < J) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k
    let C := hdC o y.1.toHd ++ hdC o y'.1.toHd ++ Ns.flatMap (noteC o) ++ (B ++ hon.calls a F J)
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → ∀ p ∈ [(t, y), (u, y')], ∀ f ∈ p.2.1.facts o (F.at' p.1) p.2.2.2, Backed F X p.1 f) →
    OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F) (Follows o P ((v 0).h P) J (hon.notes.map (·.1)) Ns y.1 y'.1) := by
  intro o F C g
  refine (orBad fun nc => ?_).b3 (readsQuad ..).b3 (Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨hdC_tg _, hdC_tg _⟩, by unfold noteC cmC; tg⟩,
    Tg_app.2 ⟨hB, Hon.tg (scQuad k) _ _⟩⟩) fun x _ => tgCl k x
  have cv := fun p m f mf => ((g nc p m f mf).cover (a := a) (C := C) (C2 := []) fun _ y m => trueCalls k tr nc m y).imp fun _ q => And.intro q.1 q.2.1
  obtain ⟨z, e1, h⟩ := body_any b (fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _ q)))) (cv _ (.head _))
  obtain ⟨z', e2, h'⟩ := body_any b' (fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_right _ q)))) (cv _ (.tail _ (.head _)))
  have := Fam.follows (Hn := hon.notes.map (·.1)) (Ns := Ns) (J := J) ⟨nc, opsQuad_num _ _ _ _, k.base.1⟩ h h' (e1 ▸ e2 ▸ e) (e2 ▸ hJ)
    (forall_mem_map.2 fun x m => ⟨(ho.1 x m).1, fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _
      (mem_flatMap.2 ⟨x, m, mem_append_left _ q⟩))))⟩) fun n m _ q => mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨n, m, q⟩)))
  rw [e1, e2] at this; exact ⟨this.1, this.2, this.3, this.4⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.theftQuad
#print axioms LedgerRules.Safe.nonmalQ
