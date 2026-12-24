import Moulin.TOr
import Model.S2.SpareS
import Model.S2.Clock
/-! The same bound for superposition queries. -/
namespace Threshold.Moulin
open MM Classical Skel Skel.Dist Skel.Prog Skel.Q E2E E2E.RO E2E.Fig E2E.QM E2E.SK E2E.SK.G E2E.S2 E2E.S2.Sp
variable {U : Setup} {D : RO.Clock}

theorem either_leG [Tb K] (cd : Codec) (cap : Caps) (np nk cm : Nat) (hC : 0 < D.per) {α : Type} (A : CAdv K α)
    (fin : Env → α → RWorld K → BP K Bool) :
    rplay U cap np false (fun _ => True) (timed D A) (calmOr D U fin) (boxGSys K cd nk cm true false) ≤
      rplay U cap np false (Borne U) (drop2 (timed D A)) fin (boxGSys K cd nk cm true false) := by
  unfold rplay rprog drop2
  refine E_mono _ fun E => ?_
  dsimp only
  rw [Prog.map, SC.via_bind, bind_assoc', Pr_out_bind, Pr_out_bind]
  refine E_mono_supp fun v hv => ?_
  have n : v.1.priv = [] := by obtain ⟨z, _, rfl⟩ := supp_map hv; rfl
  have k := TK.C.via_ci (U := U) (named := false) (pass := fun _ => True) cap E np (fun _ n => absurd trivial n) hC (A E)
    (TK.C.CI.init (TK.inv_init hv) n) fun _ m => nomatch m
  rw [SC.fil_true] at k
  refine k.E_le fun x t ⟨a, _⟩ => ?_
  rw [if_pos trivial]
  unfold calmOr
  rw [ite_inst _ instDecidableOr (propDecidable _)]
  refine prem_le _ _ (fun y => ?_) _
  exact Or.elim y (fun z => a.borne .act fun _ _ => z _) id
attribute [local irreducible] rplay play qsucc kemQ BelowT in
theorem either_boundQ {R : Reg' K} (hC : 0 < D.per) (cd : Codec) (cap : Caps) (c : Caps2) {δ γ : Rat} (G : K.toKem.Good δ γ) {qH q qR qM qA : Nat}
    (hn : cap.blk ≤ 2 ^ 62) (hc : c.np ≤ 2 ^ 120) (h1 : qH ≤ 2 ^ 255) (h2 : qM ≤ 2 ^ 82) {A : CAdv2 R (Key × Bytes × Bytes)}
    (hA : CWithin2 A qH q qR qM qA) (hF : ∀ E, (less (timed2 D A) E).Budget (fun _ => 0) 1 0 q) :
    BelowT R cap c (159 / 100) (1 / 2 ^ 194) γ qH q qR qM qA (qsucc (fun _ => True) cd U cap c false (timed2 D A) (either D U))
      (kemQ (fun _ => True) cd U cap c false (timed2 D A) (either D U) true δ γ qA)
      fun g g₂ => hardQ (forgerQ (wide U cap) cap a1025 false (simE cd U cap c g g₂ false (less (timed2 D A))) (forged (Signed (wide U cap)))) := by
  have hB := Ck.timed_within D hA
  have f := onlyH_forged (K := K) (RSigned U)
  have hS := Ck.timed_within D (A := fun E => stop2 CCmd.isHear (A E)) fun E => ⟨stop2_bud _ (hA E).1, stop2_bud _ (hA E).2.1,
    stop2_bud _ (hA E).2.2.1, stop2_bud _ (hA E).2.2.2.1, stop2_bud _ (hA E).2.2.2.2⟩
  rw [either_eq]
  refine belowT_of (S2.hops K) _ cd U cap c false true _ (T.onlyH_calmOr D U f) G hB _ (T.onlyH_calmOr D U (T.onlyH_orCut f)) hS
    (cutsQ_timed D U cap c false A f) fun g =>
    (borne1 K R cd U cap c qH q qR qM qA hn hc h1 h2 _ (Ck.less_within hB) hF g).mono fun zs _ x => ?_
  have l := @either_leG U D ⟨g⟩ cd cap c.np c.nk c.cm hC _ (QT.QCAdv.den fun E => Ck.unfC g (stop2 CCmd.isHear (A E))) (orCut (rforged (RSigned U)))
  rw [← Ck.on_timed g D fun E => stop2 CCmd.isHear (A E), ← Ck.on_less] at l
  exact Rat.le_trans l (Rat.le_trans (from_cutG (S2.hops K) cd U cap c hc (A := less (timed2 D A))
    (fun E => stops2_timed D (A E) {}) f (Ck.less_within hS) g) (Rat.add_le_add_right.2 x))
end Threshold.Moulin
