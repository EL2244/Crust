import Moulin.TOr
import Model.S2.SpareS
import Model.S2.Clock
/-! The same bound for superposition queries. -/
namespace Threshold.Moulin
open MM Classical Skel Skel.Dist Skel.Prog Skel.Q E2E E2E.RO E2E.Fig E2E.QM E2E.SK E2E.SK.G E2E.S2 E2E.S2.Sp
variable {U : Setup} {D : RO.Clock}

theorem either_leG [Tb K] (cd : Codec) (cap : Caps) (np nk cm : Nat) (hC : 0 < D.per) (A : CAdv K (Key × Bytes × Bytes)) :
    rplay U cap np false (fun _ => True) (timed D A) (either D U) (boxGSys K cd nk cm true false) ≤
      rplay U cap np false (Borne U) (drop2 (timed D A)) (rforged (RSigned U)) (boxGSys K cd nk cm true false) := by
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
  unfold either
  rw [ite_inst _ instDecidableOr (propDecidable _)]
  refine prem_le _ _ (fun y => ?_) _
  exact Or.elim y (fun z => a.borne .act fun _ _ => z _) id
attribute [local irreducible] rplay play qsucc kemQ BelowT in
theorem either_boundQ {R : Reg' K} (hC : 0 < D.per) (cd : Codec) (cap : Caps) (c : Caps2) {δ γ : Rat} (G : K.toKem.Good δ γ) {qH q qR qM qA : Nat}
    (hn : cap.blk ≤ 2 ^ 62) (hc : c.np ≤ 2 ^ 120) (h1 : qH ≤ 2 ^ 169) (h2 : qM ≤ 2 ^ 82) {A : CAdv2 R (Key × Bytes × Bytes)}
    (hA : CWithin2 A qH q qR qM qA) :
    BelowT R cap c (137 / 100) (1 / 2 ^ 130) γ qH q qR qM qA (qsucc (fun _ => True) cd U cap c false (timed2 D A) (either D U))
      (kemQ (fun _ => True) cd U cap c false (timed2 D A) (either D U) true δ γ qA)
      fun g g₂ => hardQ (forgerQ (wide U cap) cap a1025 false (simE cd U cap c g g₂ false (less (timed2 D A))) (forged (Signed (wide U cap)))) := by
  have hp := S2.hops K
  have f := QT.ideal.2 R.toReg (wide U cap) cap (qH + 600 * qM) (2 ^ 18 * qM) hn (by omega) (by omega)
  have hB := Ck.timed_within D hA
  refine belowT_of hp _ cd U cap c false true _ onlyH_either G hB fun g =>
    (play_sem (sem K) cd U (wide U cap) cap c g false (less (timed2 D A)) (fun a _ => a) fun _ => forged (Signed (wide U cap))).mono fun zs _ x => ?_
  have l := @either_leG U D ⟨g⟩ cd cap c.np c.nk c.cm hC (QT.QCAdv.den fun E => Ck.unfC g (A E))
  rw [← Ck.on_timed, ← Ck.on_less] at l
  exact Rat.le_trans l (Rat.le_trans (((hp.above ⟨g⟩).2.2.2.1 cd U cap c.np c.nk c.cm false hc).1 _)
    (Rat.le_trans (le_of_eq' (((hp.sim R cd U cap c g).1 false _ _ _).trans x))
      (spare₂_bound zs cap _ _ qH qM fun g₂ => (f.1 false _ (run_within cd U cap c g g₂ false (Ck.less_within hB) _)).1)))
end Threshold.Moulin
