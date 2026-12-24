import Moulin.TDef
set_option exponentiation.threshold 400
/-! The bound of the model when the windows are calm or each session is borne. -/
namespace Threshold.Moulin
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.Fig E2E.SK E2E.SK.N E2E.SK.L E2E.SK.G E2E.SC
variable {U : Setup} {D : RO.Clock}

theorem onlyH_either : OnlyH (either D U) := fun E o s => by
  unfold either
  split
  · exact onlyH_forged _ E _ _
  · trivial
theorem ite_inst {α : Type 1} (a : Prop) (i j : Decidable a) (x y : α) : @ite α a i x y = @ite α a j x y := by rw [Subsingleton.elim i j]
theorem either_eq : either D U = calmOr D U (rforged (RSigned U)) := rfl
theorem either_le (cd : Codec) (cap : Caps) (np nk cm : Nat) (hC : 0 < D.per) {α : Type} (A : CAdv K α) (fin : Env → α → RWorld K → BP K Bool) :
    rplay U cap np false (fun _ => True) (timed D A) (calmOr D U fin) (boxISys K cd nk cm true false) ≤
      rplay U cap np false (Borne U) (clocked D A) fin (boxISys K cd nk cm true false) := by
  unfold rplay rprog clocked
  refine E_mono _ fun E => ?_
  dsimp only
  rw [Prog.map, SC.via_bind, bind_assoc', Pr_out_bind, Pr_out_bind]
  refine E_mono_supp fun v hv => ?_
  have n : v.1.priv = [] := by obtain ⟨z, _, rfl⟩ := supp_map hv; rfl
  have k := via_ci (U := U) (named := false) (pass := fun _ => True) cap E np (fun _ n => absurd trivial n) hC (A E)
    (CI.init (inv_init hv) n) fun _ m => nomatch m
  rw [fil_true] at k
  refine k.E_le fun x t ⟨a, _⟩ => ?_
  rw [if_pos trivial]
  unfold calmOr
  rw [ite_inst _ instDecidableOr (propDecidable _)]
  refine prem_le _ _ (fun y => ?_) _
  exact Or.elim y (fun z => a.borne .act fun _ _ => z _) id
attribute [local irreducible] rplay in
theorem either_bound (hC : 0 < D.per) (cd : Codec) (cap : Caps) (c : Caps2) {δ γ : Rat} (g : K.toKem.Good δ γ) {qH qR qM qA : Nat}
    (hn : cap.blk ≤ 2 ^ 62) (hp : c.np ≤ 2 ^ 120) (h1 : qH ≤ 2 ^ 254 + 2 ^ 252) (h2 : qM ≤ 2 ^ 82) {A : CAdv K (Key × Bytes × Bytes)}
    (hA : CWithin A qH qR qM qA) :
    rplay U cap c.np false (fun _ => True) (timed D A) (either D U) (boxSys K cd c.nk c.cm) ≤
      cap.kg * (153 / 100 * hard (forger (wide U cap) cap a1025 false (simP K cd U cap c.np c.nk c.cm false (clocked D A))
        (forged (Signed (wide U cap)))) + 1 / 2 ^ 195 + seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) + cap.run * (1 / 2 ^ 384) +
      storeLoss (fun _ => True) cd U cap c false true (timed D A) (either D U) δ γ qR qM qA := by
  have H2 := hops2 K
  have R := H2.ref cd U cap c.np c.nk c.cm false hp
  have b := (hA.timed D).drop2
  have w := fun E => R.2.2 _ (clocked D A) E qH qM (b E).1 (b E).2.2.1
  have f := onlyH_forged (K := K) (RSigned U)
  rw [either_eq]
  exact add_left_le (cut_le (to_cut H2 true _ cd U cap c false g _ _ (T.onlyH_calmOr D U f) (hA.timed D) (T.cuts_timed D U cap c.np false A f))
      (either_le cd cap _ _ _ hC _ _) (from_cut H2 cd U cap c false hp (A := clocked D A) f (hA.stop.timed D).drop2 fun E => T.stops_timed D (A E) {}))
    (Rat.le_trans (R.1 _) (zero_loss hopKL tier62 hn (by omega) (by omega) (unforgeable (wide U cap) cap holds1025 false _ w)))
end Threshold.Moulin
