import Model.PF.KoOf
namespace E2E.PF
open E2E.P44
open MM Fields Classical Skel Skel.Dist Skel.Prog

theorem run_look {X Z α : Type} [DecidableEq X] (uY : List Z) (T : Prog X Z α) (τ : Table X Z) {x : X} {y : Z}
    (h : look τ x = some y) {r : α × Table X Z} (hr : (T.run (lazy uY) τ).Supp r) : look r.2 x = some y := by
  induction T generalizing τ with
  | ret a => rw [supp_pure hr]; exact h
  | ask q k ih =>
    obtain ⟨a, ha, hr⟩ := supp_bind hr
    refine ih a.1 a.2 ?_ hr
    unfold lazy at ha
    split at ha
    · rw [supp_pure ha]; exact h
    · rename_i hq
      obtain ⟨z, _, e⟩ := supp_map ha
      rw [e]
      have : q ≠ x := fun e => by rw [e, h] at hq; cases hq
      simp only [look, this, if_false]; exact h
  | coin d k ih =>
    obtain ⟨b, _, hr⟩ := supp_bind hr
    exact ih b τ h hr

theorem E_askH (x : Bytes) (τ : Table Bytes Y) (g : Y × Table Bytes Y → Rat) :
    ((askH x).run (lazy (univ Y)) τ).E g = (lazy (univ Y) τ x).E g := by
  simp only [askH, run, E_bind, E_pure]

theorem verify_eq (E : Env) (k : Key) (tr : Y) (τ : Table Bytes Y) (h : look τ k.pk = some tr) (o : Bytes × Bytes) :
    (pubs E k tr).verify τ o = ((verifyProg E k o.1 o.2).run (lazy (univ Y)) τ).E fun r => ind r.1 := by
  unfold Pubs.verify verifyProg
  cases hw : sigW1 E k o.2 with
  | none => simp only [pubs, hw, Option.isSome_none, Bool.false_and, ind_false, E_zero, run, E_pure]
  | some w =>
    simp only [pubs, hw, Option.isSome_some, Bool.true_and, Option.getD_some, muProg, E_run_bind, E_run_map, E_askH,
      E_lazy_some h]

end E2E.PF
