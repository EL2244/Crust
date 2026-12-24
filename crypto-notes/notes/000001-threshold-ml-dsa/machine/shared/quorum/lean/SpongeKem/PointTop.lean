import SpongeKem.Point
import SpongeKem.PointMean
import SpongeKem.Num
import SpongeKem.Cast
import SpongeKem.Bud
import SpongeProg.Near
/-! From the game over Pt to ideal channels, for a family of forgers in the model. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)
open Perm (SpreadAt advKemAt advOpenAt)

theorem forged_verifies (exc) (E : Env) (o : Out) (s : RWorld K) : Verifies E o (rforged exc E o s) := by
  unfold rforged; split
  · exact .inr rfl
  · exact .inl rfl
theorem few_verifies (g : Nat) (E : Env) (o : Out) (V : Setup) (s : RWorld K) : Verifies E o (SG.fewA g rforgedA E o V s) := by
  unfold SG.fewA; split
  · exact forged_verifies ..
  · exact .inl rfl
theorem simP_at (K : Kem1) (cd U cap np nk cm) (A : RAdv K Out) (E) :
    simP K cd U cap np nk cm false A E = simP K cd U cap np nk cm false (fun _ => A E) E := rfl
theorem simA_at (K : Kem1) (cd U cap np nk cm) (A : RAdvA K Out) (E) :
    AG.simP K cd U cap np nk cm false A E = AG.simP K cd U cap np nk cm false (fun _ => A E) E := rfl
theorem rprog_at {K : Kem1} (U cap np pr) (A : RAdv K Out) (fin E) : rprog U cap np false pr A fin E = rprog U cap np false pr (fun _ => A E) fin E := rfl

variable {U : Setup} {cap : Caps} {c : Caps2} {m h r u a : Nat} {γ ε : Rat} (hm : 0 < m ∧ SG.Stays U m) (hp : c.np ≤ 2 ^ 120) (hγ : SpreadAt γ ε)
  (G : Env → Tbl → PP Bool)
include hm hp hγ
attribute [local irreducible] envLaw tblLaw tables rprog rprogA boxSys boxRA boxP boxPA runP conv convA routed routedA simP AG.simP kemProg kemProgA
attribute [local irreducible] advOpen valI valJ gapAt
theorem model_le (B : Env → Tbl → RC Out) (mix : ∀ E τ j, B E (mixJ τ j) = B E τ) (w : ∀ E O, RWithin (fun _ => B E O) h r u a)
    (hG : ∀ E τ Ω, envLaw.Supp E → Fed E τ → (under Ω (G E τ)).E ind ≤ (under Ω ((rprog U cap c.np false (Borne U) (fun _ => B E τ)
      (rforged (SG.Spent U cap.kg)) E).via (@boxP (kit (kor τ Ω)) codec c.nk c.cm) ({}, {}))).E hit) : let cap' := { cap with kg := cap.kg / m }
    (mean goodPads fun E τ => runP (G E τ) ind) ≤ succUF (wide U cap') cap' false (Signed (wide U cap')) (fun E => .coin (tblLaw padLaw E) fun O =>
        simP (mlkemAt O) codec U cap' c.np c.nk c.cm false (fun E => conv O (routed O (B E O))) E) +
      advKemAt c.nk c.cm (fun O => kemProg codec fun E => rprog U cap c.np false (Borne U) (fun E => conv O (routed O (B E O)))
        (rforged (SG.Spent U cap.kg)) (envOf O E)) + (roLoss c γ r u a + ((r + 2 ^ 15 * u : Nat) : Rat) ^ 2 / 2 ^ 512) +
      (meets c.nk (h + 2 ^ 9 * (u + 1)) + 1 / 2 ^ 279) + 2 * ε := by
  intro cap'
  have k := mean_chain (G := fun E τ => runP (G E τ) ind) (β := 2) (meets_nn ..) (sq_nn _) (roLoss_nn hγ.1 c r u a) ⟨by decide, Rat.le_refl⟩
    (fun E τ hE hτ => by
      have x := route_le codec U cap c.np c.nk c.cm E τ (G E τ) _ _ (forged_verifies _ E) (B E τ) (w E τ E).1 (w E τ E).2.2.1 fun Ω => hG E τ Ω hE hτ
      simpa only [mix] using x)
    (fun E O => cast_le codec U cap c.np c.nk c.cm cap.kg E O _ (inner_within O (w E O)).1)
    (fun E O hE b => (kem_good (of_decide_eq_false b)).elim fun _ g => point codec U cap c g hm hp hE _ (inner_within O (w E O)).2)
    (fun _ _ => (pr_test ..).2) (fun _ _ => by unfold valI; exact (pr_test ..).1) (fun _ _ => gapAt_ge ..) hγ.2
  rw [valI_coin]
  refine Rat.le_trans k (le_of_eq' (Eq.symm ?_))
  congr 4
  · exact E_congr _ fun E => E_congr _ fun O => congrArg _ (simP_at ..)
  · exact E_congr _ fun O => (kemGap_eq ..).trans (E_congr _ fun E => congrArg _ (rprog_at ..))
theorem model_leA (B : Env → Tbl → RCA Out) (mix : ∀ E τ j, B E (mixJ τ j) = B E τ) (w : ∀ E O, WithinA (fun _ => B E O) h r u a)
    (hG : ∀ E τ Ω, envLaw.Supp E → Fed E τ → (under Ω (G E τ)).E ind ≤ (under Ω ((rprogA U cap c.np false BorneA (fun _ => B E τ)
      (SG.fewA cap.kg rforgedA) E).via (@boxPA (kit (kor τ Ω)) codec c.nk c.cm) ({}, {}))).E hit) : let cap' := { cap with kg := cap.kg / m }
    (mean goodPads fun E τ => runP (G E τ) ind) ≤ AL.succUFA .one (wide U cap') cap' false (fun E => .coin (tblLaw padLaw E) fun O =>
        AG.simP (mlkemAt O) codec U cap' c.np c.nk c.cm false (fun E => convA O (routedA O U (B E O))) E) +
      advOpenAt c.nk c.cm (fun O => kemProgA codec (.coin envLaw fun E =>
        bareA U cap c.np (envOf O E) (convA O (routedA O U (B (envOf O E) O))))) +
      (roLossA c γ r u + ((r + 2 ^ 15 * u : Nat) : Rat) ^ 2 / 2 ^ 512) + (meets c.nk (h + 2 ^ 9 * (u + 1)) + 1 / 2 ^ 279) + ε := by
  intro cap'
  have k := mean_chain (G := fun E τ => runP (G E τ) ind) (β := 1) (meets_nn ..) (sq_nn _) (roLossA_nn hγ.1 c r u) ⟨by decide, by decide⟩
    (fun E τ hE hτ => by
      have x := route_leA codec U cap c.np c.nk c.cm E τ (G E τ) _ _ (few_verifies _ E) (B E τ) (w E τ E).1 (w E τ E).2.2.1 fun Ω => hG E τ Ω hE hτ
      simpa only [mix] using x)
    (fun E O => cast_leA codec U cap c.np c.nk c.cm cap.kg E O _ (inner_withinA O U (w E O)).1)
    (fun E O hE b => (kem_good (of_decide_eq_false b)).elim fun _ g => pointA codec U cap c g hm hp hE _ (inner_withinA O U (w E O)).2)
    (fun _ _ => (pr_test ..).2) (fun _ _ => by unfold valJ; exact (pr_test ..).1)
    (fun _ _ => by rw [Rat.sub_self]; unfold advOpen; exact (pr_test ..).1) hγ.2
  rw [valJ_coin]
  rw [Rat.one_mul] at k
  refine Rat.le_trans k (le_of_eq' (Eq.symm ?_))
  congr 4
  · exact E_congr _ fun E => E_congr _ fun O => congrArg _ (simA_at ..)
  · exact E_congr _ fun O => open_coin ..
end Threshold.Moulin.Ora
