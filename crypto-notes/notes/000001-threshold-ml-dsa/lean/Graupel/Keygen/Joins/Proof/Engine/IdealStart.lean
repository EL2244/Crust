import Graupel.Keygen.Joins.Proof.Engine.Choice
/-! # Key generation before any later game: the ideal game up to the choice of the reduction -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins
open Classical Finset Function Common _root_.Graupel.Keygen.Whole.Start
open _root_.Graupel.Keygen.Joins (After)
open IdealKeygen (tiedKeys)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep Tamper.Short phi standIn prepare
namespace Begin

theorem mean_tied {α : Type} (law : Key → PMF Key) (k : Keys → Prog Oracle Oracle.Ans α) (ψ) :
    mean (lawWith (ro Oracle.dist) (tiedKeys law >>= k) fun _ => none) ψ = mean (unif Key) fun ρ => mean (law ρ) fun seed =>
      mean Deal.law fun d => mean (lawWith (ro Oracle.dist) (k (d.keys ρ seed)) (d.table ρ seed)) ψ := by
  have ask (z : Oracle) (f : z.Ans → Prog Oracle Oracle.Ans α) (t) (h : t z = none) :
      mean (lawWith (ro Oracle.dist) (call z >>= f) t) ψ =
        mean z.dist fun v => mean (lawWith (ro Oracle.dist) (f v) (update t z (some v))) ψ := by
    rw [mean_lawWith_call_seq, ro_none _ h, mean_map]
  refine (mean_bind ..).trans (congrArg _ (funext fun ρ => (mean_bind ..).trans (congrArg _ (funext fun seed => ?_))))
  refine (ask (.expandA ρ) _ _ rfl).trans (Eq.trans (congrArg₂ mean rfl (funext fun M => ?_)) (mean_bind ..).symm)
  refine (ask (.halvesSk seed) _ _ (update_of_ne (by nofun) ..)).trans
    (Eq.trans (congrArg₂ mean rfl (funext fun a => ?_)) (mean_bind ..).symm)
  refine (ask (.halvesOk seed) _ _ ((update_of_ne (by nofun) ..).trans (update_of_ne (by nofun) ..))).trans
    (Eq.trans (congrArg₂ mean rfl (funext fun a' => ?_)) (mean_bind ..).symm)
  iterate 7 refine (mean_bind ..).trans (Eq.trans (congrArg _ (funext fun _ => ?_)) (mean_bind ..).symm)
  rw [mean_pure']
  rfl

variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {D α : Type} (F : After D α) (A : Adversary T N C loads F)
/-- The chance of a win once the keys are drawn and the reduction has its first coin. -/
def begun (d : Deal) (K : Party × Party → Key) (ρ seed : Key) (ω : Coin) : ℝ≥0∞ :=
  mean Later.law fun z => chance T N C F K (chosen T N C loads F A (shown ω d.M d.a z) (image d.M d.κ.s))
    (.choosing (d.keys ρ seed), F.init) (merge (d.table ρ seed) fun _ => none)
theorem game_eq : .ofReal (Keygen.Joins.Ideal.chance T N C F (tied T N C loads F A)) =
    mean (unif Key) fun ρ => mean (Keygen.Joins.seeds ρ) fun seed =>
      mean (given (unif Coin) fun ω => ω.bytes 10 = ρ ∧ ω.bytes 12 = seed) fun ω =>
      mean Deal.law fun d => mean (unif _) fun K => begun T N C loads F A d K ρ seed ω := by
  rw [Keygen.Joins.Ideal.chance, Keygen.Joins.Ideal.game, Keygen.Joins.Ideal.play, via_self, LawfulMonad.bind_assoc]
  refine (Env.ofReal_pr ..).trans ((Env.law_true ..).trans ((mean_pure ..).trans ((mean_tied ..).trans ?_)))
  refine congrArg _ (funext fun ρ => congrArg _ (funext fun seed => Eq.trans (congrArg _ (funext fun d => ?_)) (mean_comm ..)))
  refine (mean_bind ..).trans (Eq.trans (congrArg _ (funext fun K => ?_)) (mean_comm ..))
  refine (mean_aside dist _ (below T N C F K) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ (verdict T N C F) ind).trans ?_
  refine (chance_sample ..).trans (congrArg _ (funext fun ω => ?_))
  simp only [begun, Later.law, mean_bind', mean_pure']
  iterate 4 refine (chance_sample ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
theorem begun_eq (valid : Valid) (d : Deal) (K ω) : begun T N C loads F A d K (ω.bytes 10) (ω.bytes 12) ω =
    mean Later.law fun z => mean (ideal (shown ω d.M d.a z) d.κ.value) fun I => mean Others.law fun R =>
      afterChoice T N C loads F A (shown ω d.M d.a z) d.κ I R K := by
  refine congrArg (mean Later.law) (funext fun z => Eq.trans ?_
    (chance_chosen T N C loads F K A valid (shown ω d.M d.a z) d.κ d.Γ d.w d.b))
  refine congrArg (chance T N C F K _ _) ?_
  rw [Deal.table, merge_left, merge_left, merge_left, merge_none]
  rfl
end Begin
open Begin

theorem idealStart (valid : Valid) (spreads : Spreads) : IdealStart := fun T N C loads D α F A φ bound => by
  rw [ENNReal.ofReal_mul (by positivity), Begin.game_eq]
  refine le_trans ?_ (spreads fun ρ seed ω => mean Deal.law fun d => mean (unif _) fun K => Begin.begun T N C loads F A d K ρ seed ω)
  rw [mean_public]
  refine mean_mono _ fun ω _ => le_trans (le_of_eq ?_) ((deal_le fun M a κ => mean Later.law fun z =>
    mean (ideal (shown ω M a z) κ.value) (φ (shown ω M a z) κ)).trans (mean_mono _ fun d _ => ?_))
  · refine congrArg _ (funext fun M => congrArg _ (funext fun a => (mean_comm ..).trans (congrArg _ (funext fun κ => mean_mul ..))))
  · simp only [Begin.begun_eq T N C loads F A valid]
    refine le_trans (mean_mono _ fun z _ => ?_) (mean_comm ..).le
    exact le_trans (mean_mono _ fun I m => (bound _ _ I m).trans (mean_comm ..).le) (mean_comm ..).le
end Graupel.Keygen.Whole.Joins
