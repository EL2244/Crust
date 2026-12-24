import Graupel.Keygen.Whole.Proof.Start.Choice
import Graupel.Keygen.Whole.Proof.Start.Coin
import Graupel.Keygen.Whole.Proof.Start.Tables
/-! # Key generation: the ideal game up to the choice of the reduction -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold
open Checks (Bits Weights)
open IdealKeygen (tiedKeys forgeTied hide)
open Tamper (Short)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep Short phi standIn prepare
namespace Start

/-! ## The public values -/
/-- The draws of the reduction for the other coins and the streams. -/
abbrev Later := (Fin 4 → Coin) × Bits × Weights layout × (Form → Moulin.F)
def Later.law : PMF Later := do pure (← unif _, ← unif _, ← unif _, ← unif _)
def shown (ω : Coin) (M : Mat) (a : Halves) (z : Later) : Public := ⟨update z.1 0 ω, M, a, z.2.1, z.2.2.1, z.2.2.2⟩
theorem mean_public (G : Public → ℝ≥0∞) : mean Public.law G = mean (unif Coin) fun ω => mean (unif Mat) fun M =>
    mean (unif Halves) fun a => mean Later.law fun z => G (shown ω M a z) := by
  simp only [Public.law, mean_bind', mean_pure', Later.law]
  rw [unif_pi, mean_each_update _ 0, ← unif_pi]
  refine congrArg _ (funext fun ω => (mean_comm ..).trans (congrArg _ (funext fun M => mean_comm ..)))

/-! ## The dealer -/
/-- The draws of the dealer after the two seeds. -/
structure Deal where (M : Mat) (a : Halves) (κ : Made) (Γ : Gamma) (w : Fin 3 → Parts) (b : Halves)
def Deal.law : PMF Deal := do
  let M ← unif Mat; let a ← unif rowsSk.R; let a' ← unif rowsOk.R
  let s ← testedKey; let Γ ← roundedGamma (gammaCentre s); let g ← each 5 fun _ => lockSecret
  let sk ← rowsSk.secret; let ok ← rowsOk.secret
  let b ← rowsSk.body a sk (payloadSk sk s Γ); let b' ← rowsOk.body a' ok (payloadOk sk s.1 g ok)
  pure ⟨M, (a, a'), ⟨sk.1, ok, g, s⟩, Γ, sk.2, b, b'⟩
def Deal.keys (d : Deal) (ρ seed : Key) : Keys :=
  ⟨⟨⟨ρ, image d.M d.κ.s, seed, d.b.1, d.b.2⟩, d.M, d.a.1, d.a.2⟩, d.κ.s, d.Γ, d.κ.g, (d.κ.sk, d.w), d.κ.ok⟩
def Deal.table (d : Deal) (ρ seed : Key) : Tab Oracle.Ans :=
  update (update (update (fun _ => none) (.expandA ρ) (some d.M)) (.halvesSk seed) (some d.a.1)) (.halvesOk seed) (some d.a.2)
theorem mean_tied {α : Type} (k : Keys → Prog Oracle Oracle.Ans α) (ψ) :
    mean (lawWith (ro Oracle.dist) (tiedKeys seeds >>= k) fun _ => none) ψ = mean (unif Key) fun ρ => mean (seeds ρ) fun seed =>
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
/-- Secrets whose key passes the test have no more mass than in the dealer's draws. -/
theorem tested_le (Y : Made → ℝ≥0∞) : mean Made.law (fun κ => ind (KeyTest κ.s) * Y κ) ≤ mean testedKey fun s =>
    mean (each 5 fun _ => lockSecret) fun g => mean (partsOf sparseTernary) fun sk => mean (coefficientsOf ternary) fun ok =>
      Y ⟨sk, ok, g, s⟩ := by
  have key (X : Pair → ℝ≥0∞) : mean Stock.key (fun s => ind (KeyTest s) * X s) ≤ mean testedKey X := by
    have := mul_mean_given Stock.key KeyTest X
    refine le_trans (le_of_eq ?_) (this.ge.trans (mul_le_of_le_one_left' ?_))
    · exact congrArg _ (funext fun s => by rw [ind, ite_mul, one_mul, zero_mul])
    · rw [← mean_ind]; exact mean_ind_le_one ..
  simp only [Made.law, mean_bind', mean_pure']
  refine le_trans (mean_mono _ fun sk _ => mean_mono _ fun ok _ => mean_mono _ fun g _ => key fun s => Y ⟨sk, ok, g, s⟩) (le_of_eq ?_)
  simp only [mean_comm _ testedKey]
  refine congrArg _ (funext fun s => ?_)
  simp only [mean_comm _ (each 5 fun _ => lockSecret)]
theorem deal_le (Y : Mat → Halves → Made → ℝ≥0∞) :
    (mean (unif Mat) fun M => mean (unif Halves) fun a => mean Made.law fun κ => ind (KeyTest κ.s) * Y M a κ) ≤
      mean Deal.law fun d => Y d.M d.a d.κ := by
  refine le_trans (mean_mono _ fun M _ => ?_) (mean_bind ..).ge
  rw [mean_unif_prod]
  refine le_trans (mean_mono _ fun a _ => ?_) (mean_bind ..).ge
  refine le_trans (mean_mono _ fun a' _ => ?_) (mean_bind ..).ge
  refine (tested_le _).trans (le_of_eq ?_)
  simp only [skSecrets, mean_bind', mean_pure', mean_const]

/-! ## The game -/
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (A : Adversary T N C loads F)
def handle (κ : Keys) : Digest := F.hash (.sharing κ.table.toPublished T N)
def shares (κ : Keys) (a : Fin (T - 1) → RQ) (i : Party) : RQ :=
  ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k
/-- The chance of a win once the dealer has drawn and the reduction has its first coin. -/
def begun (d : Deal) (a : Fin (T - 1) → RQ) (K : Party × Party → Key) (ρ seed : Key) (ω : Coin) : ℝ≥0∞ :=
  let κ := d.keys ρ seed
  mean Later.law fun z => chance T N C F (chosen T N C loads F A (shown ω d.M d.a z) (image d.M d.κ.s))
    (false, (false, κ, config T N C F κ.table (handle T N F κ) (shares T κ a) K), []) (merge (d.table ρ seed) fun _ => none)
theorem game_eq : .ofReal (forgeTied seeds F T N C (fun _ _ _ _ _ => True) (tied T N C loads F A)) =
    mean (unif Key) fun ρ => mean (seeds ρ) fun seed => mean (given (unif Coin) fun ω => ω.bytes 10 = ρ ∧ ω.bytes 12 = seed) fun ω =>
      mean Deal.law fun d => mean (unif _) fun a => mean (unif _) fun K => begun T N C loads F A d a K ρ seed ω := by
  refine (Env.ofReal_pr ..).trans ((Env.law_true ..).trans ((mean_pure ..).trans ((mean_tied ..).trans ?_)))
  refine congrArg _ (funext fun ρ => congrArg _ (funext fun seed => Eq.trans (congrArg _ (funext fun d => ?_)) (mean_comm ..)))
  refine (mean_bind ..).trans (Eq.trans (congrArg _ (funext fun a => ?_)) (mean_comm ..))
  refine (mean_bind ..).trans (Eq.trans (congrArg _ (funext fun K => ?_)) (mean_comm ..))
  refine (mean_aside dist _ (below T N C F) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ (verdict T N F) ind).trans ?_
  refine (chance_sample ..).trans (congrArg _ (funext fun ω => ?_))
  simp only [begun, Later.law, mean_bind', mean_pure']
  iterate 4 refine (chance_sample ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
theorem begun_eq (valid : Valid) (d : Deal) (a K ω) : begun T N C loads F A d a K (ω.bytes 10) (ω.bytes 12) ω =
    let κ := d.keys (ω.bytes 10) (ω.bytes 12)
    mean Later.law fun z => mean (ideal (shown ω d.M d.a z) d.κ.value) fun I => mean Others.law fun R =>
      afterChoice T N C loads F A (shown ω d.M d.a z) d.κ I R (handle T N F κ) (shares T κ a) K := by
  refine congrArg (mean Later.law) (funext fun z => Eq.trans ?_
    (chance_chosen T N C loads F A valid (shown ω d.M d.a z) d.κ d.Γ d.w d.b ..))
  refine congrArg (chance T N C F _ _) ?_
  rw [Deal.table, merge_left, merge_left, merge_left, merge_none]
  rfl
end Start
open Start

theorem idealStart (valid : Valid) : IdealStart := fun T N C loads E F A φ bound => by
  rw [ENNReal.ofReal_mul (by positivity), game_eq]
  refine le_trans ?_ (coin_le fun ρ seed ω => mean Deal.law fun d => mean (unif _) fun a => mean (unif _) fun K =>
    begun T N C loads F A d a K ρ seed ω)
  rw [mean_public]
  refine mean_mono _ fun ω _ => le_trans (le_of_eq ?_) ((deal_le fun M a κ => mean Later.law fun z =>
    mean (ideal (shown ω M a z) κ.value) (φ (shown ω M a z) κ)).trans (mean_mono _ fun d _ => le_mean _ fun a _ => ?_))
  · refine congrArg _ (funext fun M => congrArg _ (funext fun a => (mean_comm ..).trans (congrArg _ (funext fun κ => mean_mul ..))))
  · simp only [begun_eq T N C loads F A valid]
    refine le_trans (mean_mono _ fun z _ => ?_) (mean_comm ..).le
    exact le_trans (mean_mono _ fun I m => (bound _ _ I m _ _).trans (mean_comm ..).le) (mean_comm ..).le
end Graupel.Keygen.Whole
