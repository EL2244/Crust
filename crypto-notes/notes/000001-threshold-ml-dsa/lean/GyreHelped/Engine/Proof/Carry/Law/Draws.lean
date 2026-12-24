import GyreHelped.Engine.Proof.Carry.Sum
/-! # The middle game's draws

The middle game's draws are uniform values of finite types. Read through their maps, the key's secret has the key distribution of
ML-DSA-65, and the values of the hand-offs have the law of the bare layer's. So a mean over the middle game's draws is a mean over
the seed `ρ`, the secret, the honest holders' keys, the hand-offs' values and the simulator's table, in the order in which the bare
layer and the simulator draw them (`mean_draws`). -/
noncomputable section
namespace GyreHelped.Engine.MidLaw
open Classical Function Common
open scoped ENNReal

variable {α β : Type}
theorem mean_seq (l : PMF α) (f : α → PMF β) (φ : β → ℝ≥0∞) : mean (l >>= f) φ = mean l fun a => mean (f a) φ := mean_bind _ _ _
theorem mean_fmap (f : α → β) (l : PMF α) (φ : β → ℝ≥0∞) : mean (f <$> l) φ = mean l fun a => φ (f a) := mean_map _ _ _
theorem mean_ret (a : α) (φ : α → ℝ≥0∞) : mean (pure a : PMF α) φ = φ a := mean_pure _ _

/-- The secret of a uniform key draw has the key distribution. -/
theorem mean_key (φ : Pair → ℝ≥0∞) : mean (unif KeyDraw) (fun k => φ k.secret) = mean Stock.key φ := by
  simp only [Stock.key, boxInt, mean_seq, mean_fmap, mean_ret]
  exact mean_unif_prod _
/-- A uniform draw of the circuit gives the values of one hand-off. -/
theorem map_draw (hD : Circuit.Draws) : (unif Circuit.Draw).map toBareDraw = Bare.drawLaw := by
  refine ext_mean fun φ => ?_
  have e := congrArg (mean · fun y => φ (y.1, y.2.2, y.2.1)) hD
  simp only [mean_map, mean_seq, mean_ret] at e
  simp only [mean_map, Bare.drawLaw, mean_seq, mean_ret]
  exact e.trans (mean_congr _ fun xi _ => mean_comm _ _ _)
theorem mean_each_map (n : ℕ) (l : PMF α) (f : α → β) (φ : (Fin n → β) → ℝ≥0∞) :
    mean (each n fun _ => l) (fun v => φ fun i => f (v i)) = mean (each n fun _ => l.map f) φ := by
  induction n with
  | zero => exact (mean_ret _ _).trans ((congrArg φ (Subsingleton.elim _ _)).trans (mean_ret _ _).symm)
  | succ n ih =>
    simp only [each_succ, mean_seq, mean_ret, mean_map]
    refine mean_congr _ fun a _ => (mean_congr _ fun v _ => congrArg φ ?_).trans (ih fun v => φ (Fin.cons (f a) v))
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
/-- Uniform draws of the circuit give the values of `n` hand-offs. -/
theorem mean_hand (hD : Circuit.Draws) (n : ℕ) (φ : (Fin n → Bare.Draw) → ℝ≥0∞) :
    mean (unif (Fin n → Circuit.Draw)) (fun δ => φ fun k => toBareDraw (δ k)) = mean (Bare.draws n) φ := by
  rw [unif_pi, mean_each_map, map_draw hD]
  rfl

/-- A mean over the middle game's draws, in the order of the bare layer's draws and then the simulator's. -/
theorem mean_draws {p : Setup} {L : Layer.LockField} (hD : Circuit.Draws) (n : ℕ)
    (φ : Table p L → Rho → Pair → (Fin p.N → Fin L.ℓ → L.F) → (Fin n → Bare.Draw) → ℝ≥0∞) :
    mean (unif (Draws p L n)) (fun x => φ x.1 x.2.1 x.2.2.1.secret x.2.2.2.1 fun k => toBareDraw (x.2.2.2.2 k)) =
      mean (unif Rho) fun ρ => mean Stock.key fun sk => mean (unif (Fin p.N → Fin L.ℓ → L.F)) fun K₀ =>
        mean (Bare.draws n) fun hs => mean (unif (Table p L)) fun ω => φ ω ρ sk K₀ hs := by
  rw [mean_unif_prod, mean_comm, mean_unif_prod]
  refine mean_congr _ fun ρ _ => ?_
  rw [mean_unif_prod, ← mean_key]
  refine mean_congr _ fun k _ => ?_
  rw [mean_unif_prod]
  refine mean_congr _ fun K₀ _ => ?_
  exact mean_hand hD n fun hs => mean (unif (Table p L)) fun ω => φ ω ρ k.secret K₀ hs
end GyreHelped.Engine.MidLaw
