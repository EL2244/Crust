import Nunatak.Proof.Near.Step
import Nunatak.Proof.Near.Mix
/-! # The near hop for one attempt

In the detached game, the chance that attempt `τ` is never opened and the forgery is near it is at most the chance that
`nearTest` accepts a true sample. The masks of attempt `τ` are drawn at the start (`mean_detached_mix`), and then the two
runs agree until attempt `τ` is opened (`twin_step`), after which the event is false. With the count on a uniform sample,
the chance is at most one term of MLWE at the masks' distribution plus `count`. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- The true sample `A m - m'` for the masks `β`. -/
def sampleOf (A : Mat) (β : Masks) : Vec 6 Fq := image A (maskOf (β.1, β.2, 0), -mask'Of (β.1, β.2, 0))

/-- **The two runs, for one key.** -/
theorem near_run_le (H : Bytes → Out) (expandA : Rho → Mat) (N τ : ℕ) (a : Rho × Mat) (s : Pair) (p : Run) :
    mean (lawWith (host H (PK.of a (image a.2 s)) (detachedAnswer (.plain H expandA) N a.2 s)) p State.empty)
        (fun r => nearLast H (PK.of a (image a.2 s)) a.2 τ r.1 r.2) ≤
      mean (unif Masks) fun β => mean (lawWith (host H (PK.of a (image a.2 s))
        (probeAnswer (.plain H expandA) N a s (sampleOf a.2 β) τ)) p State.empty)
          (fun r => mean (law (nearFin H (PK.of a (image a.2 s)) a.2 (sampleOf a.2 β) τ r)) ind) := by
  rw [mean_detached_mix H expandA N τ _ a.2 s p State.empty]
  refine mean_mono _ fun β _ => ?_
  exact mean_lawWith_rel_le (Rel := Twin τ a.2 (sampleOf a.2 β)) (Dead := fun st => st.Opened τ)
    (fun x s₁ s₂ tw => twin_step H expandA N τ a s β _ _ (fun _ => rfl) x s₁ s₂ tw)
    (fun x st h r hr => (host_grows H _ _ x st r hr).opened h)
    (fun r h => nearLast_opened H _ r.1 h) (fun r => nearLast_le_one H _ r.1 r.2)
    (fun o s₁ s₂ tw => twin_last H _ o tw) p twin_empty

/-- `nearTest` on one sample, as a mean over the run. -/
theorem nearTest_mean (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)) (τ : ℕ)
    (a : Rho × Mat) (b : Vec 6 Fq) :
    mean (law (nearTest (.plain H expandA) N B τ a b)) ind = mean Stock.key fun s =>
      mean (lawWith (host H (PK.of a (image a.2 s)) (probeAnswer (.plain H expandA) N a s b τ)) (B (a, image a.2 s))
        State.empty) fun r => mean (law (nearFin H (PK.of a (image a.2 s)) a.2 b τ r)) ind := by
  rw [nearTest_eq]
  refine (congrArg (mean · ind) ((Gyre.Online.law_bind _ _).trans
    (congrArg (fun q => PMF.bind q _) (Gyre.Online.law_sample Stock.key)))).trans ?_
  rw [mean_bind]
  exact congrArg _ (funext fun s => runOf_law H expandA B a s _ _ ind)

/-- **The near event against a true sample.** -/
theorem nearMass_le_real (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)) (τ : ℕ) :
    nearMass H expandA N B τ ≤ law (do
      let a ← (World.plain H expandA).matrix
      nearTest (.plain H expandA) N B τ a (image a.2 (← sample maskKey))) True := by
  have e1 : law (do
      let a ← (World.plain H expandA).matrix
      nearTest (.plain H expandA) N B τ a (image a.2 (← sample maskKey))) =
      (law (World.plain H expandA).matrix).bind fun a => (unif Masks).bind fun β =>
        law (nearTest (.plain H expandA) N B τ a (sampleOf a.2 β)) := by
    refine (Gyre.Online.law_bind _ _).trans (congrArg _ (funext fun a => ?_))
    refine (Gyre.Online.law_bind _ _).trans ?_
    refine (congrArg (fun q => PMF.bind q _) (Gyre.Online.law_sample maskKey)).trans ?_
    rw [maskKey, PMF.monad_map_eq_map, PMF.bind_map]
    rfl
  rw [e1, ← mean_ind_true, mean_bind]
  unfold nearMass
  refine mean_mono _ fun a _ => ?_
  rw [mean_bind]
  calc _ ≤ mean Stock.key fun s => mean (unif Masks) fun β => mean (lawWith (host H (PK.of a (image a.2 s))
          (probeAnswer (.plain H expandA) N a s (sampleOf a.2 β) τ)) (B (a, image a.2 s)) State.empty)
            (fun r => mean (law (nearFin H (PK.of a (image a.2 s)) a.2 (sampleOf a.2 β) τ r)) ind) :=
        mean_mono _ fun s _ => near_run_le H expandA N τ a s _
    _ = _ := by
        rw [mean_comm]
        exact congrArg _ (funext fun β => (nearTest_mean H expandA N B τ a _).symm)

/-- **One attempt's term.** -/
theorem nearMass_toReal_le (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)) (τ : ℕ) :
    (nearMass H expandA N B τ).toReal ≤ (World.plain H expandA).mlwe maskKey (nearTest (.plain H expandA) N B τ) + count := by
  have h1 := nearTest_unif (.plain H expandA) N B τ
  have h2 : (nearMass H expandA N B τ).toReal ≤ (World.plain H expandA).Pr (do
      let a ← (World.plain H expandA).matrix
      nearTest (.plain H expandA) N B τ a (image a.2 (← sample maskKey))) :=
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) (nearMass_le_real H expandA N B τ)
  have h3 : (World.plain H expandA).mlwe maskKey (nearTest (.plain H expandA) N B τ) =
      (World.plain H expandA).Pr (do
        let a ← (World.plain H expandA).matrix
        nearTest (.plain H expandA) N B τ a (image a.2 (← sample maskKey))) -
      (World.plain H expandA).Pr (do
        let a ← (World.plain H expandA).matrix
        nearTest (.plain H expandA) N B τ a (← sample (unif _))) := rfl
  linarith
end Nunatak
