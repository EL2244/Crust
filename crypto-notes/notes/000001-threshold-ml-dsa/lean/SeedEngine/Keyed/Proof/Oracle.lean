import SeedEngine.Keyed.Proof.Streams
import SeedEngine.Keyed.Proof.Guess
/-! The keyed function as an oracle. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type}

/-- The host of a run on fixed streams. -/
def hostOn (X : G.Profile) (S : Finset G.Sets) (F : K.Fn) (g : K.Streams) :
    (c : KCall K) → (G.Real × Option K.Named) × G.oracle.σ → PMF (KCall.Ans K c × (G.Real × Option K.Named) × G.oracle.σ) :=
  under G.oracle.answer fun c s => (opened X S F c s).via (answering g)

theorem mean_runOn (F : K.Fn) (g : K.Streams) (B : K.Holder α) (φ : α → ℝ≥0∞) :
    mean (runOn X S F g B) φ =
      mean (lawWith (hostOn X S F g) B ((.first (Classical.arbitrary _), none), fun _ => none)) fun r => φ r.1 := by
  rw [runOn, exposed, via_map, via_serve, Env.mean_law]
  exact (mean_pure _ _).trans ((mean_lawWith_map _ _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ _))

/-- Under a function with planted answers, the run on its streams is the run on these answers. -/
theorem runOn_planted (F : K.Fn) (k : K.Keys) (g : K.Streams) (B : K.Holder α) :
    runOn X S (planted F K.keyOf (hiddenKeys S) k g) (fun l => planted F K.keyOf (hiddenKeys S) k g (k (K.keyOf l)) l) B =
      runOn X S F g B := by
  have e₁ : exposed X S (planted F K.keyOf (hiddenKeys S) k g) B = exposed X S F B :=
    exposed_fn (fun κ l h => if_neg fun e => h (by convert e.1)) B
  have e₂ := exposed_congr (X := X) (S := S) F (g := fun l => planted F K.keyOf (hiddenKeys S) k g (k (K.keyOf l)) l) (g' := g)
    (fun l h => if_pos ⟨by convert h, rfl⟩) B
  rw [runOn, runOn, e₁, e₂]

theorem toStreamsOracle : ToStreamsOracle := by
  intro G _ X K S α A n hn
  have pos : (0 : ℝ) < Fintype.card K.Key := by exact_mod_cast Fintype.card_pos
  refine (statDist_le_iff (by positivity)).2 (excess_le_of_means fun φ hφ => ?_)
  rw [ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  simp only [atRandom, keyed, unkeyed, mean_bind]
  rw [mean_comm]
  have plant (k : K.Keys) := mean_planted K.keyOf (hiddenKeys S) k fun F : K.Fn =>
    mean (runOn X S F (fun l => F (k (K.keyOf l)) l) (A.via (answering fun y : K.Key × K.Label => F y.1 y.2))) φ
  simp only [plant, runOn_planted]
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun F _ => ?_
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun g _ => ?_
  simp only [mean_runOn]
  have := guess F K.keyOf (hiddenKeys S) g (hostOn X S F g) hn ((.first (Classical.arbitrary _), none), fun _ => none)
    (φ := fun r => φ r.1) fun r => hφ r.1
  rwa [unif_irrel _ (inferInstanceAs (Fintype K.Keys)) _ inferInstance] at this

end SeedEngine.Keyed.Proof
