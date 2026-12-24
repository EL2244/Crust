import RobustTools.Proof.BatchFromSteps
/-! The last hop, and the claim on batches from its three hops. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}

variable (E) in
/-- The answers of an environment beside the hashes of tallies and locks. -/
def both {Q : Type} {R : Q → Type} (W : Env Q R) : (c : Q ⊕ E.Hash) → W.σ × (E.Hash → Option G.Dg) →
    PMF (Two R (fun _ => G.Dg) c × W.σ × (E.Hash → Option G.Dg)) := (E.beside W).answer

theorem beside_left {Q α : Type} {R : Q → Type} (W : Env Q R) (p : Prog Q R α) (s : W.σ) (T : E.Hash → Option G.Dg)
    (φ : α × W.σ × (E.Hash → Option G.Dg) → ℝ≥0∞) :
    mean (lawWith (both E W) (p.via fun c => call (R := Two R fun _ : E.Hash => G.Dg) (.inl c)) (s, T)) φ =
      mean (lawWith W.answer p s) fun r => φ (r.1, r.2, T) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => simp only [via_pure, mean_lawWith_pure]
  | hs β l k ih => simp only [via_bind, via_sample, mean_lawWith_sample_seq, ih]
  | hc x k ih =>
    rw [via_bind, via_call, mean_lawWith_call_seq, mean_lawWith_call_seq]
    exact (mean_map ..).trans (mean_congr _ fun r _ => ih r.1 r.2)

/-- The private hashes may stand below the simulator of the wider engine. -/
theorem aside_below {α : Type} (p : Hi E α) (x : G.Sim × Aux G) (s : (func X M).σ) (T : E.Hash → Option G.Dg) (φ : α → ℝ≥0∞) :
    mean (lawWith (func X M).answer ((p.serve (Common.keeps fun _ => unif G.Dg) T).serve (plusFront E.entry X M) x) s) (fun r => φ r.1.1.1) =
      mean (lawWith (both E (func X M)) (p.serve (lowerSim E X M) x) (s, T)) fun r => φ r.1.1 := by
  induction p using Prog.induction_do generalizing x s T with
  | hp a => simp only [serve_pure, mean_lawWith_pure]
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, ih]
  | hc c k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    rcases c with c | z
    · simp only [Common.keeps, lowerSim, serve_map, serve_call, mean_lawWith_map]
      exact (mean_congr _ fun r _ => ih r.1.1 r.1.2 r.2 T).trans (beside_left _ _ s T _).symm
    · simp only [Common.keeps, lowerSim, mean_lawWith_map, lawWith_call, both, Extra.beside, Env.random, mean_map]
      rcases e : T z with _ | v
      · simp only [serve_map, serve_sample, mean_lawWith_map, mean_lawWith_sample, mean_map]
        exact mean_congr _ fun v _ => ih v x s _
      · simp only [serve_pure, mean_lawWith_pure, mean_pure]; exact ih v x s T

theorem fromLayer : FromLayer := fun G _ E X M fine α A => ext_mean fun φ => by
  have first : Over Rel (Mem.start, simFirst E, False) (Sim₀, Aux.start) ((Mem.start, simFirst E) : E.Mem × E.Sim) :=
    ⟨rfl, rfl, rfl, fun n => by simp [Aux.start, simFirst], nofun⟩
  have par := Par.serve (par_front (X := X) (hash := fun z => hi (.hash z)) (ask := fun z => lo (.inr (.hash z))) serve_hash
    (hash' := fun z => call (R := Two Plus.Ans fun _ => G.Dg) (.inr z)) (ask' := fun z => call (R := Two (Both.Ans G) fun _ => G.Dg) (.inr z))
    (fun z s => serve_call ..) (alike (X := X) (M := M) fine.ok) True) A first
  simp only [runIdeal, Extra.ideal, Env.law, mean_map, mean_bind, layered, aside, serve_map, mean_lawWith_map]
  refine Eq.trans (mean_congr _ fun s _ => ?_) (mean_map (func X M).start (·, fun _ : E.Hash => (none : Option G.Dg)) _).symm
  refine (aside_below (E := E) _ _ s _ fun r : α × E.Mem × Lay E => φ (r.1, r.2.2.2)).trans (par.mean_eq _ ?_ _)
  intro a b s e
  exact congrArg φ (Prod.ext e.1 (congrArg Prod.snd e.2.2.1 :))

theorem bound_ne_top (one : 1 ≤ E.least) (n : Committing.Counts) (a b : ℕ) : E.commits.bound n + E.locks.bound a b ≠ ⊤ := by
  have k : (E.commits.least : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by show E.least ≠ 0; omega)
  have c (β : Type) [Fintype β] [Nonempty β] : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have := c E.commits.Salt; have := c E.commits.Dg; have := c E.locks.Seed; have := c E.locks.Dg
  unfold Committing.bound Locking.bound
  finiteness

end RobustTools.Proof.Batch
namespace RobustTools.Proof
open Common Batch
open scoped ENNReal Classical

theorem batches_of (h₁ : ToLayer) (h₂ : Across) (h₃ : FromLayer) : Batches := by
  intro G _ _ _ E ok X M hX robust one least link hl α A N hN
  have fine : Fine E X M := ⟨ok, hX, robust, one, least, ‹_›, ‹_›⟩
  have pos := SeedEngine.Proof.Game.bound_nonneg (X := X) (N.engine G) E.least link
  refine (statDist_le_iff (add_nonneg pos ENNReal.toReal_nonneg)).2 (excess_le_of_means fun g hg => ?_)
  rw [ENNReal.ofReal_add pos ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (bound_ne_top one _ _ _), ← add_assoc]
  refine (h₁ G E X M fine α A N hN g hg).trans (add_le_add ?_ le_rfl)
  refine (h₂ G E X M fine link hl α A N hN (fun r => if r.2 then 1 else g r.1) fun r => ?_).trans (add_le_add (le_of_eq ?_) le_rfl)
  · split_ifs; exacts [le_rfl, hg _]
  · have := congrArg (mean · fun r : α × Prop => if r.2 then 1 else g r.1) (h₃ G E X M fine α A)
    simpa only [mean_map, if_false] using this

end RobustTools.Proof
