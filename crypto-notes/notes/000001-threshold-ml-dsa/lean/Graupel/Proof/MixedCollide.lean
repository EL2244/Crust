import Graupel.Proof.MixedRun
import Graupel.Proof.MixedSpec
import Quantum.Proof.LooksRecord
import Quantum.Proof.WalkChainRuleCut
import Quantum.Proof.WalkCollideRule
noncomputable section
open Classical Finset
namespace Graupel.Proof.Mixed
open Quantum Common Common.Walk
open scoped ENNReal
variable {X α T : Type} {Y : X → Type}

theorem collide_linear (c δ N : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) : collide c δ N γ = collide c δ N 1 * γ := by
  simp only [collide, mul_one]
  rw [Real.sqrt_mul' _ hγ, Real.sqrt_mul' _ hγ, ← mul_assoc, ← mul_assoc, ← add_mul, mul_pow, Real.sq_sqrt hγ]
theorem mixed_runs (M : X → ℕ) (r : (x : X) → Fin (M x + 1) → Y x) (f : (x : X) → Y x → T) (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ x x' y', x ≠ x' → ((unif _).map (r x)).toOuterMeasure {y | f x y = f x' y'} ≤ .ofReal γ) (c d n : ℕ) :
    Runs (fun x => (unif _).map (r x)) (Meet f) (fun _ => True) (fun _ => false) c d n 0 (collide c d n γ) := by
  intro F
  let m : (x : X) → ((z : F) → Fin (M z + 1)) → Y x := fun x v => if h : x ∈ F then r x (v ⟨x, h⟩) else r x 0
  have hm : ∀ x ∈ F, (unif _).map (m x) = (unif _).map (r x) := fun x hx => by
    have e : m x = r x ∘ fun v : (z : F) → Fin (M z + 1) => v ⟨x, hx⟩ := funext fun v => dif_pos hx
    rw [e, ← PMF.map_comp, unif_coord (T := fun z : F => Fin (M z + 1)) ⟨x, hx⟩]
  refine ⟨(z : F) → Fin (M z + 1), inferInstance, inferInstance, m, hm, fun B _ t ψ hψ hs hc => ?_⟩
  have key := mixed_run (f := fun (z : F) v => f z (m z v)) t ψ hγ (fun z z' v' hz => chance_le _ hγ (by
    have := hf z z' (m z' v') fun e => hz (Subtype.ext e)
    rwa [← hm z z.2, PMF.toOuterMeasure_map_apply] at this)) hψ hs (fit_all hc)
  refine (Linked.chance_mono ?_ t ψ).trans key
  rintro D ⟨_, ⟨z, v, h, rfl⟩, _, ⟨z', v', h', rfl⟩, ne, e⟩
  exact ⟨(z, v), mem_entries.2 h, (z', v'), mem_entries.2 h', fun e' => ne (congrArg Subtype.val e'), e, trivial, trivial⟩
theorem collideMixed : CollideMixed := by
  intro α Q R A o j q d h hA k n γ hγ i W X T Y ω μ f H hf hH
  have hi : i = ((2 * (j * k) - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (j * k) with e | e
    · have : (j : ℝ) * k = 0 := by exact_mod_cast e
      simp only [i, e, mul_assoc, this]; norm_num
    · have : (1 : ℝ) ≤ j * k := by exact_mod_cast e
      rw [Nat.cast_sub (by omega)]; push_cast
      simp only [i]; rw [max_eq_left (by nlinarith)]; ring
  have one (w) (η : ℝ) (hη : 0 < η) : looked μ (Meet (f w)) (((H w).marked o).run (A.shadow ())) ≤ .ofReal
      (collide ↑((2 * (j * k) - 1) * q + 0) ↑((2 * (j * k) - 1) * d + 0) ↑(n + k * h) (γ + η) + η) := by
    have : Nonempty α := nonempty_of_host (seen μ) (((H w).marked o).run (A.shadow ())) (fun _ => none, ∅)
    obtain ⟨M, r, near, le⟩ := Walk.round μ (Meet (f w)) (((H w).marked o).run (A.shadow ())) (.ofReal η) (ENNReal.ofReal_pos.2 hη)
    rw [ENNReal.ofReal_add (by unfold collide; positivity) hη.le]
    refine le.trans (add_le_add_left ?_ _)
    refine marked_trees A (H w) o o _ _ (fun _ => false) k (j * k) q d h n 0 (fun c u => by cases c <;> simp_all) hA
      (fun _ u => ⟨j, u⟩) (fun _ _ u v => absurd u v) (fun g s v u => bridgeCounts.1 _ _ _ _ _ (H w) o _ j k g s v (hH w).1 u) (hH w)
      ⟨(hH w).1, Walk.calls_none (fun _ => rfl) _⟩ _ _ _ fun t K => ?_
    rw [← looked_recorded]
    refine tree_le (K.recorded_off fun _ _ => rfl) _ (fun x => ?_) _ (meet_mono (f w)) (fun _ => True) (fun _ _ => trivial) _
      (mixed_runs M r (f w) _ (by linarith) (fun x x' y' ne => ?_) _ _ _) _ hA.1
    · rw [PMF.support_map]; exact (Set.toFinite _).image _
    · rw [ENNReal.ofReal_add hγ hη.le]; exact (near x _).trans (add_le_add_left (hf w x x' y' ne) _)
  have hc : ((((2 * (j * k) - 1) * q + 0 : ℕ)) : ℝ) = i * q := by rw [hi]; push_cast; ring
  have hδ : ((((2 * (j * k) - 1) * d + 0 : ℕ)) : ℝ) = i * d := by rw [hi]; push_cast; ring
  have lin {g : ℝ} (p : 0 ≤ g) := collide_linear (i * q) (i * d) (n + k * h) p
  simp only [hc, hδ, Nat.cast_add n, Nat.cast_mul k] at one
  have K0 : 0 < collide (i * q) (i * d) (n + k * h) 1 + 1 := by unfold collide; positivity
  rw [collide_looked ω μ f H o]
  refine le_of_forall_pos_le_add fun ε hε => ENNReal.toReal_le_of_le_ofReal (by unfold collide; positivity) ?_
  refine (ENNReal.tsum_le_tsum fun w => mul_le_mul_right (one w _ (div_pos hε K0)) _).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, lin (by positivity), lin hγ]
  congr 1
  field_simp
  ring
end Graupel.Proof.Mixed
