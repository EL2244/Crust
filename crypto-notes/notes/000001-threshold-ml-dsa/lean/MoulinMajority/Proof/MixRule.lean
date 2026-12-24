import Quantum.Proof.LooksRecord
import Quantum.Proof.WalkChainRuleCut
import Quantum.Proof.WalkCollideRule
import MoulinMajority.Proof.MixRun
open Common.Walk
noncomputable section
open Classical Finset
namespace MoulinMajority.Mix
open Common Common.Walk Quantum
open scoped ENNReal
variable {X α : Type} {Y : X → Type}

theorem mix_runs {T : Type} (M : X → ℕ) (r : (x : X) → Fin (M x + 1) → Y x) (f : (x : X) → Y x → T) (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ x x' y', x ≠ x' → ((unif _).map (r x)).toOuterMeasure {y | f x y = f x' y'} ≤ .ofReal γ) (c d n : ℕ) :
    Runs (fun x => (unif _).map (r x)) (Meet f) (fun _ => True) (fun _ => false) c d n 0 (price c d n γ) := by
  intro F
  let m : (x : X) → ((z : F) → Fin (M z + 1)) → Y x := fun x v => if h : x ∈ F then r x (v ⟨x, h⟩) else r x 0
  have hm : ∀ x ∈ F, (unif _).map (m x) = (unif _).map (r x) := fun x hx => by
    have e : m x = r x ∘ fun v : (z : F) → Fin (M z + 1) => v ⟨x, hx⟩ := funext fun v => dif_pos hx
    rw [e, ← PMF.map_comp, unif_coord (T := fun z : F => Fin (M z + 1)) ⟨x, hx⟩]
  refine ⟨(z : F) → Fin (M z + 1), inferInstance, inferInstance, m, hm, fun B _ t ψ hψ hs hc => ?_⟩
  have key := run_bound _ _ _ _ t ψ (fun (z : F) v => f z (m z v)) γ c d n hγ (fun z z' v' hz => chance_le _ hγ (by
    have := hf z z' (m z' v') fun e => hz (Subtype.ext e)
    rwa [← hm z z.2, PMF.toOuterMeasure_map_apply] at this)) hψ hs hc
  refine le_of_eq_of_le (congrArg _ (funext fun D => propext ⟨?_, ?_⟩)) key
  · rintro ⟨_, ⟨z, v, h, rfl⟩, _, ⟨z', v', h', rfl⟩, ne, e⟩
    exact ⟨(z, v), by simpa [entries] using h, (z', v'), by simpa [entries] using h', fun e' => ne (congrArg Subtype.val e'), e⟩
  · rintro ⟨⟨z, v⟩, h, ⟨z', v'⟩, h', ne, e⟩
    exact ⟨_, ⟨z, v, by simpa [entries] using h, rfl⟩, _, ⟨z', v', by simpa [entries] using h', rfl⟩,
      fun e' => ne (Subtype.ext e'), e⟩
theorem mix_one_looks {Q T : Type} {R : Q → Type} (A : Attacker Unit Q R α) (o : Q → Bool) (j q d h k n : ℕ)
    (hA : A.Caps o j q d h) (μ : (x : X) → PMF (Y x)) (f : (x : X) → Y x → T) (γ η : ℝ) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hf : ∀ x x' y', x ≠ x' → (μ x).toOuterMeasure {y | f x y = f x' y'} ≤ .ofReal γ)
    (W : Relay R fun c : Probe X => Y c.point) (a : Probe X → Bool) (ha : ∀ c, a c → c matches .ask _)
    (hW : W.Fits o a (fun _ => true) (A.shadow ()) k n) :
    looked μ (Meet f) ((W.marked o).run (A.shadow ())) ≤
      .ofReal (price ↑((2 * (j * k) - 1) * q + 0) ↑((2 * (j * k) - 1) * d + 0) ↑(n + k * h) (γ + η) + η) := by
  have : Nonempty α := nonempty_of_host (seen μ) ((W.marked o).run (A.shadow ())) (fun _ => none, ∅)
  obtain ⟨M, r, near, le⟩ := Walk.round μ (Meet f) ((W.marked o).run (A.shadow ())) (.ofReal η) (ENNReal.ofReal_pos.2 hη)
  have hg : 0 ≤ γ + η := by linarith
  rw [ENNReal.ofReal_add (by unfold price; positivity) hη.le]
  refine le.trans (add_le_add_left ?_ _)
  refine marked_trees A W o o _ a (fun _ => false) k (j * k) q d h n 0 ha hA (fun _ u => ⟨j, u⟩) (fun _ _ u v => absurd u v)
    (fun g s v u => bridgeCounts.1 _ _ _ _ _ W o a j k g s v hW.1 u) hW ⟨hW.1, Walk.calls_none (fun _ => rfl) _⟩ _ _ _ fun t H => ?_
  rw [← looked_recorded]
  refine tree_le (H.recorded_off fun _ _ => rfl) _ (fun x => ?_) _ (meet_mono f) (fun _ => True) (fun _ _ => trivial) _
    (mix_runs M r f _ hg (fun x x' y' ne => ?_) _ _ _) _ hA.1
  · rw [PMF.support_map]; exact (Set.toFinite _).image _
  · rw [ENNReal.ofReal_add hγ hη.le]; exact (near x _).trans (add_le_add_left (hf x x' y' ne) _)
theorem mix_looks : ∀ α, Quantum.Each α fun o p j q d h => ∀ (k n : ℕ) (γ : ℝ), 0 ≤ γ → let i := max (2 * j * k - 1) 0
    Collide.Resists o p k n γ (price (i * q) (i * d) (n + k * h) γ) := by
  intro α Q R A o j q d h hA k n γ hγ i W X T Y ω μ f H hf hH
  have hi : i = ((2 * (j * k) - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (j * k) with e | e
    · have : (j : ℝ) * k = 0 := by exact_mod_cast e
      simp only [i, e, mul_assoc, this]; norm_num
    · have : (1 : ℝ) ≤ j * k := by exact_mod_cast e
      rw [Nat.cast_sub (by omega)]; push_cast
      simp only [i]; rw [max_eq_left (by nlinarith)]; ring
  set c : ℝ := i * q
  set δ : ℝ := i * d
  set N : ℝ := n + k * h
  have hc : ((((2 * (j * k) - 1) * q + 0 : ℕ)) : ℝ) = c := by simp only [c, hi]; push_cast; ring
  have hδ : ((((2 * (j * k) - 1) * d + 0 : ℕ)) : ℝ) = δ := by simp only [δ, hi]; push_cast; ring
  have hN : ((n + k * h : ℕ) : ℝ) = N := by simp only [N]; push_cast; ring
  have c0 : 0 ≤ c := hc ▸ Nat.cast_nonneg _
  have N0 : 0 ≤ N := hN ▸ Nat.cast_nonneg _
  set K : ℝ := (8 * √(2 * δ * c) + √(6 * N)) ^ 2 * (c + N) + 1 with hK
  have K0 : 0 < K := by positivity
  rw [collide_looked ω μ f H o]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : price c δ N (γ + ε / K) + ε / K = price c δ N γ + ε := by
    have : ε / K * K = ε := div_mul_cancel₀ ε K0.ne'
    unfold price; rw [hK] at this ⊢; linear_combination this
  have pos : 0 ≤ price c δ N γ + ε := by unfold price; positivity
  refine ENNReal.toReal_le_of_le_ofReal pos ?_
  calc _ ≤ ∑' w, ω w * ENNReal.ofReal (price c δ N γ + ε) := ENNReal.tsum_le_tsum fun w => mul_le_mul_right (by
        have := mix_one_looks A o j q d h k n hA μ (f w) γ (ε / K) hγ (div_pos hε K0) (hf w) (H w) _
          (fun c u => by cases c <;> simp_all) (hH w)
        rwa [hc, hδ, hN, e] at this) _
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end MoulinMajority.Mix
