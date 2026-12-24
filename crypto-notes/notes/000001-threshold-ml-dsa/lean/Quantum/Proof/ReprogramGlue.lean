import Quantum.Proof.ReprogramGlueWalk
import Quantum.Proof.ReprogramGlueReal
import Quantum.Proof.ReprogramGlueHost
import Quantum.Proof.BaseServe
import Common.Oracle
import Common.Prog
/-! # From trees to the rules on relays into ReprogramMany -/
noncomputable section
namespace Quantum.Reset
open Classical Common MeasureTheory
open scoped ENNReal
variable {Q X D Y Ω : Type} {R : Q → Type} [Fintype Y] [Nonempty Y]

omit [Fintype Y] [Nonempty Y] in
/-- The bounds are linear, so they pass to a mean over side tables. -/
theorem bounds_mean [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {c : Ω → Bool → ℝ≥0∞} {M : Ω → ℝ≥0∞} {s : ℕ}
    {K : Ω → ReprogramMany.Player X D Y Bool} {P : ReprogramMany.Player X D Y Bool} (hc : ∀ b, Measurable (c · b)) (hM : Measurable M)
    (hp : ∀ g, Paths isAsk (K g) P) (h : ∀ g, Bounds (c g) (M g) s (K g)) :
    Bounds (fun b => ∫⁻ g, c g b ∂μ) (∫⁻ g, M g ∂μ) s P := fun b t ht => by
  have lin (u v : ℝ≥0∞) (k : ∀ g, c g b ≤ c g (!b) + u + s * M g * v) :
      ∫⁻ g, c g b ∂μ ≤ ∫⁻ g, c g (!b) ∂μ + u + s * (∫⁻ g, M g ∂μ) * v := by
    refine (lintegral_mono k).trans (le_of_eq ?_)
    rw [lintegral_add_left ((hc _).add_const _), lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
      mul_one, lintegral_mul_const _ (hM.const_mul _), lintegral_const_mul _ hM]
  refine ⟨fun m hm => lin _ _ fun g => (h g b t ht).1 m (calls_of_paths (hp g) hm), lin _ _ fun g => (h g b t ht).2.1,
    fun m ε hs => (lintegral_mono fun g => (h g b t ht).2.2 m ε (sets_of_paths (hp g) hs)).trans (le_of_eq ?_)⟩
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ ((hc _).add_const _), lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
/-- The bounds for the player that a relay makes of a shadow. -/
theorem player_bounds (br : Bridge) (co : BridgeCounts) (tr : ∀ X, TreeOn X) (A : Attacker Unit Q R Bool) {o j q d h k n}
    (hA : A.Caps o j q d h) (W : Relay R (ReprogramMany.Call.Reply (X := X) (S := D) Y)) (fit : W.Fits o isAsk isAsk (A.shadow ()) k n) :
    Bounds (fun b => hit b (W.run (A.shadow ())) id) (masses (W.run (A.shadow ())) fun _ => none) (j * k * q + (n + k * h))
      (W.run (A.shadow ())) := by
  obtain ⟨Ω, _, μ, _, T, hT, hm⟩ := br Q _ Bool R _ A W o isAsk _ k q d h fit.1 hA fun f hf => ⟨j, hf⟩
  have key := bounds_mean μ (c := fun g b => hit b ((T g).shadow A.start) id)
    (M := fun g => masses ((T g).shadow A.start) fun _ => none) (s := j * k * q + (n + k * h)) (K := fun g => (T g).skel)
    (fun b => by simp only [hit_mean]; exact (hm _ _ _ _).1) (by simp only [masses_mean_zero]; exact (hm _ _ _ _).1)
    (fun g => (hT g).2.1) fun g => tr X D Y Bool A.S (T g) A.start id (j * k) q d (n + k * h) hA.1
      (co.2 _ _ _ _ _ _ _ _ _ _ ((hT g).1.mono (fun f' ⟨f, s, v, hf, e⟩ => e ▸ co.1 _ _ _ _ _ W o isAsk j k f s v fit.1 hf)
        le_rfl le_rfl le_rfl) ((hT g).2.2 _ _ fit))
  simp only [hit_mean, masses_mean_zero] at key ⊢
  simp only [(hm _ _ _ _).2]
  exact key
theorem hit_ne_top (b : Bool) (P : ReprogramMany.Player X D Y Bool) : hit b P id ≠ ⊤ := by
  rw [hit_id]; exact PMF.apply_ne_top _ _
theorem chance_eq (b : Bool) (P : ReprogramMany.Player X D Y Bool) : ReprogramMany.chance b P = (hit b P id).toReal := by
  rw [hit_id]; rfl
/-- A linear bound in extended numbers, read in real numbers. -/
theorem real_of {a b M : ℝ≥0∞} {u v P : ℝ} {s : ℕ} (hb : b ≠ ⊤) (hu : 0 ≤ u) (hv : 0 ≤ v) (hP : 0 ≤ P) (hM : M ≤ .ofReal P)
    (h : a ≤ b + .ofReal u + s * M * .ofReal v) : a.toReal ≤ b.toReal + u + s * P * v := by
  have e : b + .ofReal u + s * .ofReal P * .ofReal v = .ofReal (b.toReal + u + s * P * v) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) hu, ENNReal.ofReal_toReal hb,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (e ▸ by gcongr))
theorem gap_of {P : ReprogramMany.Player X D Y Bool} {s m : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (h : Bounds (fun b => hit b P id) (masses P fun _ => none) s P) (hm : Law.Calls isSet P m)
    (hM : masses P (fun _ => none) ≤ .ofReal w) :
    |ReprogramMany.chance false P - ReprogramMany.chance true P| ≤ min (√(m * s * w) + s * w / 2) (√(s * w) + 2 * (s * w)) := by
  have one (b : Bool) : ReprogramMany.chance b P - ReprogramMany.chance (!b) P ≤ min (√(m * s * w) + s * w / 2) (√(s * w) + 2 * (s * w)) := by
    rw [chance_eq, chance_eq, mul_assoc]
    exact le_min (with_count (by positivity) (by positivity) fun t ht =>
        real_of (hit_ne_top _ _) (by positivity) (by positivity) hw hM ((h b t ht).1 m hm))
      (no_count (by positivity) fun t ht => real_of (hit_ne_top _ _) ht.le (by positivity) hw hM (h b t ht).2.1)
  exact abs_sub_le_iff.2 ⟨one false, one true⟩
theorem near_of {P : ReprogramMany.Player X D Y Bool} {M} {s m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : Bounds (fun b => hit b P id) M s P) (hs : ReprogramMany.Sets (.ofReal ε) P m) (b : Bool) :
    Near (ReprogramMany.chance b P) (ReprogramMany.chance (!b) P) √(s * m * ε) (s * m * ε) := by
  rw [chance_eq, chance_eq]
  refine root_form (by positivity) (by positivity) fun t ht => ENNReal.toReal_le_of_le_ofReal (by positivity)
    (((h b t ht).2.2 m _ hs).trans (le_of_eq ?_))
  symm
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + t),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + 1 / t), ENNReal.ofReal_add (by positivity) (by positivity : 0 ≤ s * m * ε),
    ENNReal.ofReal_toReal (hit_ne_top _ _), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ s * m),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ s), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
theorem glue : Glue := fun br co tr => by
  refine ⟨fun Q R A o j q d h hA k n m P hP X D Y _ _ W fit hm hM => ?_,
    fun Q R A o j q d h hA k n m ε hε X D Y _ _ W fit hs => ?_⟩
  · have := gap_of hP (player_bounds br co tr A hA W fit) hm hM
    rw [← mul_assoc 2] at this
    simpa only [Nat.cast_add, Nat.cast_mul] using this
  · have key := near_of hε (player_bounds br co tr A hA W fit) hs
    simp only [Nat.cast_add, Nat.cast_mul] at key
    exact ⟨key false, key true⟩
end Quantum.Reset
