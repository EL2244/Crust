import Quantum.Hybrid.Proof.Three
import Quantum.Proof.LooksTop
import Quantum.Textbook.Proof.Relay
/-! # From finite runs to the rule, its shape and its textbook form -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Quantum Compressed Quantum.Hybrid
open scoped ENNReal
variable {X α : Type} {Y : X → Type}

theorem hybrid_runs {T : Type} (M : X → ℕ) (r : (x : X) → Fin (M x + 1) → Y x) (f : (x : X) → Y x → T) (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ x x' y', x ≠ x' → ((unif _).map (r x)).toOuterMeasure {y | f x y = f x' y'} ≤ .ofReal γ) (c d n : ℕ) :
    Runs (fun x => (unif _).map (r x)) (Meet f) (fun _ => True) (fun _ => false) c d n 0 (factor c d n * γ) := by
  intro F
  let m : (x : X) → ((z : F) → Fin (M z + 1)) → Y x := fun x v => if h : x ∈ F then r x (v ⟨x, h⟩) else r x 0
  have hm : ∀ x ∈ F, (unif _).map (m x) = (unif _).map (r x) := fun x hx => by
    have e : m x = r x ∘ fun v : (z : F) → Fin (M z + 1) => v ⟨x, hx⟩ := funext fun v => dif_pos hx
    rw [e, ← PMF.map_comp, unif_coord (T := fun z : F => Fin (M z + 1)) ⟨x, hx⟩]
  refine ⟨(z : F) → Fin (M z + 1), inferInstance, inferInstance, m, hm, fun B _ t ψ hψ hs hc => ?_⟩
  have key := hybrid_run (f := fun (z : F) v => f z (m z v)) t ψ hγ (fun z z' v' hz => chance_le _ hγ (by
    have := hf z z' (m z' v') fun e => hz (Subtype.ext e)
    rwa [← hm z z.2, PMF.toOuterMeasure_map_apply] at this)) hψ hs hc
  refine le_of_eq_of_le (congrArg _ (funext fun D => propext ⟨?_, ?_⟩)) key
  · rintro ⟨_, ⟨z, v, h, rfl⟩, _, ⟨z', v', h', rfl⟩, ne, e⟩
    exact ⟨(z, v), by simpa [entries] using h, (z', v'), by simpa [entries] using h', fun e' => ne (congrArg Subtype.val e'), e⟩
  · rintro ⟨⟨z, v⟩, h, ⟨z', v'⟩, h', ne, e⟩
    exact ⟨_, ⟨z, v, by simpa [entries] using h, rfl⟩, _, ⟨z', v', by simpa [entries] using h', rfl⟩,
      fun e' => ne (Subtype.ext e'), e⟩
theorem hybrid_one {Q T : Type} {R : Q → Type} (A : Attacker Unit Q R α) (o : Q → Bool) (j q d h k n : ℕ)
    (hA : A.Caps o j q d h) (μ : (x : X) → PMF (Y x)) (f : (x : X) → Y x → T) (γ η : ℝ) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hf : ∀ x x' y', x ≠ x' → (μ x).toOuterMeasure {y | f x y = f x' y'} ≤ .ofReal γ)
    (W : Relay R fun c : Probe X => Y c.point) (a : Probe X → Bool) (ha : ∀ c, a c → c matches .ask _)
    (hW : W.Fits o a (fun _ => true) (A.shadow ()) k n) :
    looked μ (Meet f) ((W.marked o).run (A.shadow ())) ≤
      .ofReal (factor ↑((2 * (j * k) - 1) * q + 0) ↑((2 * (j * k) - 1) * d + 0) ↑(n + k * h) * (γ + η) + η) := by
  have : Nonempty α := nonempty_of_host (seen μ) ((W.marked o).run (A.shadow ())) (fun _ => none, ∅)
  obtain ⟨M, r, near, le⟩ := round μ (Meet f) ((W.marked o).run (A.shadow ())) (.ofReal η) (ENNReal.ofReal_pos.2 hη)
  have hg : 0 ≤ γ + η := by linarith
  rw [ENNReal.ofReal_add (mul_nonneg (by exact sq_nonneg _) hg) hη.le]
  refine le.trans (add_le_add_left ?_ _)
  refine marked_trees A W o o _ a (fun _ => false) k (j * k) q d h n 0 ha hA (fun _ u => ⟨j, u⟩) (fun _ _ u v => absurd u v)
    (fun g s v u => bridgeCounts.1 _ _ _ _ _ W o a j k g s v hW.1 u) hW ⟨hW.1, calls_none (fun _ => rfl) _⟩ _ _ _ fun t H => ?_
  rw [← looked_recorded]
  refine tree_le (H.recorded_off fun _ _ => rfl) _ (fun x => ?_) _ (meet_mono f) (fun _ => True) (fun _ _ => trivial) _
    (hybrid_runs M r f _ hg (fun x x' y' ne => ?_) _ _ _) _ hA.1
  · rw [PMF.support_map]; exact (Set.toFinite _).image _
  · rw [ENNReal.ofReal_add hγ hη.le]; exact (near x _).trans (add_le_add_left (hf x x' y' ne) _)
theorem collideHybrid : CollideHybrid := by
  intro α Q R A o j q d h hA k n γ hγ i W X T Y ω μ f H hf hH
  have hi : i = ((2 * (j * k) - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (j * k) with e | e
    · have : (j : ℝ) * k = 0 := by exact_mod_cast e
      simp only [i, e, mul_assoc, this]; norm_num
    · have : (1 : ℝ) ≤ j * k := by exact_mod_cast e
      rw [Nat.cast_sub (by omega)]; push_cast
      simp only [i]; rw [max_eq_left (by nlinarith)]; ring
  have hc : ((((2 * (j * k) - 1) * q + 0 : ℕ)) : ℝ) = i * q := by simp only [hi]; push_cast; ring
  have hδ : ((((2 * (j * k) - 1) * d + 0 : ℕ)) : ℝ) = i * d := by simp only [hi]; push_cast; ring
  have hN : ((n + k * h : ℕ) : ℝ) = n + k * h := by push_cast; ring
  set φ := factor (i * q) (i * d) (n + k * h)
  have φ0 : 0 ≤ φ := sq_nonneg _
  have K0 : 0 < φ + 1 := by positivity
  rw [collide_looked ω μ f H o]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : φ * (γ + ε / (φ + 1)) + ε / (φ + 1) = φ * γ + ε := by
    have : ε / (φ + 1) * (φ + 1) = ε := div_mul_cancel₀ ε K0.ne'
    linear_combination this
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc _ ≤ ∑' w, ω w * ENNReal.ofReal (φ * γ + ε) := ENNReal.tsum_le_tsum fun w => mul_le_mul_right (by
        have := hybrid_one A o j q d h k n hA μ (f w) γ (ε / (φ + 1)) hγ (div_pos hε K0) (hf w) (H w) _
          (fun c u => by cases c <;> simp_all) (hH w)
        rwa [hc, hδ, hN, e] at this) _
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end Common.Walk
namespace Quantum.Hybrid
open Common Common.Walk Textbook
theorem shape : Shape := fun c δ n hc hδ => by
  have tri := tri_nonneg n
  have hn := Nat.cast_nonneg (α := ℝ) n
  refine ⟨by simp only [factor, mul_zero, zero_mul, zero_add, add_zero, Real.sqrt_zero, Real.sq_sqrt tri], ?_⟩
  have hs : 0 ≤ c + n := by positivity
  have b2 := Real.sq_sqrt hn
  have s2 := Real.sq_sqrt hs
  have y1 : √(n * c + n * (n - 1) / 2) ≤ √n * √(c + n) := Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, b2, s2]; nlinarith⟩
  have z1 : √(n * c) ≤ √n * √(c + n) := Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, b2, s2]; nlinarith⟩
  have five : √(5 : ℝ) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  simp only [factor, Real.sqrt_mul' _ hs]
  have e : 4 * (2 * √(2 * δ * c) + √n) ^ 2 * (c + n) = (2 * (2 * (√(2 * δ * c) * √(c + n))) + 2 * (√n * √(c + n))) ^ 2 := by
    linear_combination (-4 * (2 * √(2 * δ * c) + √n) ^ 2) * s2
  rw [e]
  have x0 : 0 ≤ 2 * (√(2 * δ * c) * √(c + n)) := by positivity
  have v0 : 0 ≤ √(n : ℝ) * √(c + n) := by positivity
  have y0 := Real.sqrt_nonneg (n * c + n * (n - 1) / 2)
  have z0 := Real.sqrt_nonneg (n * c)
  generalize 2 * (√(2 * δ * c) * √(c + n)) = x at *
  generalize √(n : ℝ) * √(c + n) = v at *
  generalize √(n * c + n * (n - 1) / 2) = y at *
  generalize √(n * c) = z at *
  have r : √(y ^ 2 + 2 * y * (√5 * x + z)) ≤ x + 2 * v := Real.sqrt_le_iff.2 ⟨by positivity, by
    have h1 : y * (√5 * x + z) ≤ v * (3 * x + v) :=
      mul_le_mul y1 (add_le_add (mul_le_mul_of_nonneg_right five x0) z1) (by positivity) v0
    nlinarith [pow_le_pow_left₀ y0 y1 2, sq_nonneg (x - v)]⟩
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2
theorem collision : Collision := fun X Y _ _ A q d h c => by
  have := collideHybrid _ _ _ A.framed _ 1 q d h (framed_caps c).1 1 2 (1 / Fintype.card Y) (by positivity) _ _ _ _
    (.pure ()) _ _ (fun _ => pairs) spread fun _ => by rw [(framed_caps c).2]; exact pairs_fits _
  rw [(framed_caps c).2, ← collision_eq] at this
  have one : Textbook.collision (A.shadow ()) ≤ factor q d (h + 2) / Fintype.card Y :=
    this.trans (le_of_eq (by norm_num [add_comm, div_eq_mul_inv]))
  refine ⟨one, one.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  have := (shape q d (h + 2) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2
  push_cast at this
  rwa [add_assoc]
end Quantum.Hybrid
