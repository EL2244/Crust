import Quantum.Proof.WalkTree
import Quantum.Proof.WalkMarked
import Quantum.Proof.WalkRound
import Quantum.Proof.WalkCollide
import Quantum.Proof.WalkValues
import Quantum.Proof.WalkCollideTie
import Quantum.Proof.BaseTop
import Common.Prog
import Common.Oracle
/-! # The rule Collide for quantum adversaries -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Quantum Compressed
open scoped ENNReal
variable {X V A α : Type} {Y : X → Type} {S : Regs}

/-- One coordinate of a uniform tuple is uniform. -/
theorem unif_coord {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → Type} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] (i : ι) :
    (unif ((j : ι) → T j)).map (fun v => v i) = unif (T i) := by
  ext a
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply,
    PMF.uniformOfFintype_apply]
  have e : ((fun v : (j : ι) → T j => v i) ⁻¹' {a}) ≃ ((j : {j // j ≠ i}) → T j) :=
    { toFun := fun v j => v.1 j
      invFun := fun u => ⟨(Equiv.piSplitAt i T).symm (a, u), by simp [Equiv.piSplitAt]⟩
      left_inv := fun v => Subtype.ext (by
        have h : v.1 i = a := v.2
        rw [Equiv.symm_apply_eq]; exact Prod.ext h.symm rfl)
      right_inv := fun u => congrArg Prod.snd ((Equiv.piSplitAt i T).apply_symm_apply (a, u)) }
  rw [Fintype.card_congr e, Fintype.card_congr (Equiv.piSplitAt i T), Fintype.card_prod, Nat.cast_mul,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
theorem chance_le [Fintype V] [Nonempty V] (D : Set V) {x : ℝ} (hx : 0 ≤ x) (h : (unif V).toOuterMeasure D ≤ .ofReal x) :
    (chance D : ℝ) ≤ x := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply] at h
  have := ENNReal.toReal_le_of_le_ofReal hx h
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at this
  unfold Compressed.chance
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  push_cast
  convert this
/-- Finite runs meet the bound for laws that are images of uniform laws. -/
theorem collide_runs {T : Type} (M : X → ℕ) (r : (x : X) → Fin (M x + 1) → Y x) (f : (x : X) → Y x → T) (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ x x' y', x ≠ x' → ((unif _).map (r x)).toOuterMeasure {y | f x y = f x' y'} ≤ .ofReal γ) (c d n : ℕ) :
    Runs (fun x => (unif _).map (r x)) (Meet f) (fun _ => True) (fun _ => false) c d n 0 (collideRoot c d n γ ^ 2) := by
  intro F
  let m : (x : X) → ((z : F) → Fin (M z + 1)) → Y x := fun x v => if h : x ∈ F then r x (v ⟨x, h⟩) else r x 0
  have hm : ∀ x ∈ F, (unif _).map (m x) = (unif _).map (r x) := fun x hx => by
    have e : m x = r x ∘ fun v : (z : F) → Fin (M z + 1) => v ⟨x, hx⟩ := funext fun v => dif_pos hx
    rw [e, ← PMF.map_comp, unif_coord (T := fun z : F => Fin (M z + 1)) ⟨x, hx⟩]
  refine ⟨(z : F) → Fin (M z + 1), inferInstance, inferInstance, m, hm, fun B _ t ψ hψ hs hc => ?_⟩
  have key := collide_run t ψ (fun (z : F) v => f z (m z v)) γ hγ (fun z z' v' hz => chance_le _ hγ (by
    have := hf z z' (m z' v') fun e => hz (Subtype.ext e)
    rwa [← hm z z.2, PMF.toOuterMeasure_map_apply] at this)) hψ hs hc
  refine le_of_eq_of_le (congrArg _ (funext fun D => propext ⟨?_, ?_⟩)) key
  · rintro ⟨_, ⟨z, v, h, rfl⟩, _, ⟨z', v', h', rfl⟩, ne, e⟩
    exact ⟨(z, v), by simpa [entries] using h, (z', v'), by simpa [entries] using h', fun e' => ne (congrArg Subtype.val e'), e⟩
  · rintro ⟨⟨z, v⟩, h, ⟨z', v'⟩, h', ne, e⟩
    exact ⟨_, ⟨z, v, by simpa [entries] using h, rfl⟩, _, ⟨z', v', by simpa [entries] using h', rfl⟩,
      fun e' => ne (Subtype.ext e'), e⟩
theorem meet_mono {T : Type} (f : (x : X) → Y x → T) (D D' : Set ((x : X) × Y x)) (h : D ⊆ D') : Meet f D → Meet f D' :=
  fun ⟨a, ha, b, hb, e⟩ => ⟨a, h ha, b, h hb, e⟩
theorem calls_none {Q : Type} {R : Q → Type} {c : Q → Bool} (hc : ∀ x, c x = false) (p : Prog Q R α) :
    Law.Calls c p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp [hc], fun r => by simpa [hc] using ih r⟩
/-- The bound at one value of the challenger's draw, with the error η. -/
theorem collide_one {Q T : Type} {R : Q → Type} (A : Attacker Unit Q R α) (o : Q → Bool) (j q d h k n : ℕ)
    (hA : A.Caps o j q d h) (μ : (x : X) → PMF (Y x)) (f : (x : X) → Y x → T) (γ η : ℝ) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hf : ∀ x x' y', x ≠ x' → (μ x).toOuterMeasure {y | f x y = f x' y'} ≤ .ofReal γ)
    (W : Relay R fun c : Probe X => Y c.point) (a : Probe X → Bool) (ha : ∀ c, a c → c matches .ask _)
    (hW : W.Fits o a (fun _ => true) (A.shadow ()) k n) :
    looked μ (Meet f) ((W.marked o).run (A.shadow ())) ≤
      .ofReal (collisionBound ↑((2 * (j * k) - 1) * q + k * h) ↑((2 * (j * k) - 1) * d + k * h) n (γ + η) + η) := by
  have : Nonempty α := nonempty_of_host (seen μ) ((W.marked o).run (A.shadow ())) (fun _ => none, ∅)
  obtain ⟨M, r, near, le⟩ := round μ (Meet f) ((W.marked o).run (A.shadow ())) (.ofReal η) (ENNReal.ofReal_pos.2 hη)
  have hg : 0 ≤ γ + η := by linarith
  rw [← collide_eq _ _ _ _ hg, ENNReal.ofReal_add (sq_nonneg _) hη.le]
  refine le.trans (add_le_add_left ?_ _)
  refine marked_trees A W o o _ a (fun _ => false) k (j * k) q d h n 0 ha hA (fun _ u => ⟨j, u⟩) (fun _ _ u v => absurd u v)
    (fun g s v u => bridgeCounts.1 _ _ _ _ _ W o a j k g s v hW.1 u) hW ⟨hW.1, calls_none (fun _ => rfl) _⟩ _ _ _ fun t H => ?_
  refine tree_le H _ (fun x => ?_) _ (meet_mono f) (fun _ => True) (fun _ _ => trivial) _
    (collide_runs M r f _ hg (fun x x' y' ne => ?_) _ _ _) _ hA.1
  · rw [PMF.support_map]; exact (Set.toFinite _).image _
  · rw [ENNReal.ofReal_add hγ hη.le]; exact (near x _).trans (add_le_add_left (hf x x' y' ne) _)
theorem collideRule : CollideRule := by
  intro α Q R A o j q d h hA k n γ hγ i W X T Y ω μ f H hf hH
  have hi : i = ((2 * (j * k) - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (j * k) with e | e
    · have : (j : ℝ) * k = 0 := by exact_mod_cast e
      simp only [i, e, mul_assoc, this]; norm_num
    · have : (1 : ℝ) ≤ j * k := by exact_mod_cast e
      rw [Nat.cast_sub (by omega)]; push_cast
      simp only [i]; rw [max_eq_left (by nlinarith)]; ring
  set c : ℝ := i * q + k * h
  set δ : ℝ := i * d + k * h
  have hc : ((((2 * (j * k) - 1) * q + k * h : ℕ)) : ℝ) = c := by simp only [c, hi]; push_cast; ring
  have hδ : ((((2 * (j * k) - 1) * d + k * h : ℕ)) : ℝ) = δ := by simp only [δ, hi]; push_cast; ring
  have c0 : 0 ≤ c := hc ▸ Nat.cast_nonneg _
  set K : ℝ := (2 * √(2 * δ * c) + n) ^ 2 * (c + n) + 1 with hK
  have K0 : 0 < K := by positivity
  rw [collide_looked ω μ f H o]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : collisionBound c δ n (γ + ε / K) + ε / K = collisionBound c δ n γ + ε := by
    have : ε / K * K = ε := div_mul_cancel₀ ε K0.ne'
    unfold collisionBound; rw [hK] at this ⊢; linear_combination this
  have pos : 0 ≤ collisionBound c δ n γ + ε := by unfold collisionBound; positivity
  refine ENNReal.toReal_le_of_le_ofReal pos ?_
  calc _ ≤ ∑' w, ω w * ENNReal.ofReal (collisionBound c δ n γ + ε) := ENNReal.tsum_le_tsum fun w => mul_le_mul_right (by
        have := collide_one A o j q d h k n hA μ (f w) γ (ε / K) hγ (div_pos hε K0) (hf w) (H w) _
          (fun c u => by cases c <;> simp_all) (hH w)
        rwa [hc, hδ, e] at this) _
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end Common.Walk
