import SeedEngine.Specified.Proof.StringsTools
/-! Tools for values that are independent of what a stream shows. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Strings
open Finset Function Classical Common
open scoped ENNReal
variable {V V' T T' W W' : Type} [Fintype V] [Nonempty V] [Fintype V'] [Nonempty V'] [Fintype T] [Nonempty T] [Fintype T'] [Nonempty T']

/-- With a uniform value to fall back on, the value is uniform and independent of `h`. -/
def Apart (f : V × T → V) (h : T → W) : Prop :=
  (unif (V × T)).map (fun a => (f a, h a.2)) = (unif (V × T)).map fun a => (a.1, h a.2)

theorem beside_eq (h : T → W) :
    ((unif V).bind fun v => (unif T).map fun t => (v, h t)) = (unif (V × T)).map fun a => (a.1, h a.2) :=
  ext_mean fun g => by simp only [mean_bind, mean_map, mean_unif_prod]

/-- Equal masses at each value of `h` suffice. -/
theorem apart_of_mass {f : V × T → V} {h : T → W}
    (e : ∀ w x y, mean (unif (V × T)) (fun a => ind (f a = x ∧ h a.2 = w)) = mean (unif (V × T)) fun a => ind (f a = y ∧ h a.2 = w)) :
    Apart f h := by
  have n0 : (Fintype.card V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have all (k : V × T → V) (e : ∀ w x y, mean (unif (V × T)) (fun a => ind (k a = x ∧ h a.2 = w)) =
      mean (unif (V × T)) fun a => ind (k a = y ∧ h a.2 = w)) (x w) :
      Fintype.card V * (unif (V × T)).map (fun a => (k a, h a.2)) (x, w) = mean (unif (V × T)) fun a => ind (h a.2 = w) := by
    rw [← mean_ind_eq, mean_map]
    simp only [Prod.mk.injEq]
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const, sum_congr rfl fun y _ => e w x y, ← mean_sum]
    refine mean_congr _ fun a _ => ?_
    rw [sum_eq_single_of_mem (k a) (mem_univ _) fun y _ ne => ind_neg fun c => ne c.1.symm]
    exact ind_congr (and_iff_right rfl)
  ext ⟨x, w⟩
  refine (ENNReal.mul_right_inj n0 (ENNReal.natCast_ne_top _)).1 ((all f e x w).trans (all Prod.fst (fun w x y => ?_) x w).symm)
  have one (x : V) : mean (unif (V × T)) (fun a => ind (a.1 = x ∧ h a.2 = w)) =
      (mean (unif T) fun t => ind (h t = w)) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
    rw [mean_unif_prod, mean_comm, ← mean_mul_const]
    refine mean_congr _ fun t _ => ?_
    by_cases c : h t = w
    · simp only [c, and_true, mean_ind_eq, unif_apply, ind_pos trivial, one_mul]
    · simp only [c, and_false, ind_neg not_false, mean_const, zero_mul]
  rw [one, one]

/-- A value to fall back on serves only on a rare set. -/
theorem leak_of_fallback {f : V × T → V} {h : T → W} (bad : T → Prop) (e : Apart f h) (v : V)
    (hf : ∀ u t, ¬ bad t → f (u, t) = f (v, t)) :
    leak (fun t => f (v, t)) h ≤ (mean (unif T) fun t => ind (bad t)).toReal := by
  have a : mean (unif T) (fun t => ind (bad t)) = mean (unif (V × T)) fun a => ind (bad a.2) := by
    simp only [mean_unif_prod, mean_const]
  have b : (unif T).map (fun t => (f (v, t), h t)) = (unif (V × T)).map fun a => (f (v, a.2), h a.2) :=
    ext_mean fun g => by simp only [mean_map, mean_unif_prod, mean_const]
  rw [leak, beside_eq, ← e, a, b]
  refine (statDist_map_map ..).trans (ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_)
  rw [← mean_ind]
  exact mean_ind_mono _ fun a _ ne => by_contra fun k => ne (congrArg (·, h a.2) (hf a.1 a.2 k).symm)

/-- Only the distribution of what is read counts. -/
theorem leak_comp {φ : T → T'} (e : (unif T).map φ = unif T') (f : T' → V) (h : T' → W) :
    leak (fun t => f (φ t)) (fun t => h (φ t)) = leak f h := by
  simp only [leak, ← e, PMF.map_comp]
  rfl

/-- Values may be renamed, and a map of what shows tells no more. -/
theorem leak_map (e : V ≃ V') (ψ : W → W') (f : T → V) (h : T → W) : leak (fun t => e (f t)) (fun t => ψ (h t)) ≤ leak f h := by
  refine le_of_eq_of_le ?_ (statDist_map _ _ (Prod.map e ψ))
  rw [leak, ← unif_map_equiv e, PMF.bind_map, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

theorem apart_pi {κ : Type} [Fintype κ] [DecidableEq κ] {A B C : κ → Type} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [∀ k, Fintype (B k)]
    [∀ k, Nonempty (B k)] {f : ∀ k, A k × B k → A k} {h : ∀ k, B k → C k} (e : ∀ k, Apart (f k) (h k)) :
    Apart (fun (a : (∀ k, A k) × ∀ k, B k) k => f k (a.1 k, a.2 k)) fun b k => h k (b k) := by
  have one (g : ∀ k, A k × B k → A k) : (unif ((∀ k, A k) × ∀ k, B k)).map (fun a => (fun k => g k (a.1 k, a.2 k), fun k => h k (a.2 k))) =
      (Subgaussian.pi fun k => (unif (A k × B k)).map fun a => (g k a, h k a.2)).map fun y => (fun k => (y k).1, fun k => (y k).2) := by
    rw [Subgaussian.pi_map, ← unif_pi, ← unif_map_equiv (Equiv.arrowProdEquivProdArrow κ A B), PMF.map_comp, PMF.map_comp]
    rfl
  exact (one f).trans ((congrArg (fun p => (Subgaussian.pi p).map _) (funext e)).trans (one fun _ => Prod.fst).symm)

end SeedEngine.Specified.Proof.Strings
