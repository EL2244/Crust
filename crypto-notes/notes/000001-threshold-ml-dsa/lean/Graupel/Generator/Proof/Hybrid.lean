import Graupel.Generator.Proof.Plant
import Graupel.Generator.Proof.Fresh
/-! The hybrid over rows. In hybrid `h` the rows before `h` take uniform residues. -/
noncomputable section
namespace Graupel.Generator
open Common Classical Matrix
open scoped ENNReal
variable {p n w R O : ℕ} {J γ : Type} [Fact p.Prime] [NeZero w]

abbrev Nonzero (p n : ℕ) := {v : Fin (n + 1) → ZMod p // v ≠ 0}
theorem one_ne (s : Fin n → ZMod p) : (vecCons 1 s : Fin (n + 1) → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
instance : Nonempty (Nonzero p n) := ⟨⟨_, one_ne 0⟩⟩
instance : Nonempty {k : Secrets p n R O // ∀ r o, k r o ≠ 0} := ⟨⟨fun _ _ => vecCons 1 0, fun _ _ => one_ne 0⟩⟩

/-- Secrets with no zero vector. -/
abbrev good (p n R O : ℕ) [Fact p.Prime] : PMF (Secrets p n R O) := given (unif _) fun k => ∀ r o, k r o ≠ 0

theorem good_bind (g : Secrets p n R O → PMF γ) :
    (good p n R O).bind g = (unif (Fin R → Fin O → Nonzero p n)).bind fun k => g fun r o => (k r o).val := by
  let e : (Fin R → Fin O → Nonzero p n) ≃ {k : Secrets p n R O // ∀ r o, k r o ≠ 0} :=
    ⟨fun k => ⟨fun r o => (k r o).val, fun r o => (k r o).2⟩, fun k r o => ⟨k.1 r o, k.2 r o⟩, fun _ => rfl, fun _ => rfl⟩
  rw [good, given_unif, PMF.bind_map]
  convert (unif_bind_equiv e (g ∘ Subtype.val)).symm
  rfl

theorem gl_pi {x : Fin (n + 1) → ZMod p} (hx : x ≠ 0) (g : (Fin O → Nonzero p n) → PMF γ) :
    (unif (Fin O → GL (Fin (n + 1)) (ZMod p))).bind (fun P => g fun o => ⟨(P o).val *ᵥ x, gl_ne_zero _ hx⟩) =
      (unif _).bind g := by
  have : (unif (Fin O → GL (Fin (n + 1)) (ZMod p))).map
      (fun P o => (⟨(P o).val *ᵥ x, gl_ne_zero _ hx⟩ : Nonzero p n)) = unif _ := by
    refine eq_unif_of_const _ fun a b => ?_
    choose M hM using fun o => exists_gl (a o).2 (b o).2
    simp only [map_apply_fin, unif_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft M) _ _ fun P => ?_
    congr 1
    refine propext ?_
    rw [funext_iff, funext_iff]
    refine forall_congr' fun o => ?_
    simp only [Subtype.ext_iff, Equiv.coe_mulLeft, Pi.mul_apply, Units.val_mul, ← Matrix.mulVec_mulVec, ← hM]
    refine ⟨fun h => by rw [← h], fun h => ?_⟩
    have := congrArg (((M o)⁻¹).val *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] using this
  rw [← this, PMF.bind_map]; rfl

/-- Planting `P o x` in row `h` keeps the distribution of the secrets. -/
theorem good_plant (h : Fin R) {x : Fin (n + 1) → ZMod p} (hx : x ≠ 0) (g : Secrets p n R O → PMF γ) :
    (unif (Fin O → GL (Fin (n + 1)) (ZMod p))).bind (fun P => (good p n R O).bind fun k =>
      g (Function.update k h fun o => (P o).val *ᵥ x)) = (good p n R O).bind g := by
  simp only [good_bind]
  rw [PMF.bind_comm, ← unif_update h fun k : Fin R → Fin O → Nonzero p n => g fun r o => (k r o).val]
  congr 1; funext k
  rw [← gl_pi hx]
  congr 1; funext P; congr 1; funext r o
  by_cases e : r = h
  · subst e; simp
  · simp [Function.update_of_ne e]

def hybrid (h : ℕ) (k : Secrets p n R O) (x : Query p w R O J) : PMF (Answer p n R J) :=
  (unif (Fin (n + 1) → ZMod p)).bind fun a => (unif (Fin R → ZMod p)).bind fun u =>
    .pure (a, fun r => (x.2 r).at (if r.val < h then u r else a ⬝ᵥ k r x.1))

/-- Multiplying by an invertible matrix is a bijection on vectors. -/
def turn (P : GL (Fin (n + 1)) (ZMod p)) : (Fin (n + 1) → ZMod p) ≃ (Fin (n + 1) → ZMod p) :=
  ⟨(· ᵥ* (P⁻¹).val), (· ᵥ* P.val), fun v => by simp [Matrix.vecMul_vecMul], fun v => by simp [Matrix.vecMul_vecMul]⟩

theorem fresh_answer (g : PMF (Sample p n)) (h : Fin R) (P) (k : Secrets p n R O) (x : Query p w R O J) :
    fresh (fun _ => g) (answer h P k x) = g.bind fun ab => (plant (x.2 h) ab).bind fun y =>
      (unif (Fin R → ZMod p)).bind fun u => .pure (turn (P x.1) y.1, fun r => if r = h then y.2 else
        (x.2 r).at (if r < h then u r else turn (P x.1) y.1 ⬝ᵥ k r x.1)) := rfl

theorem answer_real (s : Fin n → ZMod p) (h : Fin R) (P) (k : Secrets p n R O) (x : Query p w R O J) :
    fresh (fun _ => (unif (Fin n → ZMod p)).bind fun a => (ramp w).bind fun e => .pure (a, a ⬝ᵥ s + e.val))
      (answer h P k x) = hybrid h (Function.update k h fun o => (P o).val *ᵥ vecCons 1 s) x := by
  rw [fresh_answer]
  simp only [PMF.bind_bind, PMF.pure_bind]
  rw [plant_real]
  conv_rhs => rw [hybrid, ← unif_bind_equiv (turn (P x.1))]
  congr 1; funext v; congr 1; funext u; congr 2; funext r
  by_cases e : r = h
  · subst e
    simp [turn, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  · simp only [e, if_false, Function.update_of_ne e, Fin.lt_def]

theorem answer_ideal (h : Fin R) (P) (k : Secrets p n R O) (x : Query p w R O J) :
    fresh (fun _ => unif (Sample p n)) (answer h P k x) = hybrid (h + 1) k x := by
  rw [fresh_answer, plant_ideal]
  conv_rhs => rw [hybrid, ← unif_bind_equiv (turn (P x.1))]
  congr 1; funext v
  rw [PMF.bind_comm]
  conv_rhs => rw [← unif_update h]
  congr 1; funext u; congr 1; funext y; congr 2; funext r
  by_cases e : r = h
  · subst e; simp
  · have : (r.val < h.val + 1) = (r < h) := propext ⟨fun l => by
      have : r.val ≠ h.val := fun c => e (Fin.ext c)
      rw [Fin.lt_def]; omega, fun l => by rw [Fin.lt_def] at l; omega⟩
    simp only [e, if_false, Function.update_of_ne e, this]

def win (D : Distinguisher p n w R O J) (h : ℕ) : ℝ :=
  (((good p n R O).bind fun k => fresh (hybrid h k) D) True).toReal

theorem step (D : Distinguisher p n w R O J) (h : Fin R) :
    lweRamp p n w (reduction h D) = win D h - win D (h + 1) := by
  have red (g : PMF (Sample p n)) : fresh (fun _ => g) (reduction h D) =
      (unif (Fin O → GL (Fin (n + 1)) (ZMod p))).bind fun P => (good p n R O).bind fun k =>
        fresh (fun x => fresh (fun _ => g) (answer h P k x)) D := by
    simp only [← fresh_via]; rfl
  rw [lweRamp, samples_Pr, samples_Pr]
  simp only [bind, pure, red, answer_real, answer_ideal, PMF.bind_const, win]
  congr 3
  rw [← PMF.bind_const (unif (Fin n → ZMod p)) ((good p n R O).bind _)]
  congr 1; funext s
  exact good_plant h (one_ne s) fun k => fresh (hybrid h k) D

theorem zero_count : (Fintype.card {k : Secrets p n R O // ¬ ∀ r o, k r o ≠ 0} : ℝ) / Fintype.card (Secrets p n R O) ≤
    R * O / (p : ℝ) ^ (n + 1) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have one (r : Fin R) (o : Fin O) : Fintype.card {k : Secrets p n R O // k r o = 0} * p ^ (n + 1) =
      Fintype.card (Secrets p n R O) := by
    let e : {k : Secrets p n R O // k r o = 0} × (Fin (n + 1) → ZMod p) ≃ Secrets p n R O :=
      ⟨fun y => Function.update y.1.1 r (Function.update (y.1.1 r) o y.2),
       fun k => (⟨Function.update k r (Function.update (k r) o 0), by simp⟩, k r o),
       fun ⟨⟨k, hk⟩, v⟩ => by simp [← hk], fun k => by simp⟩
    rw [← Fintype.card_congr e]; simp [ZMod.card]
  have un : Fintype.card {k : Secrets p n R O // ¬ ∀ r o, k r o ≠ 0} ≤
      ∑ x : Fin R × Fin O, Fintype.card {k : Secrets p n R O // k x.1 x.2 = 0} := by
    simp only [Fintype.card_subtype]
    refine le_trans (Finset.card_le_card fun k hk => ?_) Finset.card_biUnion_le
    simpa using hk
  have hN : (0 : ℝ) < Fintype.card (Secrets p n R O) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hN (by positivity)]
  have : Fintype.card {k : Secrets p n R O // ¬ ∀ r o, k r o ≠ 0} * p ^ (n + 1) ≤
      R * O * Fintype.card (Secrets p n R O) := by
    refine (Nat.mul_le_mul_right _ un).trans (le_of_eq ?_)
    rw [Finset.sum_mul, Finset.sum_congr rfl fun x _ => one x.1 x.2]; simp
  exact_mod_cast this

theorem advantage (D : Distinguisher p n w R O J) :
    |generator D - ∑ h : Fin R, lweRamp p n w (reduction h D)| ≤ R * O / (p : ℝ) ^ (n + 1) := by
  simp only [step]
  rw [Fin.sum_univ_eq_sum_range (fun h => win D h - win D (h + 1)) R, Finset.sum_range_sub', generator, samples_Pr,
    samples_Pr]
  have last : win D R = (((pure () : PMF Unit).bind fun _ => fresh (fun x => do
      let a ← unif (Fin (n + 1) → ZMod p); let u ← unif (Fin R → ZMod p)
      pure (a, fun r => (x.2 r).at (u r))) D) True).toReal := by
    have (k : Secrets p n R O) : hybrid (w := w) (J := J) R k = fun x =>
        (unif (Fin (n + 1) → ZMod p)).bind fun a => (unif (Fin R → ZMod p)).bind fun u =>
          .pure (a, fun r => (x.2 r).at (u r)) := funext fun x => by simp only [hybrid, Fin.is_lt, if_true]
    simp only [win, this, PMF.bind_const]; rfl
  rw [← last, sub_sub_sub_cancel_right]
  have first (k : Secrets p n R O) : hybrid (w := w) (J := J) 0 k = fun x =>
      (unif (Fin (n + 1) → ZMod p)).bind fun a => .pure (a, fun r => (x.2 r).at (a ⬝ᵥ k r x.1)) :=
    funext fun x => by simp only [hybrid, Nat.not_lt_zero, if_false, PMF.bind_const]
  have close := given_close (fun k : Secrets p n R O => ∀ r o, k r o ≠ 0) (fun k => fresh (hybrid 0 k) D) True
  refine le_trans ?_ zero_count
  simp only [win, first] at close ⊢
  convert close using 2 <;> first | rfl | (congr 2; exact Subsingleton.elim _ _)

theorem calls (h : Fin R) (D : Distinguisher p n w R O J) (m : ℕ) (hD : D.Calls (fun _ => true) m) :
    (reduction h D).Calls (fun _ => true) m := by
  intro P k
  change (D.via (answer h P k)).Calls _ m
  induction D generalizing m with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b m (hD b)
  | ask x f ih => exact ⟨hD.1, fun _ _ _ => ih _ _ (hD.2 _)⟩
end Graupel.Generator
