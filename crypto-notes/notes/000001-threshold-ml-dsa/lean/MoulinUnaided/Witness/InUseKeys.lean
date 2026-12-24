import MoulinUnaided.Witness.InUse
import MoulinUnaided.Witness.CrossedKeys
/-! # The game under many keys is stronger than IND-CCA, and a small layout is spent -/
noncomputable section
namespace MoulinUnaided.InUse.Witness
open Classical Common Common.Channels Function
open Crossed.Witness (pr_sure)
open scoped ENNReal

/-- Half of the keys are weak, and the public key says which. Under a weak key the ciphertext is the secret. -/
def halfWeak : Capsule (Fin 8) :=
  ⟨Bool, Unit, Fin 8, (unif Bool).map fun b => (b, ()), fun b => (unif (Fin 8)).map fun k => (if b then k else 0, k), fun _ _ => 0⟩
/-- Two hosts with one slot each. -/
abbrev twoSlots : Slots := ⟨2, 2, id, ![1, 0], by decide, by decide⟩
/-- Looks at both keys, asks for one ciphertext under a weak one, and decapsulates nothing. -/
def picker (ek : Fin 2 → Bool) : Solver halfWeak twoSlots Empty (fun _ => Unit) Prop :=
  .ask (.inr (.inl (if ek 0 then (0 : Fin 2) else 1))) fun r => .ret (r.2 = r.1)
/-- **Control.** With one shown ciphertext and a choice of two keys a solver gains 21/32, and no solver against IND-CCA gains more than 1/2. -/
def Chooses : Prop := (∀ ek, (picker ek).Calls (· matches .inr (.inl _)) 1 ∧ (picker ek).Calls (· matches .inr (.inr _)) 0) ∧
  ccaMany (κ := halfWeak) (σ := twoSlots) .closed picker = 21 / 32 ∧ ∀ B, (halfWeak.kem (O := Empty) (RO := fun _ => Unit)).cca .closed B ≤ 1 / 2
/-- **Control.** One hand-over spends the one slot to host 1, and party 0 gets no key in a second session. -/
def Spends : Prop := ∀ (K₀ K Y : Type) (κ : Capsule K₀) [Inhabited Y] (c : κ.CT),
  let D : Crossed.Reader Crossed.Witness.tries κ twoSlots Empty (fun _ => Unit) Unit K Y :=
    .ask (.inl (.inr (.inr ((false, false), (1 : Fin 2), (0 : Fin 2), c)))) fun _ => .ret True
  D.Calls (Sum.elim (Sum.elim (fun _ => false) (toward (1 : Fin 2))) fun _ => false) 1 ∧
    Leaves (fun r => r.2.1 (true, false) = none ∧ ∀ a, ¬ Crossed.Free (π := Crossed.Witness.tries) id r.2.1 (true, false) a (0 : Fin 2))
      (D.serve (Crossed.gate id) (fun _ => none, False))

/-! ## Proofs -/
theorem mean_bool (g : Bool → ℝ≥0∞) : mean (unif Bool) g = 2⁻¹ * g true + 2⁻¹ * g false := by simp [mean, tsum_fintype]
theorem sure (P : Prop) : (Env.closed.law (.ret P : Prog Empty (fun _ => Unit) Prop)) True = ind P := by
  rw [← Env.ofReal_pr, pr_sure P (by exact rfl)]; by_cases h : P <;> simp [h, ind]
theorem halves {a b c : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) : (2⁻¹ * a + 2⁻¹ * c).toReal - (2⁻¹ * b + 2⁻¹ * c).toReal ≤ 1 / 2 := by
  have m {x : ℝ≥0∞} (h : x ≤ 1) : (2⁻¹ * x : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top h)
  rw [ENNReal.toReal_add (m ha) (m hc), ENNReal.toReal_add (m hb) (m hc)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have a1 : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have b0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  linarith
theorem mean_two {α : Type} (p : Fin 2 → PMF α) (g : (Fin 2 → α) → ℝ≥0∞) :
    mean (each 2 p) g = mean (p 0) fun a => mean (p 1) fun b => g ![a, b] := by
  simp only [each, mean_bind', mean_pure']
  rfl
theorem chooses : Chooses := by
  refine ⟨fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩, ?_, fun B => ?_⟩
  swap
  · simp only [Kem.cca, Capsule.kem, Env.Pr, law_sample, halfWeak, mean_map, if_true, if_false, Bool.false_eq_true, mean_bool, mean_const]
    exact halves (mean_le_one _ fun _ => PMF.coe_le_one _ _) (mean_le_one _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _)
      (mean_le_one _ fun _ => PMF.coe_le_one _ _)
  simp only [ccaMany, Env.Pr, law_sample, if_true, if_false, Bool.false_eq_true, picker, Prog.serve, challenger, Prog.bind, Prog.pure_eq, Prog.map_eq, sure]
  have rand (i : Fin 2) (c : Fin 8) : mean (unif (Fin 2 → Fin 8)) (fun u => ind (u i = c)) = 8⁻¹ := by
    rw [mean_unif_update (σ := twoSlots) i]
    simp only [update_self, mean_const, mean_ind_eq, unif_apply]
    simp
  have zero : mean (unif (Fin 8)) (fun k => ind (k = 0)) = 8⁻¹ := by simp only [mean_ind_eq, unif_apply]; simp
  erw [mean_congr _ fun w _ => rand _ _]
  simp only [mean_const]
  erw [mean_drawAll (κ := halfWeak) (σ := twoSlots), mean_two]
  simp only [halfWeak, mean_map, mean_bool]
  erw [mean_two, mean_two, mean_two, mean_two]
  simp [mean_map, zero]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num
theorem spends : Spends := fun K₀ K Y κ _ c => by
  have free : Crossed.Free (π := Crossed.Witness.tries) (κ := κ) (σ := twoSlots) id (fun _ => none) (false, false) (1 : Fin 2) (0 : Fin 2) :=
    ⟨rfl, rfl, rfl, by decide, nofun⟩
  refine ⟨⟨le_rfl, fun _ => trivial⟩, ?_⟩
  simp only [Prog.serve, Crossed.gate, if_pos free]
  refine fun sent => ⟨by simp, fun a f => f.2.2.2.2 (false, false)
    (Crossed.held (π := Crossed.Witness.tries) (σ := twoSlots) (false, false) (1 : Fin 2) (0 : Fin 2) sent c) (by simp) ?_⟩
  exact (show a = (1 : Fin 2) from f.2.2.1).symm
end MoulinUnaided.InUse.Witness
