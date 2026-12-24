import Seed.OwnKeys.Proof.Follow
import Seed.OwnKeys.Proof.Cca
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys
open Classical Common Finset Seed.Tree
open scoped ENNReal
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W)
  [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]

def split : Draw N V W L Lb Sd C ≃ ((Fin N → W) × V × Hashes N V W L Lb Sd C) ×
    ((Fin N → W) × (Fin N → Sd) × ((Fin N → V) × (Fin N → W)) × (W × L) × (Fin N → V × W)) where
  toFun ω := ((ω.2.r, ω.1, ω.2.H), ω.2.digest, ω.2.seed, ω.2.a, ω.2.wv, ω.2.eh)
  invFun z := (z.1.2.1, ⟨z.1.1, z.1.2.2, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
theorem guess_eq (𝒜 : Adversary N V W L Lb Sd EK C) (β : Bool) :
    guess x k 𝒜 β = (prob (real x k β) 𝒜 fun b _ _ => b = true).toReal := by
  unfold guess
  rw [chance_eq Call.step {} (fun (d : (Fin N → W) × V × Hashes N V W L Lb Sd C) s u => answer x k β d.1 d.2.1 d.2.2 s u),
    ← prob_comp split]
  rfl
theorem prob_exists_le {Ω Q α ι : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] (rep : Rep Ω Q R) (𝒜 : Prog Q R α)
    (E : ι → α → Ω → List Q → Prop) (s : Finset ι) :
    prob rep 𝒜 (fun a ω xs => ∃ i ∈ s, E i a ω xs) ≤ ∑ i ∈ s, prob rep 𝒜 (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [prob, val_const]
  | insert i s hi ih =>
    rw [sum_insert hi]
    refine le_trans (prob_mono _ _ fun a ω xs h => ?_) ((prob_or_le rep 𝒜 (E i) _).trans (by gcongr))
    simpa using h

theorem hidden : Hidden (N := N) (V := V) (L := L) (Lb := Lb) x k := by
  intro h0 𝒜 q hq
  rw [guess_eq, guess_eq]
  refine (close_of_maps (follows x k h0 true) (follows x k h0 false) 𝒜 fun b _ => b = true).trans ?_
  have h1 : prob (ideal x k) 𝒜 (fun _ ω xs => ¬ good x k ω xs) ≤ q * (N / Fintype.card W) + (q * (1 / Fintype.card V) +
      ((Fintype.card V / Fintype.card L + q * (1 / Fintype.card L)) +
        ∑ j, prob (ideal x k) 𝒜 fun _ ω xs => Ever xs fun ys => hitK k ω ys j)) := by
    refine le_trans (prob_mono _ _ (E' := fun _ ω xs => Ever xs (hitR ω) ∨ Ever xs (hitS x k ω) ∨ Ever xs (hitV ω) ∨
      ∃ j ∈ univ, Ever xs fun ys => hitK k ω ys j) fun _ ω xs h => ?_) ?_
    · by_contra h'
      push Not at h'
      exact h ⟨h'.1, h'.2.1, h'.2.2.1, fun j => h'.2.2.2 j (mem_univ _)⟩
    · refine (prob_or_le _ _ _ _).trans (add_le_add (badR x k 𝒜 q hq) ((prob_or_le _ _ _ _).trans
        (add_le_add (badS x k 𝒜 q hq) ((prob_or_le _ _ _ _).trans (add_le_add (badV x k 𝒜 q hq) ?_)))))
      exact prob_exists_le _ 𝒜 (fun j _ ω xs => Ever xs fun ys => hitK k ω ys j) univ
  have fin : ∀ (a : ℕ) (T : Type) [Fintype T] [Nonempty T], (a : ℝ≥0∞) / Fintype.card T ≠ ∞ := fun a T _ _ =>
    ENNReal.div_ne_top (by simp) (by simp)
  have fin1 : ∀ (T : Type) [Fintype T] [Nonempty T], (1 : ℝ≥0∞) / Fintype.card T ≠ ∞ := fun T _ _ => by simp
  have hs : (∑ j, prob (ideal x k) 𝒜 fun _ ω xs => Ever xs fun ys => hitK k ω ys j) ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun _ _ => prob_ne_top _ _ _
  have a1 := ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (fin N W)
  have a2 := ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (fin1 V)
  have a3 := ENNReal.add_ne_top.2 ⟨fin (Fintype.card V) L, ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (fin1 L)⟩
  have a4 := ENNReal.add_ne_top.2 ⟨a3, hs⟩
  have a5 := ENNReal.add_ne_top.2 ⟨a2, a4⟩
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a1, a5⟩) h1).trans ?_
  rw [ENNReal.toReal_add a1 a5, ENNReal.toReal_add a2 a4, ENNReal.toReal_add a3 hs,
    ENNReal.toReal_add (fin _ L) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (fin1 L)),
    ENNReal.toReal_sum fun _ _ => prob_ne_top _ _ _]
  have h2 : ∑ j, (prob (ideal x k) 𝒜 fun _ ω xs => Ever xs fun ys => hitK k ω ys j).toReal ≤
      ∑ j : Fin N, ((k.cca (toCca x k 𝒜 j) true - k.cca (toCca x k 𝒜 j) false) + (k.fails + 2 * q / Fintype.card W)) :=
    sum_le_sum fun j _ => by linarith [hitK_le x k 𝒜 j, cca_false_le x k 𝒜 j q hq]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one]
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl h2))) (le_of_eq ?_)
  ring
end Seed.OwnKeys
