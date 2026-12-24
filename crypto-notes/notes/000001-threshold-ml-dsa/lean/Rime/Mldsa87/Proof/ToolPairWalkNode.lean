import Rime.Mldsa87.Proof.ToolLookGrow
import Rime.Mldsa87.Proof.ToolLookQuiet
import Rime.Mldsa87.Proof.ToolLookWalkTree
import Rime.Mldsa87.Proof.ToolPairPlan
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Pairs
open Classical Common Matrix Finset Function Quantum.Deep.Looks
variable {B C Y U A W α : Type} [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A]

def Agrees (R : C → Option Y) (Ψ : Joint B C Y U A) : Prop := ∀ b w, Ψ b w ≠ 0 → ∀ c u, R c = some u → w.1 c = u
def note (w : C → Y) (x : C) (D : C → Option Y) : PMF ((Y × Unit) × (C → Option Y)) :=
  .pure ((w x, ()), update D x (some (w x)))
def Keeps (mk : C → Y → W) (E : α → Prop) (p : Prog C (fun _ => Y × Unit) α) (R : C → Option Y) (Ψ : Joint B C Y Unit A) :
    Prop := ∀ b w, Ψ b w ≠ 0 → ∀ r ∈ (lawWith (note w.1) p R).support, E r.1 → Met mk r.2
namespace Walking
theorem real_agrees {R : C → Option Y} {L : Finset C} (hR : ∀ c, R c ≠ none ↔ c ∈ L) {Ψ : Joint B C Y U A} (h : Agrees R Ψ) :
    On (fun i : Real B C Y U A => ∀ c ∈ L, i.2.1 c = R c) (real L Ψ) := by
  have e : On (fun i : Real B C Y U A => ∀ c ∈ L, i.2.1 c = R c) (emb Ψ) := by
    intro i hi c hc
    obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero hi
    have h1 : i.2.1 = some ∘ f := by by_contra n; exact hf (if_neg n)
    have h2 : Ψ i.1 (f, i.2.2) ≠ 0 := by intro z; exact hf (by simp [h1, z])
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 ((hR c).2 hc)
    rw [h1, hu, Function.comp_apply]
    exact congrArg some (h _ _ h2 c u hu)
  refine on_rot_of (fun i j hij => ?_) _ e
  have ee : i.1 = j.1 ∧ i.2.2 = j.2.2 := by by_contra n; exact hij (if_neg n)
  have g : gen Lᶜ i.2.1 j.2.1 ≠ 0 := by unfold genR at hij; rwa [if_pos ee] at hij
  obtain ⟨x, hx, agree⟩ := agree_of_gen g
  have same (c : C) (hc : c ∈ L) : i.2.1 c = j.2.1 c := agree c fun u => (mem_compl.1 hx) (u ▸ hc)
  exact ⟨fun h c hc => (same c hc).symm.trans (h c hc), fun h c hc => (same c hc).trans (h c hc)⟩
theorem leaf [Nonempty Y] {S : Regs} (a : C → Y → A) (mk : C → Y → W) (E : α → Prop) (x : α) {L : Finset C} {R : C → Option Y}
    (hR : ∀ c, R c ≠ none ↔ c ∈ L) {Ψ : Joint S.Basis C Y Unit A} (ag : Agrees R Ψ) (kp : Keeps mk E (.ret x) R Ψ) :
    √(Walk.P a E (.ret x) Ψ) ≤ Looks.size (Met mk) (real L Ψ) := by
  have hP : Walk.P a E (.ret x) Ψ = if E x then ∑ w, ∑ b, ‖Ψ b w‖ ^ 2 else 0 := by
    simp only [Walk.P, Tree.real, mass]; split_ifs <;> simp
  by_cases e : E x
  swap
  · rw [hP, if_neg e, Real.sqrt_zero]; exact Rot.len_nonneg _
  by_cases z : ∀ b w, Ψ b w = 0
  · rw [hP, if_pos e]; simp [z]; exact Rot.len_nonneg _
  push Not at z
  obtain ⟨b, w, hz⟩ := z
  have met : Met mk R := kp b w hz (x, R) (by simp [lawWith]) e
  obtain ⟨c, c', u, u', ne, hc, hc', hm⟩ := met
  have all : cut (fun i : Real S.Basis C Y Unit A => Met mk i.2.1) (real L Ψ) = real L Ψ := by
    funext i
    unfold cut
    split_ifs with h
    · rfl
    · by_contra n
      have r := real_agrees hR ag i (Ne.symm n)
      exact h ⟨c, c', u, u', ne, by rw [r c ((hR c).1 (by simp [hc])), hc], by rw [r c' ((hR c').1 (by simp [hc'])), hc'], hm⟩
  rw [Looks.size, all, len_real, hP, if_pos e]
theorem weight_quiet {O : Type} [Fintype O] (a : C → Y → A) (mk : C → Y → W) (L L' : Finset C)
    {κ : O → DB C (Y × U) → Matrix B B ℂ} (h : Local (fun _ => L') κ) {β : ℝ} (hβ : 0 ≤ β) (ψ : Real B C Y U A → ℂ) :
    ∑ o, weight mk L β (actR a (κ o) *ᵥ ψ) ≤ weight mk L β ψ ∧ ∑ o, len (actR a (κ o) *ᵥ ψ) ^ 2 ≤ len ψ ^ 2 := by
  have nR (v : Real B C Y U A → ℂ) : ∑ o, len (actR a (κ o) *ᵥ v) ^ 2 ≤ len v ^ 2 :=
    Walk.norm_blocks h (fun e => lift a e.1 e.2) v _ fun _ => Walk.actR_vec a _ v
  refine ⟨?_, nR ψ⟩
  unfold weight Looks.size
  simp only [Looks.cut_actR a, sum_add_distrib, ← mul_sum]
  have := nR (cut (fun i => Met mk i.2.1) ψ)
  have := nR (cut (fun i => One mk L i.2.1) ψ)
  have := nR (cut (fun i => Both mk L i.2.1) ψ)
  have := mul_le_mul_of_nonneg_left (nR ψ) hβ
  linarith
theorem combine {O : Type} [Fintype O] (x w l : O → ℝ) {W₀ l₀ c : ℝ} (hx : ∀ o, 0 ≤ x o) (hw : ∀ o, 0 ≤ w o) (hc : 0 ≤ c)
    (h : ∀ o, √(x o) ≤ √(w o) + c * l o) (sw : ∑ o, w o ≤ W₀) (sl : ∑ o, l o ^ 2 ≤ l₀ ^ 2) (hl : 0 ≤ l₀) :
    √(∑ o, x o) ≤ √W₀ + c * l₀ := by
  have sq (o : O) : x o ≤ (√(w o) + c * l o) ^ 2 := by
    rw [← Real.sq_sqrt (hx o)]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h o) 2
  have m := sqrt_sum_add_sq_le univ (fun o => √(w o)) fun o => c * l o
  have a1 : √(∑ o, √(w o) ^ 2) ≤ √W₀ := Real.sqrt_le_sqrt ((sum_congr rfl fun o _ => Real.sq_sqrt (hw o)).trans_le sw)
  have a2 : √(∑ o, (c * l o) ^ 2) ≤ c * l₀ := Real.sqrt_le_iff.2 ⟨by positivity, by
    simp only [mul_pow, ← mul_sum]; exact mul_le_mul_of_nonneg_left sl (sq_nonneg c)⟩
  exact (Real.sqrt_le_sqrt (sum_le_sum fun o _ => sq o)).trans (m.trans (add_le_add a1 a2))
end Walking
end Quantum.Deep.Pairs
