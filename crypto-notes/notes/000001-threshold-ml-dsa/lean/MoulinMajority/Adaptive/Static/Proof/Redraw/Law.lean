-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.Law`.
import Common.Hops.Proof.LawVia
import Common.Tools.Mean
import Moulin.Proof.Links.Base.EachLaw
import Moulin.Proof.Majority.Redraw.Law
import MoulinMajority.Adaptive.Static.Proof.FlowBase
import MoulinMajority.Adaptive.Static.Proof.PostPut
open Moulin.Base MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Check (pair_apply mean_given_eq)
open scoped ENNReal
variable {G : Setup} {Ω A B : Type}

theorem avg_bind₀ (p : PMF A) (f : A → PMF B) (g : B → ℝ≥0∞) : avg (p >>= f) g = avg p fun a => avg (f a) g := Common.mean_bind' p f g
theorem avg_map₀ (p : PMF A) (f : A → B) (g : B → ℝ≥0∞) : avg (p.map f) g = avg p fun a => g (f a) := Common.mean_map p f g
theorem avg_pure₀ (a : A) (g : A → ℝ≥0∞) : avg (pure a) g = g a := Common.mean_pure' a g
def pair (p : PMF A) (q : PMF B) : PMF (A × B) := p >>= fun a => q >>= fun b => pure (a, b)
theorem pair_mass (p : PMF A) (q : PMF B) (a : A) (b : B) : pair p q (a, b) = p a * q b := pair_apply p q a b
theorem avg_pair₀ (p : PMF A) (q : PMF B) (g : A × B → ℝ≥0∞) : avg (pair p q) g = avg p fun a => avg q fun b => g (a, b) := by
  simp only [pair, avg_bind₀, avg_pure₀]
theorem avg_given_pair {p : PMF A} (q : PMF B) {C : A → Prop} (h : ∃ a, C a ∧ a ∈ p.support) (g : A × B → ℝ≥0∞) :
    avg (given (pair p q) fun z => C z.1) g = avg (given p C) fun a => avg q fun b => g (a, b) := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨b, hb⟩ := q.support_nonempty
  have hz : (a, b) ∈ (pair p q).support := by
    rw [PMF.mem_support_iff, pair_mass]; exact mul_ne_zero ha' hb
  have norm : mean (pair p q) (fun z => if C z.1 then 1 else 0) =
      mean p fun a => if C a then 1 else 0 :=
    (avg_pair₀ p q _).trans (congrArg (avg p) (funext fun a => Hop.avg_const q (if C a then 1 else 0)))
  refine (mean_given_eq (C := fun z : A × B => C z.1) ⟨(a, b), ha, hz⟩ g).trans ?_
  refine Eq.trans ?_ (mean_given_eq ⟨a, ha, ha'⟩ _).symm
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  by_cases hC : C a
  · simp only [hC, if_true, pair_mass, avg, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    rw [← norm]; ring
  · simp [hC]
theorem balance₂ (μ : PMF Ω) (p : PMF A) (q : PMF B) (K : Ω → Prop) (C : Ω → A → Prop) (Ψ : Ω × A × B → Ω × A × B)
    (φ : Ω → ℝ≥0∞) (ψ : Ω → A → B → ℝ≥0∞) (some : ∀ ω, K ω → ∃ a, C ω a ∧ a ∈ p.support)
    (swap : ∀ ω a b, K ω → C ω a → K (Ψ (ω, a, b)).1 ∧ C (Ψ (ω, a, b)).1 (Ψ (ω, a, b)).2.1 ∧ C (Ψ (ω, a, b)).1 = C ω ∧
      μ (Ψ (ω, a, b)).1 * (p (Ψ (ω, a, b)).2.1 * q (Ψ (ω, a, b)).2.2) = μ ω * (p a * q b) ∧
      φ ω ≤ ψ (Ψ (ω, a, b)).1 (Ψ (ω, a, b)).2.1 (Ψ (ω, a, b)).2.2 ∧ Ψ (Ψ (ω, a, b)) = (ω, a, b)) :
    ∑' ω, μ ω * (if K ω then φ ω else 0) ≤ ∑' ω, μ ω * if K ω then avg (given p (C ω)) (fun a => avg q (ψ ω a)) else 0 := by
  have main := balance Ω (A × B) μ (pair p q) K (fun ω z => C ω z.1) Ψ φ (fun ω z => ψ ω z.1 z.2)
    (fun ω k => by
      obtain ⟨a, ha, ha'⟩ := some ω k
      obtain ⟨b, hb⟩ := q.support_nonempty
      exact ⟨(a, b), ha, by rw [PMF.mem_support_iff, pair_mass]; exact mul_ne_zero ha' hb⟩)
    (fun ω u k c => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := swap ω u.1 u.2 k c
      exact ⟨h1, h2, by simp only [h3], by rw [← pair_mass p q, ← pair_mass p q] at h4; exact h4, h5, h6⟩)
  refine main.trans (le_of_eq (tsum_congr fun ω => ?_))
  split_ifs with k
  · exact congrArg _ (avg_given_pair q (some ω k) _)
  · rfl
theorem balance₁ (μ : PMF Ω) (q : PMF B) (K : Ω → Prop) (Ψ : Ω × B → Ω × B) (φ : Ω → ℝ≥0∞) (ψ : Ω → B → ℝ≥0∞)
    (swap : ∀ ω b, K ω → K (Ψ (ω, b)).1 ∧ μ (Ψ (ω, b)).1 * q (Ψ (ω, b)).2 = μ ω * q b ∧
      φ ω ≤ ψ (Ψ (ω, b)).1 (Ψ (ω, b)).2 ∧ Ψ (Ψ (ω, b)) = (ω, b)) :
    ∑' ω, μ ω * (if K ω then φ ω else 0) ≤ ∑' ω, μ ω * if K ω then avg q (ψ ω) else 0 := by
  have main := balance Ω B μ q K (fun _ _ => True) Ψ φ ψ
    (fun ω _ => let ⟨b, hb⟩ := q.support_nonempty; ⟨b, trivial, hb⟩)
    (fun ω u k _ => let ⟨h1, h2, h3, h4⟩ := swap ω u k; ⟨h1, trivial, rfl, h2, h3, h4⟩)
  refine main.trans (le_of_eq (tsum_congr fun ω => ?_))
  have e : given q (fun _ => True) = q := by
    ext b
    obtain ⟨b', hb⟩ := q.support_nonempty
    rw [given_apply ⟨b', hb, trivial⟩]
    simp [Moulin.Base.mean_const]
  rw [e]; rfl

theorem drawLaw_mass (ω : Draw G) :
    drawLaw ω = unif (Table G) ω.1 * ∏ j, ∏ c, dither (G.roundingRow (G.committee j)) (ω.2 j c) := by
  have law : drawLaw = pair (unif (Table G)) (each G.n fun j => each 64 fun _ => dither (G.roundingRow (G.committee j))) := rfl
  rw [law, pair_mass]
  simp only [Engine.Base.each_apply]
theorem drawLaw_table (ω : Draw G) (T : Table G) : drawLaw (T, ω.2) = drawLaw ω := by
  simp only [drawLaw_mass, PMF.uniformOfFintype_apply]
end MoulinMajority.Adaptive
