import MoulinTracked.Statement.Lines
open Finset
noncomputable section
namespace MoulinTracked.Proof.Game
open MoulinTracked.Lines Moulin

theorem sign_cast (b : Bool) : (sign b : ℝ) = if b then 1 else -1 := by cases b <;> simp [sign]
theorem sign_odd (w : ℤ) (b c : Bool) : Even (w * (sign b * sign c) - w) := by
  cases b <;> cases c <;> simp [sign] <;> exact ⟨-w, by ring⟩
theorem half_cast {x : ℤ} (h : Even x) : ((x / 2 : ℤ) : ℝ) = x / 2 := by
  obtain ⟨y, rfl⟩ := h
  rw [← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero]; push_cast; ring
theorem even_signs {ι : Type} (S : Finset ι) (w : ι → ℤ) (b c : ι → Bool) (e : ℤ) (d : Bool) (h : Even (e + ∑ k ∈ S, w k)) :
    Even (e * sign d + ∑ k ∈ S, w k * (sign (b k) * sign (c k))) := by
  have h1 := even_sum (s := S) (fun k => w k * (sign (b k) * sign (c k)) - w k) fun k _ => sign_odd _ _ _
  have h2 := sign_odd e d true
  rw [sum_sub_distrib] at h1
  have e3 := (h.add h1).add h2
  rw [show sign true = 1 from rfl] at e3
  rwa [show e + ∑ k ∈ S, w k + (∑ k ∈ S, w k * (sign (b k) * sign (c k)) - ∑ k ∈ S, w k) + (e * (sign d * 1) - e) =
    e * sign d + ∑ k ∈ S, w k * (sign (b k) * sign (c k)) by ring] at e3
theorem cast_mixed {ι : Type} (S : Finset ι) (b : Bool) (f : ι → ℤ) (g : ι → ℝ) (h : ∀ l, (f l : ℝ) = g l) :
    ((sign b * ∑ l ∈ S, f l : ℤ) : ℝ) = (if b then 1 else -1) * ∑ l ∈ S, g l := by
  rw [Int.cast_mul, Int.cast_sum, sign_cast]; simp only [h]
theorem value_cast {P : Profile} (A : P.Public) (s : P.Secret) (l : P.Line)
    (h1 : ∑ k : Fin P.length with k.val < 4, (1 : ℤ) = 4)
    (h2 : Even (P.own + ∑ k : Fin P.length with 4 ≤ k.val, P.weight l k)) :
    (Profile.value A s l : ℝ) =
      (40 * sign (s.2.1 l) + ∑ k : Fin P.length with k.val < 4, (Profile.read A s l k : ℝ)) / 4 *
      (P.own * sign (s.2.2.1 l) + ∑ k : Fin P.length with 4 ≤ k.val, (P.weight l k * Profile.read A s l k : ℝ)) := by
  have e1 := even_signs (univ.filter fun k : Fin P.length => k.val < 4) (fun _ => 1) (A l) (fun k => s.1 (P.point l k))
    40 (s.2.1 l) (by rw [h1]; decide)
  have e2 := even_signs _ (fun k : Fin P.length => P.weight l k) (A l) (fun k => s.1 (P.point l k)) P.own (s.2.2.1 l) h2
  simp only [one_mul] at e1
  unfold Profile.value
  rw [Int.cast_mul, half_cast (by exact e1), half_cast (by exact e2)]
  push_cast
  ring
end MoulinTracked.Proof.Game
