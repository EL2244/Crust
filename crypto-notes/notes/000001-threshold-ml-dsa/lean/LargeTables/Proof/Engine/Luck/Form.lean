import LargeTables.Proof.Engine.Luck.Chance

/-! The chance that the weights of the test of form hide points that do not fit. -/
noncomputable section
namespace LargeTables.Engine.Luck
open Finset Function Classical Common SeedEngine
open scoped ENNReal Polynomial

section
variable {H σ : Type} {k : Ring H σ} {S S₀ : Finset H} {d d' : ℕ} {y : H → k.P}
theorem fits_of_extend (h₀ : #S₀ = d + 1) (h : ∀ l ∈ S, k.extend S₀ y (k.pts.x l) = y l) : k.Fits S d y := by
  have := (Ring.has_through (k := k) (.id _) S₀ y).extended (by omega) S
  rw [h₀, Nat.add_sub_cancel] at this
  exact (this.congr h fun _ => rfl).fits
theorem fits_low (le : d ≤ d') (h : k.Fits S d' y) (h' : k.Fits S d' fun j => k.pts.x j ^ (d' - d) * y j) (hS : d' - d + d' < #S) : k.Fits S d y := by
  obtain ⟨g, a, b⟩ := h
  obtain ⟨g', a', b'⟩ := h'
  have e : Polynomial.X ^ (d' - d) * g = g' := Interp.ext k.pts.x S (fun i _ j _ h => k.pts.apart i j h) _ _
    (Polynomial.natDegree_mul_le.trans_lt ((add_le_add (Polynomial.natDegree_X_pow_le _) a).trans_lt hS)) (by omega) fun j hj => by simp [b j hj, b' j hj]
  refine ⟨g, ?_, b⟩
  by_cases z : g = 0
  · simp [z]
  · have := Polynomial.nontrivial_iff.1 (nontrivial_of_ne g 0 z)
    rw [← e, Polynomial.natDegree_X_pow_mul _ z] at a'; omega
end

open Setting
variable {G : Setting} {ρ : G.Rg} {P : G.Program}
theorem held_nonempty (ok : G.Ok) (g : P.Good) (x : G.Held ρ) : (P.held x).used.Nonempty := by
  have u : (univ : Finset G.σ).Nonempty := ⟨G.base, mem_univ _⟩
  cases x with
  | prog x => exact (g.wires ρ x).1
  | seed | root | iota => exact (ok.shapes ρ).1.1 ▸ u
  | blind => exact (ok.shapes ρ).2.1 ▸ u
  | last => exact singleton_nonempty _
  | _ => exact u
theorem mem_rings (g : P.Good) {x : G.Held ρ} (h : P.slice x ≠ 0) : ρ ∈ P.rings := by
  have lift (l : G.Lift ρ) (h : (P.lift ρ l).isSome) : ρ ∈ P.rings := let ⟨u, e⟩ := Option.isSome_iff_exists.1 h; (g.lifts ρ l u e).1
  cases x with
  | prog x => exact (g.wires ρ x).2.1 fun e => h (by simp [Program.slice, e])
  | seed l => exact lift l (by by_contra c; simp [Program.slice, c] at h)
  | root l | iota l => exact lift l (Program.isSome_of_liftRound h)
  | level => by_contra c; simp [Program.slice, c] at h
  | _ => by_contra c; simp [Program.slice, c] at h

theorem form_le (ok : G.Ok) (g : P.Good) {S : Finset G.H} (hS : G.f' + Fintype.card G.σ ≤ #S) (y : G.H → G.Pts) {x₀ : G.Held ρ} (h₁ : P.slice x₀ ≠ 0)
    (h₂ : ∀ t, x₀ ≠ .form t) (h₃ : ¬ (G.kind ρ).Fits S ((P.held x₀).deg G.f) (y · ρ x₀)) :
    mean (unif G.Coins) (fun c => ind (∃ r : (G.Λ ρ)[X], r.natDegree ≤ G.f' ∧ ∀ l ∈ S,
      r.eval (algebraMap _ _ ((G.kind ρ).pts.x l)) = P.formPoint l (y l) c ρ)) ≤ 2 / residues (G.Λ ρ) := by
  have hρ := mem_rings g h₁
  have pos : 0 < Fintype.card G.σ := Fintype.card_pos_iff.2 ⟨G.base⟩
  obtain ⟨S₀, sub, card⟩ := exists_subset_card_eq (s := S) (n := G.f' + 1) (by omega)
  let k := G.kind ρ
  let e (x : G.Held ρ × Bool) (j : G.H) : G.P ρ := (if x.2 then k.pts.x j ^ (G.f' - (P.held x.1).deg G.f) else 1) * y j ρ x.1
  obtain ⟨x, tx, l, hl, ne⟩ : ∃ x, P.Tested x ∧ ∃ l ∈ S, k.extend S₀ (e x) (k.pts.x l) ≠ e x l := by
    by_contra c
    push Not at c
    have le : (P.held x₀).deg G.f ≤ G.f' := Ring.Shape.deg_le ..
    have a := fits_of_extend card (c (x₀, false) ⟨h₁, h₂, nofun⟩)
    simp only [e, Bool.false_eq_true, if_false, one_mul] at a
    rcases le.eq_or_lt with u | u
    · exact h₃ (u ▸ a)
    · have b := fits_of_extend card (c (x₀, true) ⟨h₁, h₂, fun _ => u⟩)
      have := card_pos.2 (held_nonempty ok g x₀)
      exact h₃ (fits_low le a b (by unfold Ring.Shape.deg f' at *; omega))
  let syn (z : G.H → G.Λ ρ) : G.Λ ρ := ∑ j ∈ S₀, k.pts.weight (k.pts.x l) S₀ j • z j - z l
  refine le_trans (mean_ind_mono _ fun c _ hq => ?_) (grouped_le {x | P.Tested x} (P.formPair ρ)
    (fun x => (k.extend S₀ (e x) (k.pts.x l) - e x l) • P.formScale ρ x) (syn fun j => k.glue (y j ρ <| .form ·)) ⟨P.formPair ρ x, fun z => ne ?_⟩)
  · obtain ⟨r, q₁, q₂⟩ := hq
    have z : syn (fun j => P.formPoint j (y j) c ρ) = 0 := by
      have := Ring.Has.point (k := k.toRing) (φ := k.up) ⟨r, q₁, q₂, fun _ => rfl⟩ sub (by omega) hl
      simp only [syn, Algebra.smul_def]; exact sub_eq_zero.2 this
    rw [← z]
    simp only [syn, Program.formPoint, if_pos hρ, smul_add, sum_add_distrib, smul_sum, Ring.extend, sub_smul, sum_smul, sub_mul, sum_mul, sum_sub_distrib]
    rw [sum_comm]
    simp only [e, mul_smul, smul_mul_assoc, mul_comm (P.formScale ρ _), k]
    abel
  · rw [filter_filter] at z
    exact sub_eq_zero.1 ((g.checks ρ hρ).2.2.2.2.2 _ _ z x tx rfl)

end LargeTables.Engine.Luck
