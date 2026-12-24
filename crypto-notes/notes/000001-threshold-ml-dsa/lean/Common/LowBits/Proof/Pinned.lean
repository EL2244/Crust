import Common.LowBits.Proof.Loop
/-! # Enough probes leave one point -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators Matrix

/-- The linear form that gives coefficient `j` of `c δ`. -/
def form (x : Option Row) (j e : Fin 256) : ℝ :=
  x.elim 0 fun r => if e ≤ j then (r.c (j - e) : ℝ) else -(r.c (j - e) : ℝ)
/-- The low bits behind coefficient `j` of element `i` take the value `b`. -/
def At (t0 : Vec 6 ℤ) (i : Fin 6) (b : ℤ) (x : Option Row) (j : Fin 256) : Prop :=
  ∃ r ∈ x, r.u (finProdFinEquiv (i, j)) - scale r.c t0 (finProdFinEquiv (i, j)) = b
theorem cuts_iff (t0 : Vec 6 ℤ) (i : Fin 6) (δ : Fin 256 → ℝ) (x : Option Row) : (∃ r ∈ x, Cuts t0 i δ r) ↔
    ∃ j, (At t0 i 261691 x j ∧ form x j ⬝ᵥ δ < 0) ∨ (At t0 i (-261691) x j ∧ 0 < form x j ⬝ᵥ δ) := by
  cases x with
  | none => simp [At]
  | some r => simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Cuts, At]; rfl

theorem scale_split (c : Fin 256 → ℤ) (t0 : Vec 6 ℤ) (x : Vec 6 ℝ) (i : Fin 6) (j : Fin 256) :
    scale c x (finProdFinEquiv (i, j)) = (scale c t0 (finProdFinEquiv (i, j)) : ℤ) +
      times c (fun e => x (finProdFinEquiv (i, e)) - t0 (finProdFinEquiv (i, e))) j := by
  have h1 : (finProdFinEquiv (i, j)).divNat = i := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))
  have h2 : (finProdFinEquiv (i, j)).modNat = j := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))
  simp only [scale, ringMul, times, h1, h2, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ℝ), Int.cast_neg,
    Int.cast_id, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

/-- A point that fits a row gives a direction that the row does not cut. -/
theorem not_cuts {t0 : Vec 6 ℤ} {x : Vec 6 ℝ} {r : Row} (h : ∀ k, |r.u k - scale r.c x k| ≤ 261691) (i : Fin 6) :
    ¬ Cuts t0 i (fun e => x (finProdFinEquiv (i, e)) - t0 (finProdFinEquiv (i, e))) r := by
  rintro ⟨j, hj⟩
  have := abs_le.1 (h (finProdFinEquiv (i, j)))
  rw [scale_split r.c t0] at this
  rcases hj with ⟨e, lt⟩ | ⟨e, lt⟩
  · have e' : (r.u (finProdFinEquiv (i, j)) : ℝ) - (scale r.c t0 (finProdFinEquiv (i, j)) : ℤ) = 261691 := by
      exact_mod_cast e
    linarith [this.2]
  · have e' : (r.u (finProdFinEquiv (i, j)) : ℝ) - (scale r.c t0 (finProdFinEquiv (i, j)) : ℤ) = -261691 := by
      exact_mod_cast e
    linarith [this.1]

theorem rate {f e : ℝ} {L : ℕ} (hf : f ≤ 1 / 2) (he : L * 2 ^ 27 * e ≤ 1) :
    1 / 25000000 ≤ (1 - f) / (19 * 523383) - L * e := by
  have : L * e ≤ 1 / 2 ^ 27 := by rw [le_div_iff₀ (by positivity)]; linarith
  have : (1 / 2 : ℝ) / (19 * 523383) ≤ (1 - f) / (19 * 523383) := by gcongr; linarith
  norm_num at *
  linarith

theorem free_direction {t0 : Vec 6 ℤ} {N : ℕ} {rows : Fin N → Option Row} {x : Vec 6 ℝ}
    (hx : Fits (List.ofFn rows).reduceOption x) (ne : x ≠ fun k => (t0 k : ℝ)) :
    ∃ i, ∃ δ ≠ 0, ∀ n, ¬ ∃ j, (At t0 i 261691 (rows n) j ∧ form (rows n) j ⬝ᵥ δ < 0) ∨
      (At t0 i (-261691) (rows n) j ∧ 0 < form (rows n) j ⬝ᵥ δ) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  refine ⟨i, fun e => x (finProdFinEquiv (i, e)) - t0 (finProdFinEquiv (i, e)),
    Function.ne_iff.2 ⟨j, sub_ne_zero.2 hk⟩, fun n => ?_⟩
  rw [← cuts_iff]
  rintro ⟨r, hr, hc⟩
  refine not_cuts (hx r ?_) i hc
  simpa [List.reduceOption, List.mem_ofFn] using ⟨n, hr⟩

theorem pinned (cut : AttemptCut) (pos : ∀ A, 0 ≤ fine A) (bound : ConeBound) : Pinned := by
  intro H pre L a s N hs hA hf
  have one (i : Fin 6) := bound (Option Row) (probeLaw H pre L a s) N form (At (low (image a.2 s)) i 261691)
    (At (low (image a.2 s)) i (-261691)) (1 / 25000000) (by norm_num) fun δ hδ =>
      ((rate hf hA).trans (probe_cut cut pos H pre L a hs i hδ)).trans_eq (chance_congr fun x _ => cuts_iff _ i δ x)
  refine (chance_mono fun rows _ h => h.elim fun x hx => free_direction hx.1 hx.2).trans
    ((chance_exists_le _ _).trans ((sum_le_sum fun i _ => one i).trans_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, cone, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  norm_num only
end Common.LowBits
