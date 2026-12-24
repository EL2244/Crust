import Block.Engine.Proof.Witness.CtlRun
import Block.Engine.Proof.Witness.CtlShape
import MoulinUnaided.Proof.EngineWitness.CtlShapeLost
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (cell_zero cen_self co_intCast natAbs_le_size size_le_iff size_sq_le)
export MoulinUnaided.Engine (Witness.Ctl.cen_zero)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup} (X : Plot G) {j : Party G} (τ : Tape G) (k : Coins G) {D : Scene G}

theorem rest_ph (V m : Field G → O) (r : O × O) (i : Fin 656) :
    D.rest V m r (.ph i) = cen Q ((π0 : ℤ) • (V (.ct i) - m (.ct i)) - D.s.a i * r.1) := rfl
theorem rest_e0 (V m : Field G → O) (r : O × O) (i : Fin 1) :
    D.rest V m r (.e0 i) = cen QK (V (.ka i) - m (.ka i) - D.s.ka i * r.1) := rfl
theorem log_sub (f : Field G) : (X.log j τ D).1 f - (X.log j τ D).2.1 f = X.ring D 0 (mine j τ D 0 1) f :=
  add_sub_cancel_left _ _
theorem exact_inl (L : Layout G) (val : Spot → Fq) (x : Spot) : L.exact val (.inl x) = val x := rfl
theorem exact_inr (val : Spot → Fq) (y : Fin 728 × Cell) :
    D.L.exact val (.inr y) = val ((D.pair y.1).1, y.2) * val ((D.pair y.1).2, y.2) := rfl
theorem kept_shares : ∃ g, (X.kept j τ k D).σ = Sum.elim (fun y => cell (D.phase τ.x y.1) y.2) g := by
  unfold Plot.kept; exact ⟨_, rfl⟩
theorem kept_inl (x : Spot) : (X.kept j τ k D).σ (.inl x) = cell (D.phase τ.x x.1) x.2 := by
  obtain ⟨g, e⟩ := kept_shares X τ k (j := j) (D := D)
  rw [e, Sum.elim_inl]
theorem values_eq (hct : ∀ B γ m i, X.ring B γ m (.ct i) = 0) :
    D.values (X.kept j τ k D).σ (D.rest (X.log j τ D).1 (X.log j τ D).2.1 (0, 0)) =
      D.L.exact fun y => cell (D.phase τ.x y.1) y.2 := by
  have hv (i : Fin 656) : D.rest (X.log j τ D).1 (X.log j τ D).2.1 (0, 0) (.ph i) = 0 := by
    rw [rest_ph, log_sub, hct, smul_zero, mul_zero, sub_zero, cen_zero]
  have hl (x : Spot) : D.values (X.kept j τ k D).σ (D.rest (X.log j τ D).1 (X.log j τ D).2.1 (0, 0)) (.inl x) =
      cell (D.phase τ.x x.1) x.2 := by
    rw [Sound.values_inl, hv, cell_zero, add_zero, kept_inl]
  funext v
  rcases v with x | y
  · rw [hl, exact_inl]
  · rw [Sound.values_inr, hl, hl, exact_inr]
theorem seen_true (hct : ∀ B γ m i, X.ring B γ m (.ct i) = 0)
    (h : D.Sound (X.log j τ D).1 (X.log j τ D).2.1 (X.log j τ D).2.2 (X.kept j τ k D)) :
    ∀ y ∈ (X.ran j τ k D).2.2, y.2 = y.1.on (D.L.exact fun y => cell (D.phase τ.x y.1) y.2) + y.1.2 := by
  obtain ⟨r, hr, -, -, h⟩ := h
  obtain rfl : (0, 0) = r := Option.some.inj hr
  rw [values_eq X τ k hct] at h
  exact h
theorem one_on (v : Var) (σ : Var → Fq) : (one v).on σ = σ v := by
  rw [Form.on, sum_eq_single v (fun b _ hb => mul_eq_zero_of_left (Pi.single_eq_of_ne hb _) _) (by simp)]
  exact (congrArg (· * σ v) (Pi.single_eq_same v 1)).trans (one_mul _)
theorem not_sound_moved (hH : Lone D) (hct : ∀ B γ m i, X.ring B γ m (.ct i) = 0) {g : Fq}
    (h : X.total j τ k D (.inr (0, 0)) = D.L.exact (fun y => cell (D.phase τ.x y.1) y.2) (.inr (0, 0)) + g)
    (hg : g + X.ε ≠ 0) : ¬ D.Sound (X.log j τ D).1 (X.log j τ D).2.1 (X.log j τ D).2.2 (X.kept j τ k D) := fun hs => by
  have e := forged_seen (sh := fun f => f.on (X.total j τ k D) + f.2) (ε := X.ε) (sg := k.1.2) hH ⟨0, 0, []⟩
  have h1 := seen_true X τ k hct hs _ (e ▸ List.mem_singleton_self _)
  simp only [one_on, h] at h1
  exact hg (by linear_combination h1)
theorem not_sound_long (h : ∀ B m, X.ring B 0 m (.ka 0) = (2 ^ 27 : ℤ)) :
    ¬ D.Sound (X.log j τ D).1 (X.log j τ D).2.1 (X.log j τ D).2.2 (X.kept j τ k D) := by
  rintro ⟨r, hr, hg, -⟩
  obtain rfl : (0, 0) = r := Option.some.inj hr
  generalize hv : D.rest (X.log j τ D).1 (X.log j τ D).2.1 (0, 0) = v at hg
  have hs : size (((2 ^ 27 : ℤ) : O)) ≤ 2 ^ 27 := size_le_iff.2 fun i => by rw [co_intCast]; split_ifs <;> norm_num
  have h0 : v (.e0 0) = (2 ^ 27 : ℤ) := by
    rw [← hv, rest_e0, log_sub, h, mul_zero, sub_zero, cen_self (lt_of_le_of_lt (Nat.mul_le_mul_left 2 hs) (by norm_num))]
  have h1 : (2 ^ 27 : ℤ) ^ 2 ≤ len2 fun s : {s // D.Has (1 : Fin 2) s} => v s := by
    rw [len2_eq]
    refine le_trans ?_ (single_le_sum (f := fun s : {s // D.Has (1 : Fin 2) s} => lenSq (v s))
      (fun _ _ => lenSq_nonneg _) (mem_univ ⟨.e0 0, rfl⟩))
    have := natAbs_le_size (v (.e0 0)) 0
    have h2 := size_sq_le (v (.e0 0))
    rw [h0, co_intCast, if_pos rfl] at this
    rw [h0] at h2 ⊢
    refine le_trans (pow_le_pow_left₀ (by norm_num) ?_ 2) h2
    exact_mod_cast this
  have h2 : (len2 fun s : {s // D.Has (1 : Fin 2) s} => v s : ℝ) ≤ (128 * √(5 * 2 ^ 39 / 25) + 1120) ^ 2 := hg 1
  have h3 : √(5 * 2 ^ 39 / 25 : ℝ) ≤ 331700 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h4 : ((2 : ℝ) ^ 27) ^ 2 ≤ (len2 fun s : {s // D.Has (1 : Fin 2) s} => v s : ℝ) := by exact_mod_cast h1
  have h5 : (128 * √(5 * 2 ^ 39 / 25) + 1120 : ℝ) ^ 2 ≤ (128 * 331700 + 1120) ^ 2 := by gcongr
  exact absurd (h4.trans (h2.trans h5)) (by norm_num)
end MoulinBlock.Engine.Witness.Ctl
