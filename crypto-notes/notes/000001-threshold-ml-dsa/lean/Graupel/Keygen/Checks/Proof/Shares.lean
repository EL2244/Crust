import Graupel.Keygen.Checks.Proof.Odds
/-! # A claim on shares

Values at 0 and at the parties lie on a polynomial of degree below T exactly when the coefficients of degree T and more
of their interpolation vanish. Each such coefficient is linear in the values, so one that does not vanish on the points
gives a vector that is not 0, and a passed test fixes its product with β. -/
noncomputable section
namespace Graupel.Keygen.Checks
open Classical Common Finset Polynomial
open scoped ENNReal
variable {p : ℕ} [hp : Fact p.Prime]

/-- The value a at 0 and y elsewhere. -/
def values (a : ZMod p) (y : ℕ → ZMod p) (i : ℕ) : ZMod p := if i = 0 then a else y i

theorem nodes_inj {H : Finset ℕ} (hH : ∀ i ∈ H, 0 < i ∧ i < p) :
    Set.InjOn (fun i : ℕ => (i : ZMod p)) (insert 0 H : Finset ℕ) := by
  have hlt : ∀ i ∈ insert 0 H, i < p := fun i hi => by
    rcases mem_insert.1 hi with rfl | h
    · exact hp.out.pos
    · exact (hH i h).2
  intro i hi j hj h
  have := (ZMod.natCast_eq_natCast_iff' i j p).1 h
  rwa [Nat.mod_eq_of_lt (hlt i hi), Nat.mod_eq_of_lt (hlt j hj)] at this

theorem onPoly_iff {T : ℕ} {H : Finset ℕ} (hH : ∀ i ∈ H, 0 < i ∧ i < p) (a : ZMod p) (y : ℕ → ZMod p) :
    OnPoly T H a y ↔ ∀ k, T ≤ k →
      (Lagrange.interpolate (insert 0 H) (fun i : ℕ => (i : ZMod p)) (values a y)).coeff k = 0 := by
  have hi := nodes_inj hH
  rw [← degree_lt_iff_coeff_zero]
  constructor
  · rintro ⟨f, hf, h0, hy⟩
    have hv : ∀ i ∈ insert 0 H, f.eval (i : ZMod p) = values a y i := fun i h => by
      rcases mem_insert.1 h with rfl | h
      · simpa [values] using h0
      · rw [values, if_neg (hH i h).1.ne', hy i h]
    rcases lt_or_ge f.degree (#(insert 0 H) : ℕ) with h | h
    · rw [← Lagrange.eq_interpolate_of_eval_eq _ hi h hv]; exact hf
    · exact (Lagrange.degree_interpolate_lt _ hi).trans (h.trans_lt hf)
  · intro h
    refine ⟨_, h, ?_, fun i hiH => ?_⟩
    · simpa [values] using Lagrange.eval_interpolate_at_node (values a y) hi (mem_insert_self 0 H)
    · rw [Lagrange.eval_interpolate_at_node (values a y) hi (mem_insert_of_mem hiH), values, if_neg (hH i hiH).1.ne']

theorem share_holds : ShareClaim := by
  intro p _ ι _ T H a y n₀ n hH hbad
  simp only [onPoly_iff hH] at hbad ⊢
  push Not at hbad
  obtain ⟨j₀, k, hk, hne⟩ := hbad
  set I := Lagrange.interpolate (insert 0 H) (fun i : ℕ => (i : ZMod p)) with hI
  refine (odds_mono fun β h => ?_).trans
    (line (fun j => (I (values (a j) fun i => y i j)).coeff k) (fun h => hne (congrFun h j₀))
      (-(I (values n₀ n)).coeff k)).le
  have e : values (∑ j, β j * a j + n₀) (fun i => ∑ j, β j * y i j + n i) =
      ∑ j, β j • (values (a j) fun i => y i j) + values n₀ n := by
    funext i; by_cases h0 : i = 0 <;> simp [values, h0]
  have := h k hk
  rw [e, map_add, map_sum, coeff_add, finsetSum_coeff] at this
  simp only [map_smul, coeff_smul, smul_eq_mul] at this
  exact eq_neg_of_add_eq_zero_left this
end Graupel.Keygen.Checks
