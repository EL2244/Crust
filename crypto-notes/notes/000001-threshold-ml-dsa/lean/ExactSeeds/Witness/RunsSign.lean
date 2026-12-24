import ExactSeeds.Proof.Runs
import ExactSeeds.Witness.Runs
import ExactSeeds.Witness.RunsCarried
/-! # Honest runs at the four profiles, and runs of two attempts -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Completes ExactSeeds.Proof ExactSeeds.Proof.Loop
open LowerBounds.Exact (fixedHash)

/-- At each of the four profiles, for every hash, matrix, short key, message and corrupt set that sends its true messages, an honest run on `k` attempts
and `g` gates gives with positive chance a signature that the stock verifier accepts. -/
theorem profiles_sign {Γ : Profile} (hΓ : Γ = three ∨ Γ = seventeen ∨ Γ = named ∨ Γ = short) (H : Bytes → Out) {ρ : Rule} (z : ρ.Z)
    {C : Finset (Fin Γ.N)} (hC : #C ≤ Γ.f) (a : Rho × Mat) {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (msg : Bytes)
    {k g : ℕ} (hk : 0 < k) (hg : 0 < g) : ∃ x : Session Γ ρ, x.msg = msg ∧
      ∃ o ∈ (outcome H C k a s (sign H C · x k g)).support, ∃ σ ∈ o.1,
        accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True := by
  have v : Γ.Valid ∧ Γ.σ = design := by
    rcases hΓ with rfl | rfl | rfl | rfl
    exacts [⟨three_valid, rfl⟩, ⟨seventeen_valid, rfl⟩, ⟨named_valid, rfl⟩, ⟨short_valid, rfl⟩]
  obtain ⟨x, rfl, F⟩ := fits_met v.1 z hC h1 h2 msg
  have := canSign H Γ ρ C k a s x k g F v.2 hk hg le_rfl
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff] at this
  obtain ⟨o, ho, c⟩ := this
  obtain ⟨σ, e⟩ := Option.ne_none_iff_exists'.1 c
  exact ⟨x, rfl, o, ho, σ, e, accepted H Γ ρ C k a s x k g o σ F e (.inl ⟨hk, hg, le_rfl, ho⟩)⟩

/-- In a run of two attempts with two gates, the second attempt goes on if the first gives no signature. It takes the second gate if
the first attempt had no mark, and else the first gate. -/
theorem two_attempts (H : Bytes → Out) (σ : Slots) (B : ℤ) (A : Mat) (s : Pair) (mu : Bytes) (y y' : Vec 5 ℤ) (m m' : Vec 6 ℤ) :
    inTurn (fixedHash H) σ B A s mu [y, y'] [m, m'] = honest (fixedHash H) σ B A s mu y m >>= fun o =>
      o.elim (honest (fixedHash H) σ B A s mu y' (if AllClear H σ A s mu y then m' else m)) fun x => pure (some x) := by
  rw [inTurn_cons]
  split_ifs with c
  · rw [inTurn_one]
  · rw [honest_marked c, pure_bind, Option.elim_none, ← inTurn_one, inTurn_cons, inTurn_cons]
    simp only [inTurn_nil]
/-- With one gate, a first attempt that has no mark and gives no signature ends the run. -/
theorem one_gate (H : Bytes → Out) (σ : Slots) (B : ℤ) (A : Mat) (s : Pair) (mu : Bytes) (y y' : Vec 5 ℤ) (m : Vec 6 ℤ) :
    inTurn (fixedHash H) σ B A s mu [y, y'] [m] =
      honest (fixedHash H) σ B A s mu (if AllClear H σ A s mu y then y else y') m := by
  rw [inTurn_cons]
  split_ifs with c
  · rw [inTurn_no_gate]
    exact (congrArg _ (funext fun o => by cases o <;> rfl)).trans (bind_pure _)
  · rw [inTurn_one]
end ExactSeeds.Witness
