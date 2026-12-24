import LowerBounds.Aggregate.Quantum.Proof.Seeded
import LowerBounds.Aggregate.Quantum.Witness.Points
import LowerBounds.Aggregate.Seeded.Standard
/-! # The premises of `Size65Seeded` can be met

The classical parties of `pointsS` meet all premises with a cap of 13,107 attempts, and for every rule past it, that of FIPS 204 among them. The
classical controls serve here too, since classical parties are quantum parties with no register. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum.Witness
open Classical Function Finset _root_.Quantum Common MLDSA
open _root_.Quantum.Textbook (pr)
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 2000
set_option exponentiation.threshold 2000
variable {N L : ℕ} {M : Type} [Fintype M] (msg : Fin N → M) (Ω₀ : Type) [Fintype Ω₀] [Nonempty Ω₀]

/-- The parties of `pointsS`. -/
def plainS : Parties3 (Dig × W1) Seed (Rho ⊕ Rho × Rho × Dig) ((KeyPart × Rho) × Dig) (Dig × Fin L) Nonce
    ((Fin N → KeyPart) × (pointsS msg Ω₀ L).Ω) (Fin N → Option Signature) N where
  St := (Fin N → Pub) × (Fin N → Dig)
  Pub := Fin N → Pub
  S := bare
  S' := bare
  start _ := 1
  start' _ := 1
  setup ω := .ret (fun j => ((World.of ω.1 ω.2.1).key j).pub, fun j => (World.of ω.1 ω.2.1).digest j (msg j))
  shown := Prod.fst
  agg p σ := .ret (send p σ)
  ver st a := toTree (.lift (receiveS st.2 a))
  named _ _ := univ

theorem run_plainS (z : (pointsS msg Ω₀ L).Game Rho) (H' σ) : (tabled (plainS msg Ω₀)).run z.H H' z.ω σ =
    .pure ⟨(pointsS msg Ω₀ L).scheme.out z σ, univ, ((pointsS msg Ω₀ L).scheme.ver ((pointsS msg Ω₀ L).scheme.st z)
      ((pointsS msg Ω₀ L).scheme.out z σ)).run z.H⟩ :=
  (run_tabled ..).trans ((PMF.pure_bind _ _).trans ((law_toTree z.H z.ω.2 _ _ _).trans
    (congrArg (fun b => PMF.pure (Outcome.mk _ univ b)) (Alg3.run_fix z.H z.ω.2 id _).symm)))

omit [Fintype M] in
theorem fits_lift {U B V Y : Type} (c : Seed) (T) : ∀ (xs : List (Dig × W1)) (s : Seed),
    Fits (toTree (U := U) (B := B) (V := V) (Y := Y) (.lift ((check (L := 0) c xs s).fix T id))) 0 0 xs.length
  | [], _ => trivial
  | _ :: xs, _ => ⟨Nat.succ_pos _, fun _ => fits_lift c T xs _⟩

/-- **Witness.** For `N ≤ 2^20` and every rule, the premises hold at `L = 13107` with `p ≥ 1/2`, `N` classical calls and `6144 N + 384`
bits. -/
theorem pointsS_meets (hN : N ≤ 2 ^ 20) {pick : Rho → M} (hp : Injective pick) (more) :
    StockSeeded (pointsS msg Ω₀ 13107) (Equiv.refl _) ∧ (plainS (L := 13107) msg Ω₀).Counts N 0 0 N ∧
      SeededPast signer (pointsS msg Ω₀ 13107) (plainS msg Ω₀) pick more N (6144 * N + 384) (N / 2 ^ 53) (N / 2 ^ 53) ∧
      (1 : ℝ) / 2 ≤ 1 - 4 * (N / 2 ^ 53) - 4 * N * (N / 2 ^ 53) - 1 / 2 ^ 11 - 4 * (N + 1) * N * (14 / 15) ^ 13107 := by
  obtain ⟨h1, -, -, h2, -⟩ := MLDSA.pointsS_meets msg Ω₀ hN hp
  refine ⟨h1, ⟨⟨mass_bare, mass_bare⟩, ⟨le_rfl, fun st a => ?_⟩, 0, 0, by omega, fun _ => ⟨0, 0, le_rfl, trivial⟩,
    fun _ _ => ⟨0, 0, le_rfl, trivial⟩⟩, ⟨(h2 more).complete.trans ?_, fun j => le_trans ?_ ((h2 more).unframed j)⟩, ?_⟩
  · show Fits (toTree (.lift (receiveS st.2 a))) 0 0 N
    unfold receiveS receive
    split_ifs
    · exact (fits_lift _ _ _ _).mono (fun _ e => e) le_rfl le_rfl List.length_ofFn.le
    · trivial
  · rw [Pr_eq_Ex]
    refine Ex_mono fun p => ?_
    split_ifs with a
    · exact (if_pos ⟨a.1.2, a.1.1, a.2.2.2.1, a.2.2.2.2⟩).ge.trans
        ((pr_pure _ _).ge.trans (congrArg (pr · _) (run_plainS msg Ω₀ _ _ _)).ge)
    · exact ENNReal.toReal_nonneg
  · rw [Pr_eq_Ex]
    refine Ex_mono fun p => ?_
    simp only [framesOn]
    split
    · split_ifs <;> norm_num
    · rename_i s hs
      refine ((congrArg (pr · _) (run_plainS msg Ω₀ _ _ _)).trans (pr_pure _ _)).trans_le ?_
      split_ifs with a b
      exacts [le_rfl, (b ⟨s, hs, a.1, a.2.1, mem_univ j⟩).elim, zero_le_one, le_rfl]
  · have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have n1 : (N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
    have d := div_le_div_of_nonneg_right n1 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    have a := mul_le_mul n1 d (by positivity) (by positivity)
    have x0 : (0 : ℝ) ≤ (14 / 15) ^ 13107 := pow_nonneg (by norm_num) _
    have x1 := capTerm_sharp_holds.2
    generalize ((14 : ℝ) / 15) ^ 13107 = x at *
    have x2 : x ≤ 1 / 2 ^ 232 := x1.trans (by norm_num)
    have b := mul_le_mul (mul_le_mul (add_le_add_left n1 1) n1 n0 (by positivity)) x2 x0 (by positivity)
    have c : (4 : ℝ) * (2 ^ 20 / 2 ^ 53) + 4 * (2 ^ 20 * (2 ^ 20 / 2 ^ 53)) + 1 / 2 ^ 11 +
      4 * ((2 ^ 20 + 1) * 2 ^ 20 * (1 / 2 ^ 232)) ≤ 1 / 2 := by norm_num
    clear x1
    linarith

/-- **Witness with a cap.** The same parties play the two games of `Size65SeededCapped` with the same errors. -/
theorem pointsS_capped (hN : N ≤ 2 ^ 20) {pick : Rho → M} (hp : Injective pick) :
    SeededSound signer (pointsS msg Ω₀ 13107) (plainS msg Ω₀) pick N (6144 * N + 384) (N / 2 ^ 53) (N / 2 ^ 53) := by
  obtain ⟨-, -, h0, -⟩ := MLDSA.pointsS_meets msg Ω₀ hN hp
  refine ⟨h0.complete.trans ?_, fun j => le_trans ?_ (h0.unframed j)⟩
  · rw [Pr_eq_Ex]
    refine Ex_mono fun p => ?_
    split_ifs with a
    · exact (if_pos ⟨a.1.2, a.1.1, a.2.2.2.1, a.2.2.2.2⟩).ge.trans
        ((pr_pure _ _).ge.trans (congrArg (pr · _) (run_plainS msg Ω₀ _ _ _)).ge)
    · exact ENNReal.toReal_nonneg
  · rw [Pr_eq_Ex]
    refine Ex_mono fun p => ?_
    unfold frames
    split
    · split_ifs <;> norm_num
    · rename_i s hs
      refine ((congrArg (pr · _) (run_plainS msg Ω₀ _ _ _)).trans (pr_pure _ _)).trans_le ?_
      split_ifs with a b
      exacts [le_rfl, (b ⟨s, hs, a.1, a.2.1, mem_univ j⟩).elim, zero_le_one, le_rfl]
end LowerBounds.Aggregate.Quantum.Witness
