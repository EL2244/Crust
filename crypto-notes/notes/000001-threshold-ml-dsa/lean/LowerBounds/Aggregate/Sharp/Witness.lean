import LowerBounds.Aggregate.Sharp.Main
import LowerBounds.Aggregate.Seeded.Witness
/-! # A witness at 814 attempts

At the least cap that FIPS 204 allows, the scheme that sends each `w₁` meets the premises for keys from seeds, with the cap
and for each rule past it. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 2000
set_option exponentiation.threshold 1000
variable {N : ℕ} {M Ω₀ : Type} [Fintype M]

theorem Holds.fails814 {A : Scheme Key W1 Seed Signature M Dig N} {w : Lens A.Ω (World N M)} (h : Holds A w)
    (g : A.Ω → Rho → Dig) (j : Fin N) : (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N 814 =>
    ¬ (A.sigOn signer z j (g z.ω z.f)).isSome) ≤ 3 / 2 ^ 55 := by
  have h4 := Holds.late (A := A) (L := 814) g j (α := 1 / 15) (by norm_num)
  rw [show (1 : ℝ) - 1 / 15 = 14 / 15 by norm_num] at h4
  exact (Pr_mono fun z hz => or_iff_not_imp_left.2 fun g => ⟨Sharp.rate_ge_15 (not_not.1 g), hz⟩).trans
    ((Pr_or _ _).trans ((add_le_add (h.bad g j) (h4.trans capTerm_sharp.1)).trans (by norm_num)))

theorem all814 (A : SeededDesign M N 814) (e : A.Ω ≃ Tables M × Ω₀) (h : StockSeeded A e) (hN : N ≤ 2 ^ 40) :
    (Pr fun p : A.Game Rho × (Fin N → Rho) => ¬ A.scheme.AllSign signer (A.honest p)) ≤ N / 2 ^ 53 := by
  have all : (Pr fun z : A.Game Rho => ¬ A.scheme.AllSign signer z) ≤ N * (3 / 2 ^ 55) :=
    (Pr_mono fun z hz => not_forall.1 hz).trans ((Pr_exists_fin _).trans
      ((sum_le_sum fun j _ => (h.holds A e).fails814 (fun ω _ => A.scheme.mu ω j) j).trans (by simp)))
  have t := A.transfer (F := Rho) (fun z => A.scheme.mu z.ω) (fun _ _ _ => rfl) (A.scheme.AllSign signer) (fun _ => [])
    (Q := 0) (fun _ => le_rfl) fun _ _ _ h => h
  rw [card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
  rw [Pr_not] at all ⊢
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  have a2 : (N : ℝ) * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ 1 / 2 ^ 55 :=
    (mul_le_mul_of_nonneg_right n1 (by positivity)).trans (by norm_num)
  have b2 := mul_le_mul_of_nonneg_left a2 n0
  have t' : Pr (A.scheme.AllSign signer) ≤ (Pr fun p : A.Game Rho × (Fin N → Rho) => A.scheme.AllSign signer (A.honest p)) +
    N * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) := t
  generalize (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 512 = y at *
  linarith

/-- **Witness** at 814 attempts, with and without a rule past them. -/
theorem pointsS_meets814 (msg : Fin N → M) [Fintype Ω₀] [Nonempty Ω₀] (hN : N ≤ 2 ^ 20) {pick : Rho → M} (hp : Injective pick) :
    (pointsS msg Ω₀ 814).Sound signer pick N N N (6144 * N + 384) (N / 2 ^ 53) (N / 2 ^ 53) ∧
      (∀ more, (pointsS msg Ω₀ 814).SoundUncapped signer pick more N N N (6144 * N + 384) (N / 2 ^ 53) (N / 2 ^ 53)) := by
  let A := pointsS msg Ω₀ 814
  have all := all814 A _ (stockS msg Ω₀) (hN.trans (by norm_num))
  rw [Pr_not, sub_le_comm] at all
  have late : ∀ j, (Pr fun p : A.Game Rho × (Fin N → Rho) => (∃ i, ¬ (A.scheme.sigOn signer (A.framing pick j p) i
      (update (A.scheme.mu (A.framing pick j p).ω) j (A.scheme.digest (A.framing pick j p).ω j
        (pick (A.framing pick j p).f)) i)).isSome) ∨ Same A.scheme pick j (A.framing pick j p)) ≤ N / 2 ^ 53 := fun j => by
    have t := A.transfer (fun z => update (A.scheme.mu z.ω) j (A.scheme.digest z.ω j (pick z.f))) (fun _ _ _ => rfl)
      (fun z => ¬ ((∃ i, ¬ (A.scheme.sigOn signer z i (update (A.scheme.mu z.ω) j
        (A.scheme.digest z.ω j (pick z.f)) i)).isSome) ∨ Same A.scheme pick j z)) (fun _ => []) (Q := 0) (fun _ => le_rfl)
      fun _ _ _ h => h
    rw [Pr_not, Pr_not, card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
    have hh := (stockS msg Ω₀).holds A _
    exact small_enough hN j ((Pr_or _ _).trans (add_le_add ((Pr_exists_fin _).trans ((sum_le_sum fun i _ =>
      hh.fails814 (fun ω f => update (A.scheme.mu ω) j (A.scheme.digest ω j (pick f)) i) i).trans (by simp))) (hh.Pr_same hp j))) t
  refine ⟨⟨all.trans (Pr_mono fun p h => succeedsS msg Ω₀ _ h), fun j => (Pr_mono fun p h => .inr (sameS msg Ω₀ pick j _ h)).trans (late j)⟩,
    fun more => ⟨all.trans (Pr_mono fun p h => A.scheme.on_of_succeeds signer _ (fun j hj => Option.or_of_isSome hj) h
      (succeedsS msg Ω₀ _ h)), fun j => (Pr_mono fun p h => ?_).trans (late j)⟩⟩
  exact (A.scheme.framed_of_on signer pick _ (fun h => Option.or_of_isSome h) (fun i _ h => Option.or_of_isSome h)
    h).imp_right (sameS msg Ω₀ pick j _)
/-- With these errors the value `p` of `Size65SeededUncappedSharp` is above 1/2 at `N = 2^20`. -/
theorem half_le_814 : (1 : ℝ) / 2 ≤ 1 - 2 ^ 20 / 2 ^ 53 - 2 ^ 20 * (14 / 15) ^ 814 - 2 ^ 20 * (2 ^ 20 / 2 ^ 53 + 1 / 2 ^ 54) -
    2 ^ 20 * (2 ^ 20 + 3) * (2 ^ 20 + 2 ^ 20 + 0) / 2 ^ 255 := by norm_num
end LowerBounds.Aggregate.MLDSA
