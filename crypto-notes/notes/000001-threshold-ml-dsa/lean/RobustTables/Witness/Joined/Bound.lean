import RobustTables.Witness.Joined.Cleared
import RobustTables.Witness.Whole.Bound

/-! # Joined accounts beside the run: the whole bound in numbers -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly Finset Function Classical SeedEngine MoulinTables MoulinTables.Wire Firm Firm.Knit
open MoulinCores (bits)
open Adaptive.Records (Scheme)
open RobustTables.Batch.Numbers (b)
set_option exponentiation.threshold 1100

/-- **On the data of the witnesses, with digests of 64 bytes, the whole bound of `JoinedLattices` is the terms for signatures, `2^-92` and the last term,** at up to `2^65` attempts,
`2^128` calls and `2^120` moves. The terms for signatures and the last term get no figure. -/
theorem game_bound {p : Profile} {d} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {θ C U Γ} (met : Met p d X) (fits : KnitFits J θ C U Γ 64)
    (Q : ℕ) (hQ : Q ≤ 2 ^ 65) (a : ℝ) (A : KeyShown → J.Player C (Bytes × Sig)) (calls : ∀ w, (A w).Calls (2 ^ 128) (2 ^ 128) (2 ^ 120)) :
    let G := whole U Q A; let E := J.oracles C (fun _ => unif Out) (drawn 17 d); let n := (J.Y.most + 2) * 2 ^ 120
    let B := forger C U.1 Q (reduce C U.1 Q (drawn 17 d) (roundings 17) fun w => Course.unshown U (unsworn U (A w)))
    (J.Y.Γ.beside p.N False E).Pr G ≤ ∑ j, (J.Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) + bits 92 +
      1.002 * (2 ^ (0.19 + a / 256) * max (latticeTerm B (2 ^ 128 + 1088 * n) (66 * n)) (bits a)) := by
  have L := (MainJoined.joinedLattices p X J d C U Q _ a A _ _ _ fits.fine fits.ok met.fit met.dev hQ calls).1
  intro G E n B
  have P := price_met fits E G
  have f := Batch.Witness.factors_le fits.holders
  have pos : 0 ≤ (2 : ℝ) ^ (0.19 + a / 256) * max (latticeTerm B (2 ^ 128 + 1088 * n) (66 * n)) (bits a) :=
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le ((Real.rpow_pos_of_pos two_pos _).le.trans (le_max_right _ _))
  have z := mul_le_mul_of_nonneg_right f pos
  have hn : n = 3 * 2 ^ 120 := by simp only [n, fits.most]
  have v : (Q : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hQ
  have far : bits Row.three.farBits = 1 / 2 ^ 160 := by simp only [Row.farBits]; exact b 160
  have t₁ : factors p.N * ((3 * ((2 ^ 128 + 2 ^ 120 : ℕ) : ℝ) + 34 * (n : ℝ)) * bits 256) ≤ 1 / 2 ^ 125 := by
    rw [b 256, hn]
    push_cast
    calc _ ≤ (1.002 : ℝ) * ((3 * (2 ^ 128 + 2 ^ 120) + 34 * (3 * 2 ^ 120)) * (1 / 2 ^ 256)) := by norm_num at f ⊢; linarith
      _ ≤ _ := by norm_num
  have t₂ : factors p.N * MoulinTables.floor Q (2 ^ 128 + 1088 * n) (66 * n) ≤ 1 / 2 ^ 93 := by
    rw [hn]
    simp only [MoulinTables.floor, Row.floor, far, b 217, b 299, b 333, b 490]
    calc _ ≤ (1.002 : ℝ) * (1 / 2 ^ 217 + 1 / 2 ^ 299 + (66 * (3 * 2 ^ 120) + 1) * (1 / 2 ^ 333) +
          (2 ^ 128 + 1088 * (3 * 2 ^ 120) + 2 ^ 18 * (66 * (3 * 2 ^ 120) + 1)) * (66 * (3 * 2 ^ 120) + 1) * (1 / 2 ^ 490) + 2 * 2 ^ 65 * (1 / 2 ^ 160)) := by
            push_cast; gcongr <;> norm_num
      _ ≤ _ := by norm_num
  have w : bits 123 + 1 / 2 ^ 125 + 1 / 2 ^ 93 ≤ bits 92 := by rw [b 123, b 92]; norm_num
  change _ ≤ price E G (bits 256) (2 ^ 128) (2 ^ 120) + J.R.price C (2 ^ 128 + 2 ^ 120) n + factors p.N * ((3 * ((2 ^ 128 + 2 ^ 120 : ℕ) : ℝ) + 34 * (n : ℝ)) * bits 256 +
    MoulinTables.floor Q (2 ^ 128 + 1088 * n) (66 * n) + 2 ^ (0.19 + a / 256) * max (latticeTerm B (2 ^ 128 + 1088 * n) (66 * n)) (bits a)) at L
  rw [mul_add, mul_add] at L
  change price E G (bits 256) (2 ^ 128) (2 ^ 120) + J.R.price C (2 ^ 128 + 2 ^ 120) n ≤ _ at P
  refine L.trans ((add_le_add P (add_le_add (add_le_add t₁ t₂) z)).trans ?_)
  generalize 1.002 * (2 ^ (0.19 + a / 256) * max (latticeTerm B (2 ^ 128 + 1088 * n) (66 * n)) (bits a)) = R
  generalize ∑ j, (J.Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) = S
  linarith

end RobustTables.Witness.Knitted
