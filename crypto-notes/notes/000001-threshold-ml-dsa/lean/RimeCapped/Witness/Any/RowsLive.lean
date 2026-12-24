import RimeCapped.Witness.Any.RowsClaims
import RimeCapped.Witness.Any.Wins
import RimeCapped.Witness.Any.Zero
import RimeCapped.Witness.RowsAdmitOf
import RimeCapped.Witness.Quadratic
import RimeCapped.Proof.Any.Rows.All
/-! # The premises of the bound in numbers hold together at each of the nineteen rows -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Real Common Row
open RimeCapped.Wit (exists_ball admissible_of quadratic flat_ball flat_peak log_le expo)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem widest_sound (r : Ints) : (widest r).Sound := ⟨fun _ h => h, fun _ _ h => h, fun _ _ h => ⟨h.1, fun z hz => by
  have := h.2 z hz
  convert this using 3
  exact Iff.rfl⟩⟩
theorem widest_check (r : Ints) (y) : (widest r).check 0 fun _ => some y := by
  refine ⟨?_, fun z hz => le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ h => ?_))) (Nat.zero_le _)⟩
  · simp [bare, Row.excess, energy]; positivity
  · have := (h _ rfl).2
    simp [bare, nu, Row.inner, Row.shift, turn, scale_zero, hz] at this
    exact absurd this (not_lt.2 (by positivity))
theorem guess_counted {G : Sharing} (D : Draws G) (x msg) : Counted D (guess D x msg) 4 1 := fun _ =>
  ⟨⟨zero_le, fun _ => ⟨(by decide : 1 ≤ 4), fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
theorem rowsLive : RowsLive := fun r hr C => by
  intro G
  have F : Fit G _ _ := Rows.rowsFit r hr _ (widest_sound r) C (1 / 2 ^ 60) 0
  obtain ⟨D, near, -, -, key, checks, -⟩ := samplers_strong G (r.choice (1 / 2 ^ 60) 0)
    (by simp [Ints.choice, RimeCapped.Ints.choice]; positivity) (by simp [Ints.choice, RimeCapped.Ints.choice])
    (by simp [Ints.choice, RimeCapped.Ints.choice]) (by simp [Ints.choice, RimeCapped.Ints.choice]) ∅
  obtain ⟨I⟩ : Nonempty (Places r.m) := Early.nonempty_places F.row.1.sizes.2.2.1
  obtain ⟨c, ho⟩ : ∃ c : Challenge, c ∈ Ball := exists_ball.elim fun _ h => ⟨_, h⟩
  obtain ⟨s1, s2, g, -⟩ := F.widths
  have k : (Key.of 0 0 : Key G) ∈ D.key.support := key 0 0 (fun _ => by
      rw [exactPiece]
      split_ifs
      · exact (PMF.mem_support_map_iff _ _ _).2 ⟨0, zero_key, smul_zero _⟩
      · exact zero_gauss₂ (by positivity) (by positivity))
    fun X => by have v := (F.sizes.2.2 _ X.2).2.2; exact zero_gauss₂ (by positivity) (by positivity)
  have s := checks (fun _ _ => some (I, c)) fun _ _ => ⟨(I, c), rfl, ho⟩
  have p : (Key.of 0 0 : Key G).Passes fun _ _ => some (I, c) := fun i _ S _ => (rest_zero i S).symm ▸ widest_check r _
  have b : ∀ r ∈ rows, 4 + (2 * r.shape.N + 3 * r.K + 7) * (1 + 1) ≤ 2 ^ 128 := by decide +kernel
  refine ⟨widest_sound r, by norm_num, D, near, mean_pos k (mean_pos s (by rw [ind_pos p]; exact zero_lt_one)), fun msg =>
    ⟨guess_counted D _ _, b r hr, fun w => lt_of_lt_of_le (ENNReal.toReal_pos ?_ ?_) (wins G D w 0 msg).1⟩⟩
  · exact (mean_pos k (mean_pos s (by rw [ind_pos ⟨rfl, p⟩]; exact zero_lt_one))).ne'
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)

theorem rowsAdmit : RowsAdmit := fun r hr hn hm => by
  refine ⟨⟨flat_ball, flat_peak⟩, ?_⟩
  have key (a : r.m ≤ 40 ∧ 0 < r.fm ∧ r.fm ≤ 2 ^ 16 ∧ 16 ≤ r.fe) := fun pos L1 L2 sum => admissible_of quadratic (ρ := bare r) a.1 hm
    (v1 := r.shape.m0 * r.variance r.X1) (v2 := r.shape.m0 * r.variance r.X2)
    (δ := r.chi * (1 - (1 - r.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / r.bB) - r.chi * (1 - (1 - r.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / r.bA))
    rfl rfl rfl rfl (add_sub_cancel _ _) pos L1 L2 (le_trans sum (sub_le_sub_left (log_le a.2.1 a.2.2.1 a.2.2.2) (r.nr / 2 ^ 16)))
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact absurd (by decide) hn
    | refine key (by decide) ?_ ?_ ?_ ?_ <;>
        norm_num [bare, expo, Ints.variance, threeOfFive, fiveOfNine, sevenOfTen, threeOfFiveStock]

theorem refused : Refused := fun G D ⟨i, hi, S, hS⟩ h w 𝒜 => by
  rw [tied]
  refine odds_zero fun O _ v _ c => ?_
  rw [Verified] at c
  rcases k : v.state.key with _ | t <;> rw [k, Option.elim] at c
  · exact (RimeCapped.Wit.can_pure.1 c).mp trivial
  · exact h _ _ ((of_eq_true ((is_forged O _ _ _).eq _ c).symm).2.1 i hi S hS)
end RimeCapped.Any.Wit
