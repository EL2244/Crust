import ExactSeeds.Joined.Witness.SuiteFrame
import ExactSeeds.Joined.Witness.SetupMet
import ExactSeeds.Joined.Statement.KeyClaims
/-! # All premises on key generation and batches can be met at once -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common
open Prep.Key.Design (program)
open SeedEngine (Sets)
open scoped BigOperators ENNReal

variable (b : Bool) (C : Finset (Fin 9)) (plus : Sets (Fin 9) 4) (within : C ⊆ plus.1) (expandA : Rho → Mat)
/-- Key generation and batches among the nine holders. -/
def suite : Suite (nine b) (runs b C plus within) where
  K := Keygen.design (key C plus within 0) expandA
  X := Keygen.profile _ _
  π := Keygen.picker _ _
  holder := .refl _
  J := setup b C plus within
theorem suite_rings : (suite b C plus within expandA).E.Paired 256 ∧
    (suite b C plus within expandA).E.Rings 256 (suite b C plus within expandA).X.used :=
  ⟨Keygen.paired _ _, .inl rfl, fun r => r.elim⟩
/-- **Key generation fits,** for each function in place of ExpandA and each corrupt set within a set of four. -/
theorem suite_fits : (suite b C plus within expandA).Fits expandA C (q ^ 11) where
  design := Keygen.design_ok ..
  matrix := rfl
  sets := ⟨rfl, (map_refl (s := C)).symm, (map_refl (s := plus.1)).symm⟩
  points _ := ⟨rfl, rfl⟩
  zero := (setup_fits b C plus within 0).zero.2
  rings := ⟨(by decide : 2 ≤ 9), ⟨.two, mem_univ _⟩, Subset.rfl, by norm_num,
    SeedEngine.Proof.least_paired (suite_rings b C plus within expandA).1 (suite_rings b C plus within expandA).2⟩
  programs x z h := by
    cases h
    exact ⟨(SeedEngine.Witness.Exact.fields_le (G := (Keygen.design (key C plus within 0) expandA).setting) _
      fun _ c => c.elim).trans_eq (Fintype.card_fin 9), (Keygen.picker_get ..).trans_ne nofun, Keygen.shape _ _, Keygen.separates _ _,
      rfl, rfl⟩
/-- The coin of a level of key generation meets a node with chance under `2⁻²²⁰`. -/
theorem key_node_le : (program (Keygen.order (key C plus within 0) expandA)).nodeChance ≤ .ofReal (1 / 2 ^ 220) := by
  have least := (suite_fits false C plus within expandA).rings.2.2.2.2
  have card : Fintype.card (suite false C plus within expandA).E.Rg ≤ 3 := by
    let code : SeedEngine.Ring3 Bool Empty → Option Bool | .two => none | .odd m => some m | .more r => r.elim
    refine (Fintype.card_le_of_injective code fun a c h => ?_).trans_eq (by decide)
    rcases a with _ | _ | ⟨⟨⟩⟩ <;> rcases c with _ | _ | ⟨⟨⟩⟩ <;> simp_all [code]
  unfold SeedEngine.Setting.Program.nodeChance
  refine (sum_le_card_nsmul _ _ (((7 : ℕ) : ℝ≥0∞) * (15 / (q ^ 11 : ℕ))) fun c _ => ?_).trans ?_
  · rw [show ((program (Keygen.order (key C plus within 0) expandA)).blocks c).length = 7 from List.length_replicate]
    gcongr
    exact least c (mem_univ _)
  · rw [card_univ, nsmul_eq_mul]
    refine (mul_le_mul_left (Nat.cast_le.2 card) _).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    norm_num
theorem key_node_lt : (program (Keygen.order (key C plus within 0) expandA)).nodeChance < 1 / 2 ^ 200 := by
  refine (key_node_le C plus within expandA).trans_lt ?_
  rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (by finiteness), ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num
theorem batch_rounds (A : Mat) (x z) (h : (setup b C plus within A).X.parse x = some z) : z.prog.last ≤ 151 := by
  cases h
  exact (Prep.Witness.Full.last_eq ..).le
theorem keysMet : KeysMet := by
  refine ⟨nine true, rfl, by decide, rfl, fun expandA C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 4) few (by decide : 4 ≤ Fintype.card (Fin 9))
  exact ⟨_, suite true C ⟨U, card⟩ sub expandA, runs_fits .., runs_sized .., suite_fits .., (suite_rings ..).1, (suite_rings ..).2,
    (by decide : 9 ≤ 2 ^ 32), rfl, rfl, Keygen.places_le _ _, fun ν => ⟨ν, _, rfl, rfl, Keygen.last_le _ _,
      key_node_lt C ⟨U, card⟩ sub expandA⟩,
    fun A => ⟨setup_fits .., (setup_rings ..).1, (setup_rings ..).2, (by decide : 10 ≤ 2 ^ 32), Prep.Witness.Full.places_le _,
      ⟨(0, none), (picker_first _).trans_ne nofun⟩, batch_rounds true C _ sub A⟩⟩
end ExactSeeds.Joined.Witness
