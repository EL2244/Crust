import ExactSeeds.Specified.Witness.Paging
import ExactSeeds.Specified.Witness.Batches
import ExactSeeds.Specified.Witness.Keygen
import ExactSeeds.Joined.Witness.SetupMet
import ExactSeeds.Prep.Main
/-! # All premises on the whole protocol on the engine as specified can be met at once -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness
open Classical Finset Function Common
open Shares (Engine)
open SeedEngine (Sets)
open Joined.Witness (nine key runs slot_zero runs_fits runs_sized fits_met)
open Joined.Witness.Blocks
open scoped BigOperators ENNReal

theorem inherits : Inherits := ⟨fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

variable (C : Finset (Fin 9)) (plus : Sets (Fin 9) 4) (within : C ⊆ plus.1)
/-- The set-up for batches at a matrix. -/
def setup (A : Mat) : Setup (nine true) (runs true C plus within) where
  D := Batches.design (key C plus within A)
  X := Batches.profile _
  π := Batches.picker _
  online _ := some univ
  holder := .refl _
  bits := .refl _
  digest := .refl _
theorem setup_fits (A : Mat) : (setup C plus within A).Fits A C (q ^ 11) where
  design := Batches.design_ok _
  matrix := rfl
  slots := rfl
  sets := ⟨rfl, (map_refl (s := C)).symm, (map_refl (s := plus.1)).symm⟩
  points _ := ⟨rfl, rfl, rfl⟩
  zero := (Joined.Witness.setup_fits true C plus within A).zero
  rings := ⟨(by decide : 2 ≤ 10), ⟨.two, mem_univ _⟩, Subset.rfl, by norm_num, Batches.least _⟩
  programs x z h :=
    let ⟨a, b, c, d⟩ := (Batches.serves _).2.2.2 x z h
    ⟨a, b, c, d, by cases h; exact (Batches.asked_good _ _).2.2.2⟩
variable (expandA : Rho → Mat)
/-- Key generation and batches among the nine holders. -/
def suite : Suite (nine true) (runs true C plus within) where
  K := Keygen.design (key C plus within 0) expandA
  X := Keygen.profile _ _
  π := Keygen.picker _ _
  holder := .refl _
  J := setup C plus within
theorem suite_rings : (suite C plus within expandA).E.Paired 256 ∧
    (suite C plus within expandA).E.Rings 256 (suite C plus within expandA).X.used :=
  ⟨Keygen.paired _ _, .inl rfl, fun r => r.elim⟩
theorem suite_fits : (suite C plus within expandA).Fits expandA C (q ^ 11) where
  design := Keygen.design_ok ..
  matrix := rfl
  sets := ⟨rfl, (map_refl (s := C)).symm, (map_refl (s := plus.1)).symm⟩
  points _ := ⟨rfl, rfl⟩
  zero := (Joined.Witness.setup_fits true C plus within 0).zero.2
  rings := ⟨(by decide : 2 ≤ 9), ⟨.two, mem_univ _⟩, Subset.rfl, by norm_num,
    SeedEngine.Proof.least_paired (suite_rings C plus within expandA).1 (suite_rings C plus within expandA).2⟩
  programs x z h := by
    cases h
    exact ⟨(SeedEngine.Witness.Exact.fields_le (G := (Keygen.design (key C plus within 0) expandA).setting) _
      fun _ c => c.elim).trans_eq (Fintype.card_fin 9), (Keygen.picker_get ..).trans_ne nofun, Keygen.shape _ _, Keygen.separates _ _,
      rfl, rfl⟩
/-- The coin of a level of key generation meets a node with chance under `2⁻²²⁰`. -/
theorem key_node_le : (Prep.Key.Design.program (Keygen.order (key C plus within 0) expandA)).nodeChance ≤ .ofReal (1 / 2 ^ 220) := by
  have least := (suite_fits C plus within expandA).rings.2.2.2.2
  have card : Fintype.card (suite C plus within expandA).E.Rg ≤ 3 := by
    let code : SeedEngine.Ring3 Bool Empty → Option Bool | .two => none | .odd m => some m | .more r => r.elim
    refine (Fintype.card_le_of_injective code fun a c h => ?_).trans_eq (by decide)
    rcases a with _ | _ | ⟨⟨⟩⟩ <;> rcases c with _ | _ | ⟨⟨⟩⟩ <;> simp_all [code]
  unfold SeedEngine.Setting.Program.nodeChance
  refine (sum_le_card_nsmul _ _ (((7 : ℕ) : ℝ≥0∞) * (15 / (q ^ 11 : ℕ))) fun c _ => ?_).trans ?_
  · rw [show ((Prep.Key.Design.program (Keygen.order (key C plus within 0) expandA)).blocks c).length = 7 from List.length_replicate]
    gcongr
    exact least c (mem_univ _)
  · rw [card_univ, nsmul_eq_mul]
    refine (mul_le_mul_left (Nat.cast_le.2 card) _).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    norm_num
/-- The codes of the coins, and messages as numbers. -/
def kit : Kit (suite C plus within expandA) where
  keys := Keygen.codes _ _
  batches _ := Batches.codes _
  write₀ m := (Fintype.equivFin (Keygen.design (key C plus within 0) expandA).setting.Msg m : ℕ)
  write A m := (Fintype.equivFin (Batches.design (key C plus within A)).setting.Msg m : ℕ)
  degree := ⟨rfl, fun _ => rfl⟩
theorem card_cols : Fintype.card (Option (Fin 1) × ZMod 9) = 18 := by decide
theorem kit_good : (kit C plus within expandA).Good where
  keys x y h := by cases h; exact Keygen.follows _ _
  batches A x y h := by cases h; exact Batches.follows ..
  kinds := ⟨Keygen.wide .., fun _ => Batches.wide ..⟩
  read₀ := Keygen.read_write _ _
  read _ := Batches.read_write _
  short₀ rid U := by
    refine (seed_under (E := (suite C plus within expandA).E)
      ⟨fun | .two => under_two | .odd m => under_odd m | .more r => r.elim, under_res, card_rings, card_sums, both_bits⟩
      (key_under (Keygen.design (key C plus within 0) expandA) (n := 12600) (c := 6308) under_res ?_ rfl (Keygen.places_le ..))
      (Fintype.card_fin 9) (Fintype.card_fin 1) (by decide : SeedEngine.parts 19 = 190) (t := 7) rfl rid U).mono (by norm_num)
    change Fintype.card (KeyBatch.Family × Fin 350 × Option (Fin 1) × ZMod 9) ≤ _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_cols]
    decide
  short A rid U := (seed_under (E := (setup C plus within A).E)
    ⟨fun | .two => under_two | .odd m => under_odd m | .more r => r.elim, under_res, card_rings, card_sums, both_bits⟩
    (design_under (Batches.design (key C plus within A)) (n := 49161) (f := 4) rfl card_cols (Batches.circuit _).small.1 rfl)
    (Fintype.card_fin 9) (Fintype.card_fin 1) (by decide : SeedEngine.parts 28 = 406) (t := 9) rfl rid U).mono (by norm_num)
  run x U := ((one_under (runs true C plus within) rfl under_K (le_refl 4)).prod (Joined.Witness.Blocks.Under.fin
    (Joined.Witness.Blocks.Under.all (fun _ => Joined.Witness.Blocks.Under.all (fun c => Joined.Witness.Blocks.Under.all
      (fun _ : Option Unit => under_K c) (b := 2) (by simp)) (b := 3) (by decide)) (Fintype.card_fin 9).le))).mono (by norm_num)

/-- **The instance fits,** in both forms. -/
theorem paging_fits (aes : Bool) : ((kit C plus within expandA).paging aes).Fits expandA C (numbers (q ^ 11)) where
  keys := ⟨suite_fits .., top_reads aes (kit_good ..) _, rfl⟩
  batches A := ⟨setup_fits .., low_reads aes (kit_good ..) _ A⟩
  runs := ⟨runs_fits .., run_reads aes (kit_good ..) _⟩
  covers _ _ := iff_of_false (notMem_empty _) (notMem_empty _)
theorem paging_sized (aes : Bool) {m n t} (w : Within m n t) :
    ((kit C plus within expandA).paging aes).Sized (numbers (q ^ 11)) 256 256 m n t (2 ^ 30) := by
  have few : Fintype.card (Fin 9) ≤ 25 := by decide
  have s := streams_le (runs true C plus within) (runs_sized ..).most (by decide) w
  obtain ⟨⟨-, a, -, b, -⟩, -⟩ := below w
  obtain ⟨-, (c : n.hashes ≤ 2 ^ 126), (d : n.steps ≤ 2 ^ 84), (e : n.tests ≤ 2 ^ 72), f, g⟩ := id w
  have s₀ := s _ le_rfl
  have s₁ := s 1 (by norm_num)
  exact ⟨⟨rfl, le_rfl, le_rfl, le_rfl⟩, ⟨atSpec _ _ (suite_rings ..).1 (suite_rings ..).2 few (by decide : 19 ≤ 30) (by decide : 9 ≤ 2 ^ 32)
      (below w).1 (by unfold allReads; omega), fun _ => reads_le _ few _⟩,
    fun A => atSpec _ _ (Batches.paired _) (Batches.rings _) few (by decide : 28 ≤ 30) (by decide : 10 ≤ 2 ^ 32) (below w).2 (by omega),
    ⟨fun A => ⟨Batches.paired _, Batches.rings _, capped few (by decide : 28 ≤ 30) (by decide : 10 ≤ 2 ^ 32) (below w).2⟩,
      ⟨runs_sized .., (by omega : n.hashes + n.steps ≤ 2 ^ 128), (by omega : n.tests ≤ 2 ^ 80), f⟩, rfl, by decide⟩,
    run_cost _ (runs_sized ..).most (by decide) w⟩
theorem key_node_lt : (Prep.Key.Design.program (Keygen.order (key C plus within 0) expandA)).nodeChance < 1 / 2 ^ 200 := by
  refine (key_node_le C plus within expandA).trans_lt ?_
  rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (by finiteness), ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num

/-- **The instance.** -/
theorem instance_met (aes : Bool) : ((kit C plus within expandA).paging aes).Instance expandA C (numbers (q ^ 11)) (2 ^ 30) aes
    (setUp (kit C plus within expandA) aes (0 : Fin 9)) where
  fits := paging_fits ..
  sized _ _ _ := paging_sized _ _ _ _ aes
  keys := ⟨⟨by simp only [suite, Prep.Key.Nine.bare], by simp only [suite, Prep.Key.Nine.bare], Keygen.places_le _ _⟩,
    fun ν => ⟨ν, _, rfl, rfl⟩, fun x y h => by cases h; exact ⟨Keygen.last_le _ _, key_node_lt ..⟩, (streamed aes (kit_good ..)).1⟩
  batches A := ⟨Prep.deals _ _ (setup_fits ..).design, Batches.places_le _, fun x y h => by cases h; exact Batches.rounds_le .., (streamed aes (kit_good ..)).2 A⟩
  orders A := ⟨fun x y h => by
      obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
      change (if _ then some _ else none) = _ at h
      split_ifs at h
      cases h
      obtain ⟨_, _, e⟩ | e := Batches.read_cases _ z.prog <;> rw [e]
      exacts [le_rfl, Nat.zero_le _],
    fun ν => ⟨⟨(ν, some none), _, _, rfl, rfl, Batches.get_order _ false 0 fun _ => rfl, rfl, rfl, fun a h => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
        exact ⟨rfl, rfl⟩⟩,
      (ν, none), _, _, rfl, rfl, Batches.get_gates _, rfl, _, Batches.gates_rings _, notMem_erase _ _⟩⟩
  everyone := ⟨⟨(fits_met true ∅ (by decide)).2.2.1, rfl, rfl, rfl, rfl, (by norm_num : 32 ≤ 2 ^ 16)⟩, fun A x y h => ⟨by
    obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
    change (if _ then some _ else none) = _ at h
    split_ifs at h
    cases h
    obtain ⟨_, _, e⟩ | e := Batches.read_cases _ z.prog <;> rw [e] <;>
      exact eq_univ_of_forall fun j => mem_filter.2 ⟨mem_univ _, mem_univ _⟩, rfl⟩⟩
  formed := formed aes
  served := served _ aes _ (by decide) (by decide) fun _ h => (notMem_empty _ h).elim

/-- **All premises hold together.** -/
theorem met : Met := by
  refine ⟨small_within, nine true, ⟨rfl, rfl, rfl, (fits_met true ∅ (by decide)).2.2.1, rfl⟩, fun aes expandA C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 4) few (by decide : 4 ≤ Fintype.card (Fin 9))
  exact ⟨_, _, _, _, _, _, instance_met C ⟨U, card⟩ sub expandA aes⟩
end ExactSeeds.Joined.Specified.Witness
