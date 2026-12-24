import ExactSeeds.SlotSpecified.Statement.Approvers
import ExactSeeds.SlotSpecified.Witness.Met
import ExactSeeds.SlotBatch.Witness.JoinApprovers
/-! # The data of `Witness.Met` under the profile with 17 approvers -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Approvers
open Classical Finset Function Common
open SlotRuns (Engine)
open SlotBatch.Witness SlotBatch.Witness.Join.Approvers
open SlotBatch.Witness.Join (given least_le)
open ExactSeeds.Joined.Witness.Blocks (seed_under key_stream kind_under under_two under_odd under_res card_rings card_sums both_bits)
open ExactSeeds.Joined.Specified.Witness (numbers reads_le)
open scoped BigOperators

variable (κ : Eight) (lever brief again : Bool)
open ExactSeeds.Joined.Witness ExactSeeds.Joined.Witness.Blocks in
theorem few_bits (x U) : Blocks.Under (Use.seed (G := engine κ lever brief) x U).Ans 756498 :=
  ((SlotBatch.Joined.Witness.one_under _ rfl under_K (le_refl 4) (Fintype.card_fin 9).le).prod (Blocks.Under.fin (Blocks.Under.all (fun _ => Blocks.Under.all (fun c =>
    Blocks.Under.all (fun _ : Option (Fin 9) => under_K c) (b := 10) (by simp)) (b := 3) (by decide)) (Fintype.card_fin 25).le))).mono
      (by norm_num)
/-- The set-up for batches at a matrix. -/
def batches (A : Mat) : Setup (profile lever) (engine κ lever brief) where
  D := Batches.design κ A
  X := Batches.profile κ A lever
  π := Batches.picker κ A lever
  online _ := some univ
  holder := .refl _
  slot := .refl _
  bits := .refl _
  digest := .refl _
  keyed := Join.keyed lever
theorem batches_fit (A : Mat) : (batches κ lever brief A).Fits A κ.C (Engine.least brief) where
  design := Batches.design_ok ..
  matrix := rfl
  slots := rfl
  sets := ⟨rfl, (map_refl (s := κ.C)).symm, (map_refl (s := κ.plus.1)).symm⟩
  points _ := ⟨rfl, rfl, rfl⟩
  stands _ := ⟨rfl, rfl, rfl⟩
  rings := ⟨(by decide : 2 ≤ 26), ⟨.two, mem_univ _⟩, Subset.rfl, (engine_fits κ lever brief).size.1,
    fun c hc => (least_le brief).trans (Batches.least κ A lever c hc)⟩
  programs x z h :=
    let ⟨a, b, c, d⟩ := (Batches.serves κ A lever).2.2.2 x z h
    ⟨a, b, c, d, by cases h; exact (Batches.asked_good _ _ _ _).2.2.2⟩
variable (expandA : Rho → Mat)
/-- Key generation and batches among the 25 holders. -/
def both : Suite (profile lever) (engine κ lever brief) where
  K := Keygen.design κ expandA again
  X := Keygen.profile κ expandA again (given lever)
  π := Keygen.picker κ expandA again (given lever)
  holder := .refl _
  slot := .refl _
  J := batches κ lever brief
  keyed := Join.keyed lever
theorem both_fit : (both κ lever brief again expandA).Fits expandA κ.C (Engine.least brief) where
  design := Keygen.design_ok ..
  matrix := rfl
  sets := ⟨rfl, (map_refl (s := κ.C)).symm, (map_refl (s := κ.plus.1)).symm⟩
  points _ := ⟨rfl, rfl⟩
  stands _ := ⟨rfl, rfl⟩
  keyed := ⟨fun _ => rfl, fun x z h c w s k o a => by
    cases h
    refine Keygen.out_ne κ expandA again (given lever) ?_ ⟨c, w, rfl, a, k⟩
    cases c
    exacts [by cases w <;> exact k.elim, nofun, nofun]⟩
  rings := ⟨(by decide : 2 ≤ 25), ⟨.two, mem_univ _⟩, Subset.rfl, (engine_fits κ lever brief).size.1, fun c hc => (least_le brief).trans
    (SeedEngine.Proof.least_paired (Keygen.paired κ expandA again) (Keygen.rings κ expandA again (given lever)) c hc)⟩
  programs x z h :=
    let ⟨a, b, c, d⟩ := (Keygen.serves κ expandA again (given lever)).each x z h
    ⟨a, b, c, d, by cases h; exact ⟨rfl, rfl⟩⟩
/-- The codes of the coins, and messages as numbers. -/
def kit : Kit (both κ lever brief again expandA) where
  keys := Keygen.codes κ expandA again
  batches A := Batches.codes κ A
  write₀ := (Prep.Key.Wide.coding (Keygen.design κ expandA again).setting.Msg).1.2
  write A m := (Fintype.equivFin (Batches.design κ A).setting.Msg m : ℕ)
  degree := ⟨rfl, fun _ => rfl⟩
theorem kit_good : (kit κ lever brief again expandA).Good where
  keys x y h := by cases h; exact Keygen.follows ..
  batches A x y h := by cases h; exact Batches.follows ..
  kinds := ⟨Keygen.wide .., fun _ => Batches.wide ..⟩
  read₀ _ _ := (Prep.Key.Wide.coding (Keygen.design κ expandA again).setting.Msg).2
  read A := Batches.read_write κ A lever
  short₀ rid U := by
    refine (seed_under (E := (both κ lever brief again expandA).E)
      ⟨fun | .two => under_two | .odd m => under_odd m | .more r => r.elim, under_res, card_rings, card_sums, both_bits⟩
      (key_stream (c := 6308) (n := 12600) (fun _ => under_res _)
        (fun _ => kind_under (Keygen.design κ expandA again).toDesign under_res _) ?_
        ((Keygen.places_le κ expandA again).trans (by norm_num))) (Fintype.card_fin 25) (Fintype.card_fin 9)
      (by decide : SeedEngine.parts 19 = 190) (t := 0) rfl rid U).mono (by norm_num)
    change Fintype.card (KeyBatch.Family × Fin 126 × Option (Fin 1) × ZMod 25) ≤ _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Joined.Witness.card_cols]
    decide
  short A rid U := (seed_under (E := (batches κ lever brief A).E)
    ⟨fun | .two => under_two | .odd m => under_odd m | .more r => r.elim, under_res, card_rings, card_sums, both_bits⟩
    (Joined.Witness.design_under (Batches.design κ A) (n := 55575) (f := 8) rfl Joined.Witness.card_cols (Batches.nodes_le κ A) rfl)
    (Fintype.card_fin 25) (Fintype.card_fin 9) (by decide : SeedEngine.parts 30 = 465) (t := 0) rfl rid U).mono (by norm_num)
  run x U := (few_bits κ lever brief x U).mono (by norm_num)

/-- **The instance fits,** in both forms. -/
theorem paging_fits (aes : Bool) : ((kit κ lever brief again expandA).paging aes).Fits expandA κ.C (numbers (Engine.least brief)) where
  keys := ⟨both_fit .., top_reads aes (kit_good ..) _, rfl⟩
  batches A := ⟨batches_fit .., low_reads aes (kit_good ..) _ A⟩
  runs := ⟨engine_fits .., run_reads aes (kit_good ..) _⟩
  covers A B := by
    rw [show B.map (((both κ lever brief again expandA).J A).holder.symm.trans
      (both κ lever brief again expandA).holder).toEmbedding = B from map_refl]
    rfl
  family B := by rw [show B.map (both κ lever brief again expandA).holder.toEmbedding = B from map_refl]; rfl
theorem paging_sized (aes : Bool) {m n t} (w : Within m n t) :
    ((kit κ lever brief again expandA).paging aes).Sized (numbers (Engine.least brief)) 256 256 m n t (2 ^ 30) brief := by
  have few : Fintype.card (Fin 25) ≤ 25 := by decide
  have s := streams_le (engine κ lever brief) (engine_sized ..).most le_rfl w
  obtain ⟨⟨-, a, -, b, -⟩, -, -, -, b', -⟩ := below w
  obtain ⟨-, (c : n.hashes ≤ 2 ^ 126), (d : n.steps ≤ 2 ^ 84), (e : n.tests ≤ 2 ^ 72), f, g⟩ := id w
  have s₀ := s _ le_rfl
  have s₁ := s 1 (by norm_num)
  exact ⟨⟨rfl, fun _ => b, le_rfl, le_rfl, le_rfl⟩, ⟨atSpec _ _ (Keygen.paired ..) (Keygen.rings ..) few (by decide : 19 ≤ 30)
      (by decide : 25 ≤ 2 ^ 32) (below w).1 (by unfold allReads; omega), fun _ => reads_le _ few _⟩,
    fun A => atSpec _ _ (Batches.setting_paired ..) (Batches.rings ..) few (le_refl 30) (by decide : 26 ≤ 2 ^ 32) (below w).2 (by omega),
    ⟨fun A => ⟨Batches.setting_paired .., Batches.rings .., capped few (le_refl 30) (by decide : 26 ≤ 2 ^ 32) (below w).2,
      (by omega : n.hashes + n.steps ≤ 2 ^ 128), (by omega : n.tests ≤ 2 ^ 80), f, fun _ => ⟨b', (by omega : n.tests ≤ 7 * 2 ^ 70)⟩⟩,
      engine_sized .., rfl, (by decide : 8 ≤ 12)⟩,
    run_cost _ (engine_sized ..).most le_rfl w⟩
theorem key_node : (Prep.Key.Design.program (Keygen.order κ expandA again (given lever))).nodeChance = 0 :=
  sum_eq_zero fun c _ => by
    rw [show ((Prep.Key.Design.program (Keygen.order κ expandA again (given lever))).blocks c).length = 0 from rfl]; simp

/-- **The instance.** -/
theorem instance_met (aes : Bool) : ((kit κ lever brief again expandA).paging aes).Instance expandA κ.C (numbers (Engine.least brief)) (2 ^ 30)
    aes lever brief again (setUp (kit κ lever brief again expandA) aes (0 : Fin 25)) where
  fits := ⟨paging_fits .., runs_met κ lever brief, rfl⟩
  sized _ _ _ := paging_sized _ _ _ _ _ aes
  keys := ⟨⟨by simp only [both], by simp only [both], (Keygen.places_le κ expandA again).trans (by norm_num)⟩,
    fun ν => ⟨ν, _, rfl, rfl⟩, fun x y h => by
      cases h
      exact ⟨Keygen.last_le .., (key_node κ lever again expandA).trans_lt (ENNReal.div_pos one_ne_zero (by finiteness))⟩,
    (streamed aes (kit_good ..)).1⟩
  batches A := ⟨Prep.Proof.deals _ _ (Batches.design_ok ..), Batches.places_le .., fun x y h => by cases h; exact Batches.rounds_le ..,
    (streamed aes (kit_good ..)).2 A⟩
  orders A := ⟨fun x y h => by
      obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
      change (if _ then some _ else none) = _ at h
      split_ifs at h
      cases h
      obtain ⟨_, _, e⟩ | e := Batches.read_cases κ A lever z.prog <;> rw [e]
      exacts [le_rfl, Nat.zero_le _],
    fun ν => ⟨⟨(ν, some none), _, _, rfl, rfl, Batches.get_order κ A lever false 0 fun _ => rfl, rfl, rfl, fun a h => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
        exact ⟨rfl, rfl⟩⟩,
      (ν, none), _, _, rfl, rfl, Batches.get_gates κ A lever, rfl, _, Batches.gates_rings κ A lever, notMem_erase _ _⟩⟩
  everyone := ⟨⟨(Join.Approvers.wide lever).2.2.1, rfl, rfl, rfl, rfl, (by norm_num : 36 ≤ 2 ^ 16)⟩, fun A x y h => ⟨by
    obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
    change (if _ then some _ else none) = _ at h
    split_ifs at h
    cases h
    obtain ⟨_, _, e⟩ | e := Batches.read_cases κ A lever z.prog <;> rw [e] <;>
      exact eq_univ_of_forall fun j => mem_filter.2 ⟨mem_univ _, mem_univ _⟩, rfl⟩⟩
  formed := formed aes
  served := served _ aes _ (by decide : 8 + 2 ≤ 25) (by decide : 25 ≤ 32) fun B h => ((mem_covers B).1 h).1.ge.trans' (by decide)

/-- **All premises hold together.** -/
theorem met : ApprovingMet := fun lever brief again => ⟨profile lever, Join.Approvers.wide lever, fun aes expandA C few => by
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 8) few (by decide : 8 ≤ Fintype.card (Fin 25))
  exact ⟨_, _, _, _, _, _, instance_met ⟨C, ⟨U, card⟩, sub⟩ lever brief again expandA aes⟩⟩
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Approvers
