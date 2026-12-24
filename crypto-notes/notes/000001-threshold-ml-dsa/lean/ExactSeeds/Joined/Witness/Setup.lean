import ExactSeeds.Prep.Witness.FullMet
import ExactSeeds.Joined.Statement.Completes
import ExactSeeds.Shares.Witness.Engine
import ExactSeeds.Proof.Delta
/-! # A set-up among nine holders with four corrupt

All nine holders prepare and are online, and five approve. Batches run on the design among nine holders for 32 attempts, on
circuits of small size whose wiring is not written, and runs on an engine with the same points. Inputs hold a request on new parts, or
a request that carries kept parts. -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common
open Prep Prep.Design Prep.Witness
open Shares (Engine)
open SeedEngine (Sets)
open scoped BigOperators

/-- The profile. With `fixed`, batches name their online set and a round of approval comes first. Without it all nine are still online, and the specification refuses the profile. -/
@[reducible] def nine (fixed : Bool) : Profile := ⟨9, 4, 9, 9, 5, design, fixed, true, false, fixed, false, fun O _ P => O ⊆ P⟩
theorem nine_valid (b : Bool) : (nine b).Valid :=
  ⟨by cases b <;> decide, by cases b <;> decide, .inr (by cases b <;> decide), nofun, id, nofun, fun _ _ => ⟨Subset.rfl,
    fun _ _ _ _ c a a' => lt_of_lt_of_le (by rw [c]; exact (by decide : 4 < 9)) (card_le_card (subset_inter a a'))⟩,
    (by decide : 9 ≤ 255)⟩

variable (b : Bool) (C : Finset (Fin 9)) (plus : Sets (Fin 9) 4) (within : C ⊆ plus.1)
/-- The corrupt set, the set `C⁺` and the matrix. -/
@[reducible] def key (A : Mat) : Key := ⟨C, plus, within, A⟩
/-- The engine of runs, with the points of bits of the engine of batches. -/
def runs : Engine (nine b) :=
  { Shares.Witness.panelled (nine_valid b) plus (Shares.Witness.byPairs _) with ptsE := (key C plus within 0).sizes.spotsE.points }
theorem slot_zero (Z : SeedEngine.Witness.Sizes) : Z.spotsE.slots.a 0 = 0 :=
  (SeedEngine.Witness.exists_spots SeedEngine.Witness.FieldE
    (by rw [GaloisField.card 2 8 (by norm_num)]; have := Z.few; simp; omega) (0 : Fin 1)).choose_spec
theorem runs_valid : (runs b C plus within).Valid :=
  let h := (Shares.Witness.by_pairs (nine_valid b) plus rfl rfl).valid
  { h with
    zero := fun
      | .two => slot_zero _ ▸ (key C plus within 0).sizes.spotsE.slots.slot 0
      | .short => h.zero .short
      | .long => h.zero .long }
theorem runs_sized : (runs b C plus within).Sized :=
  let h := (Shares.Witness.by_pairs (nine_valid b) plus rfl rfl).sized
  ⟨h.two, h.short, h.long, h.digest, h.mac, h.most⟩
theorem runs_fits : (runs b C plus within).Fits C (q ^ 11) :=
  ⟨nine_valid b, runs_valid .., within, by norm_num, Shares.Witness.least_K⟩

/-- The set-up at a matrix. -/
def setup (A : Mat) : Setup (nine b) (runs b C plus within) where
  D := Full.design (key C plus within A)
  X := Full.profile _
  π := Full.picker _
  online _ := if b then some univ else none
  holder := .refl _
  bits := .refl _
  digest := .refl _

theorem setup_rings (A : Mat) : (setup b C plus within A).E.Paired 256 ∧
    (setup b C plus within A).E.Rings 256 (setup b C plus within A).X.used :=
  ⟨Full.paired _, Full.rings _⟩
/-- **The set-up fits** at each matrix, for each corrupt set within a set of four. -/
theorem setup_fits (A : Mat) : (setup b C plus within A).Fits A C (q ^ 11) where
  design := Full.design_ok _
  matrix := rfl
  slots := rfl
  sets := ⟨rfl, (map_refl (s := C)).symm, (map_refl (s := plus.1)).symm⟩
  points _ := ⟨rfl, rfl, rfl⟩
  zero := ⟨slot_zero _, (SeedEngine.Witness.prime_row 1021 9 (by decide)).2,
    (@SeedEngine.Witness.prime_row q 9 (Shares.Witness.prime .long) (by decide)).2⟩
  rings := ⟨(by decide : 2 ≤ 10), ⟨.two, mem_univ _⟩, Subset.rfl, by norm_num,
    SeedEngine.Proof.least_paired (setup_rings b C plus within A).1 (setup_rings b C plus within A).2⟩
  programs x z h :=
    let ⟨a, b, c, d⟩ := (Full.serves _).2.2.2 x z h
    ⟨a, b, c, d, by cases h; exact ⟨Full.linked _ _ _, rfl⟩⟩

theorem read_write (κ : Key) (P r) (m : (Full.design κ).setting.Msg) :
    (Full.profile κ).read P r (Fintype.equivFin (Full.design κ).setting.Msg m : ℕ) = some m := by
  have key {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
      some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
  dsimp only [Full.profile]
  exact key m
theorem picker_order (κ : Key) (second rid) (h : second = false → rid = 0) :
    (Full.picker κ).get (program (Full.order κ second rid)) = some (Full.order κ second rid) :=
  (if_pos (congrArg program (Full.read_order κ _ _ h))).trans (congrArg some (Full.read_order κ _ _ h))
abbrev order (κ : Key) := Full.order κ
theorem picker_first (κ : Key) : (Full.picker κ).get (program (order κ false 0)) = some (order κ false 0) :=
  picker_order κ false 0 fun _ => rfl
/-- A session on the first order: 32 attempts, 32 gates, all nine online and five approvers. -/
def session (A : Mat) (msg : Bytes) : (setup b C plus within A).Session where
  table := Classical.arbitrary _
  streams := Classical.arbitrary _
  key := 0
  y := Full.order (key C plus within A) false 0
  name ν := (ν, none)
  write _ m := (Fintype.equivFin (Full.design (key C plus within A)).setting.Msg m : ℕ)
  O := univ
  S := {j | j.val < 5}
  msg := msg
/-- **The session fits** as if no holder were corrupt. -/
theorem session_beside (A : Mat) (msg : Bytes) : (session b C plus within A msg).Fits ∅ 32 := by
  have all : (setup b C plus within A).preparers (session b C plus within A msg).y = univ :=
    filter_true_of_mem fun _ _ => mem_univ _
  refine ⟨fun ν => ⟨_, rfl, fun _ _ => rfl, picker_order _ false 0 fun _ => rfl, rfl⟩,
    fun r m _ _ _ => read_write (key C plus within A) _ r m, fun _ => rfl, disjoint_empty_right _, ?_,
    ⟨rfl, le_rfl, le_rfl⟩, (by decide : 0 < 32), le_rfl, (by norm_num : 32 ≤ 2 ^ 16), le_rfl⟩
  rw [all]
  exact ⟨Fintype.card_fin 9, Subset.rfl, Fintype.card_fin 9, subset_univ _,
    (by decide : #({j | j.val < 5} : Finset (Fin 9)) = 5)⟩
theorem session_fits (A : Mat) (msg : Bytes) : (session b ∅ plus (empty_subset _) A msg).Fits ∅ 32 := session_beside ..
end ExactSeeds.Joined.Witness
