import ExactSeeds.Joined.Witness.CarriesFrame
import ExactSeeds.Joined.Witness.CarriesCounts
import ExactSeeds.Joined.Witness.Setup
import ExactSeeds.Joined.Proof.Size
/-! # The premises of the claim on a carried part can be met -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup
open Prep Prep.Design Prep.Witness
open Shares (Engine)
open SeedEngine (Sets)
open scoped BigOperators ENNReal

namespace Carry
variable (b : Bool) (C : Finset (Fin 9)) (plus : Sets (Fin 9) 4) (within : C ⊆ plus.1) (A : Mat)
/-- The set-up whose inputs name the first order or the order that carries kept part 0. -/
def setup : Setup (nine b) (runs b C plus within) where
  D := Full.design (key C plus within A)
  X := profile _
  π := picker _
  online _ := if b then some univ else none
  holder := .refl _
  bits := .refl _
  digest := .refl _
theorem setup_fits : (setup b C plus within A).Fits A C (q ^ 11) where
  design := Full.design_ok _
  matrix := rfl
  slots := rfl
  sets := ⟨rfl, (map_refl (s := C)).symm, (map_refl (s := plus.1)).symm⟩
  points _ := ⟨rfl, rfl, rfl⟩
  zero := ⟨slot_zero _, (SeedEngine.Witness.prime_row 1021 9 (by decide)).2,
    (@SeedEngine.Witness.prime_row q 9 (Shares.Witness.prime .long) (by decide)).2⟩
  rings := ⟨(by decide : 2 ≤ 10), ⟨.two, mem_univ _⟩, Subset.rfl, by norm_num,
    SeedEngine.Proof.least_paired (Full.paired (key C plus within A)) (rings _)⟩
  programs x z h := by
    cases h
    refine ⟨(SeedEngine.Witness.Pair.card_fields (S := (Full.design (key C plus within A)).setting) _ _ fun _ _ => rfl).trans_eq
      (congrArg (· + 1) (Fintype.card_fin 9)), ?_, shape _ _ _, separates _ _ _, linked _ _ _, rfl⟩
    obtain ⟨ν, _ | y⟩ := x
    exacts [(picker_first _).trans_ne nofun, (picker_second _ _).trans_ne nofun]
theorem read_write (κ : Key) (P r) (m : (Full.design κ).setting.Msg) :
    (profile κ).read P r (Fintype.equivFin (Full.design κ).setting.Msg m : ℕ) = some m := by
  have key {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
      some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
  dsimp only [profile, Full.profile]
  exact key m
/-- The session on the first order, and the second batch. -/
def session (msg : Bytes) : (setup b C plus within A).Session where
  table := Classical.arbitrary _
  streams := Classical.arbitrary _
  key := 0
  y := order (key C plus within A) false 0
  name ν := (ν, none)
  write _ m := (Fintype.equivFin (Full.design (key C plus within A)).setting.Msg m : ℕ)
  O := univ
  S := {j | j.val < 5}
  msg := msg
def second : (setup b C plus within A).Second where
  r := request true
  y := order (key C plus within A) true
  name rid g ν := (ν, some (rid, g))
  write _ _ m := (Fintype.equivFin (Full.design (key C plus within A)).setting.Msg m : ℕ)
theorem all_prepare (c : Bool) (rid) : (setup b C plus within A).preparers (order (key C plus within A) c rid) = univ :=
  filter_true_of_mem fun _ _ => mem_univ _
theorem node_real (κ : Key) (c rid) : (program (order κ c rid)).nodeChance ≤ .ofReal (1 / 2 ^ 240) :=
  (node_le κ c rid).trans_eq (by rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp)
theorem second_fits (msg : Bytes) : (second b C plus within A).Fits (session b C plus within A msg) 151 (.ofReal (1 / 2 ^ 240)) :=
  ⟨fun rid _ _ => ⟨_, rfl, fun _ _ => rfl, picker_second _ rid, rfl, fun c hi u hu => Prod.ext rfl (source_eq _ rid c hi u hu)⟩,
    fun _ r m _ _ _ => read_write (key C plus within A) _ r m, fun rid => ⟨rfl, fun _ => rfl,
    (all_prepare ..).trans (all_prepare ..).symm, (last_eq _ true rid).le, node_real _ true rid⟩, 1, Nat.one_ne_zero, rfl, le_rfl,
    fun _ => rfl⟩
theorem session_fits (msg : Bytes) : (session b ∅ plus (empty_subset _) A msg).Fits ∅ 1 := by
  refine ⟨fun ν => ⟨_, rfl, fun _ _ => rfl, picker_first _, rfl⟩, fun r m _ _ _ => read_write (key ∅ plus (empty_subset _) A) _ r m,
    fun _ => rfl, disjoint_empty_right _, ?_, ⟨rfl, le_rfl, le_rfl⟩, Nat.one_pos, le_rfl, (by norm_num : 1 ≤ 2 ^ 16), le_rfl⟩
  rw [show (setup b ∅ plus (empty_subset _) A).preparers (session b ∅ plus (empty_subset _) A msg).y = univ from all_prepare ..]
  exact ⟨Fintype.card_fin 9, Subset.rfl, Fintype.card_fin 9, subset_univ _,
    (by decide : #({j | j.val < 5} : Finset (Fin 9)) = 5)⟩
theorem levels_le (one : Bool) : (runs b C plus within).levels one ≤ 4 := by
  cases one
  exacts [(le_rfl : 4 ≤ 4), (by decide : 3 ≤ 4)]
theorem runs_node : (runs b C plus within).nodeChance ≤ 1 / 2 ^ 240 := by
  have two : Fintype.card ((runs b C plus within).K .two) = 2 ^ 256 := Shares.Witness.card_K .two
  rw [Engine.nodeChance, two, (runs_sized b C plus within).short, show (runs b C plus within).deep = 4 from rfl]
  norm_num
theorem term_lt : (setup b C plus within A).term (flat 3580) (q ^ 11) < 1 / 2 ^ 120 := by
  refine lt_of_le_of_lt (le_add_of_nonneg_right ?_) (Proof.size _ _ (setup b C plus within A) 256 (flat 3580)
    (Full.paired (key C plus within A)) (rings _) Subset.rfl (runs_sized ..)
    ⟨le_of_eq_of_le (congrArg (3580 + · * 3580) (by decide : 2 + (Fintype.card (Fin 9) + 1) * SeedEngine.parts 28 = 4062))
      (by norm_num), (by norm_num : 3580 ≤ 2 ^ 64), (by norm_num : 3580 ≤ 2 ^ 80), (by norm_num : 3580 ≤ 2 ^ 128),
      (by decide : 10 ≤ 2 ^ 32)⟩ (by norm_num : 3580 + 3580 ≤ 2 ^ 128) (by norm_num : 3580 ≤ 2 ^ 80) (by norm_num : 3580 ≤ 2 ^ 80))
  unfold Engine.bound Engine.perCall
  positivity
theorem keeps (H pk msg) : Keeps ((session b C plus within A msg).signCarried H pk (second b C plus within A)) (flat 3580) := by
  have := signCarried_keeps H pk (session b C plus within A msg) (second b C plus within A) (l := 151) (t := 4)
    (last_eq (key C plus within A) false 0).le (fun rid => (last_eq (key C plus within A) true rid).le) (levels_le b C plus within) rfl
  rwa [show 2 * (151 + 4 + 24) * ((nine b).N + 1) = 3580 from rfl] at this
set_option exponentiation.threshold 600 in
theorem sum_lt : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 240 + (1 : ℕ) * (1 / 2 ^ 240) + 1 / 2 ^ 240 + (151 + 1 : ℕ) / (2 ^ 512 : ℕ) <
    1 / 2 ^ 118 := by
  norm_num
theorem often (κ : Key) (c : Bool) : mean (Batch.openings (Full.design κ).batch (request c))
    (fun o => ind (¬ o.Gives (Full.design κ).batch 0 (request c) .low 0)) ≤ 1 / 2 ^ 35 := by
  refine (gives κ c).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num
end Carry

/-- **The premises of the claim on a carried part can be met,** among nine honest holders, for each hash, matrix, key and message, with
circuits of at most `2²⁸` places. The bound of the claim is then under `2⁻¹¹⁸`, and the attempt of each batch gives output but for a chance
of `2⁻³⁵`. -/
theorem carries_met (b : Bool) (H : Bytes → Out) (pk : Online.Key) (msg : Bytes) :
    ∃ (G : Engine (nine b)) (J : Setup (nine b) G) (x : J.Session) (z : J.Second) (l : ℕ) (e : ℝ) (n : Counts),
      J.Fits pk.1.2 ∅ (q ^ 11) ∧ G.Fits ∅ (q ^ 11) ∧ x.Fits ∅ 1 ∧ x.msg = msg ∧ 0 ≤ e ∧ z.Fits x l (.ofReal e) ∧
      (nine b).carry = true ∧ Keeps (x.signCarried H pk z) n ∧
      x.loss n 1 (q ^ 11) + e + (l + 1 : ℕ) / Fintype.card J.E.Dg < 1 / 2 ^ 118 ∧
      mean (Batch.openings J.D.batch x.y.r) (fun o => ind (¬ o.Gives J.D.batch 0 x.y.r .low 0)) ≤ 1 / 2 ^ 35 ∧
      mean (Batch.openings J.D.batch z.r) (fun o => ind (¬ o.Gives J.D.batch 0 z.r .low 0)) ≤ 1 / 2 ^ 35 ∧
      @Fintype.card _ J.E.places ≤ 2 ^ 28 := by
  let plus : Sets (Fin 9) 4 := ⟨{0, 1, 2, 3}, by decide⟩
  let κ := key ∅ plus (empty_subset _) pk.1.2
  refine ⟨_, Carry.setup b ∅ plus (empty_subset _) pk.1.2, Carry.session b ∅ plus _ pk.1.2 msg, Carry.second b ∅ plus _ pk.1.2,
    151, 1 / 2 ^ 240, flat 3580, Carry.setup_fits .., runs_fits .., Carry.session_fits .., rfl, by positivity, Carry.second_fits .., rfl,
    Carry.keeps b ∅ plus _ pk.1.2 H pk msg, ?_, Carry.often κ false, Carry.often κ true, Full.places_le κ⟩
  have d : Fintype.card (Carry.setup b ∅ plus (empty_subset _) pk.1.2).E.Dg = 2 ^ 512 := (Full.paired κ).digest
  rw [d]
  exact (add_le_add (add_le_add (add_le_add (add_le_add (Carry.term_lt b ∅ plus _ pk.1.2).le
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (Carry.node_real κ false 0)))
    (mul_le_mul_of_nonneg_left (Carry.runs_node b ∅ plus _) (Nat.cast_nonneg 1))) le_rfl) le_rfl).trans_lt Carry.sum_lt
end ExactSeeds.Joined.Witness
