import ExactSeeds.Joined.Statement.WholeCalls
import ExactSeeds.Joined.Witness.Suite
import SeedEngine.Setup.Witness.Serves
import SeedEngine.Keyed.Main
import ExactSeeds.Prep.Main
/-! # All premises on the whole protocol can be met at once -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common
open Shares (Engine)
open SeedEngine.Setting (hiddenKeys perKey)
open scoped BigOperators

/-- Strings that are 300 bits longer than the values of a type, read as a number modulo the count of values. -/
abbrev Bits (α : Type) [Fintype α] := Fin (2 ^ (Nat.clog 2 (Fintype.card α) + 300))
def Bits.read {α : Type} [Fintype α] [Nonempty α] (r : Bits α) : α :=
  (Fintype.equivFin _).symm ⟨r.val % Fintype.card α, Nat.mod_lt _ Fintype.card_pos⟩
theorem bits_near (α : Type) [Fintype α] [Nonempty α] : statDist ((unif (Bits α)).map Bits.read) (unif α) ≤ 1 / 2 ^ 300 := by
  have : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  have h := SeedEngine.Keyed.Witness.mod_near (2 ^ (Nat.clog 2 (Fintype.card α) + 300)) (Fintype.card α)
  rw [← unif_map_equiv (Fintype.equivFin α).symm]
  refine le_trans (le_of_eq_of_le ?_ (statDist_map _ _ (Fintype.equivFin α).symm)) (h.trans ?_)
  · rw [PMF.map_comp]; rfl
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    push_cast
    rw [pow_add]
    gcongr
    exact_mod_cast Nat.le_pow_clog one_lt_two _

variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G)
/-- Keys of 256 bits, and such strings under each label. -/
def bitRing (h : Γ.f = S.E.f ∧ ∀ A, (S.J A).E.f = S.E.f) : S.Keyring where
  Key := Fin (2 ^ 256)
  Raw₀ u := Bits u.Ans
  Raw₁ _ u := Bits u.Ans
  Raw₂ u := Bits u.Ans
  read₀ _ _ := Bits.read
  read₁ _ _ _ := Bits.read
  read₂ _ := Bits.read
  degree := h
/-- **The premises on reading can be met by strings of bits,** if no set has a key for covers. -/
theorem bitRing_reads (h) (p₀ : S.E.Program) (p : (A : Mat) → (S.J A).E.Program)
    (none : S.E.family = ∅ ∧ ∀ A, (S.J A).E.family = ∅) : (bitRing S h).Reads (1 / 2 ^ 300) 0 where
  key := ⟨by positivity, fun _ _ _ _ => bits_near _, .inr ⟨p₀, fun _ _ _ => rfl⟩⟩
  batches A := ⟨by positivity, fun _ _ _ _ => bits_near _, .inr ⟨p A, fun _ _ _ => rfl⟩⟩
  runs _ := bits_near _
  covers A B := by rw [none.1, none.2 A]; simp
theorem perStep_le (E : SeedEngine.Setting) [E.Chosen] (nine : Fintype.card E.H = 9) (none : E.family = ∅) : E.perStep ≤ 370 := by
  have c := SeedEngine.Keyed.termCount E {E.plus}
  rw [nine, none, filter_empty, card_empty, card_singleton] at c
  have := Nat.choose_le_choose 2 (Nat.sub_le 9 #E.corrupt)
  refine (sum_le_card_nsmul _ _ 10 fun a _ => ?_).trans ?_
  · rcases a with _ | _ | _ <;> simp [perKey, nine]
  · rw [c, smul_eq_mul]
    have : Nat.choose 9 2 = 36 := by decide
    omega

open SeedEngine.Setup.Witness in
theorem wholeMet : WholeMet := by
  refine ⟨nine true, rfl, (fits_met true ∅ (by decide)).2.2.1, by decide, rfl, fun expandA C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 4) few (by decide : 4 ≤ Fintype.card (Fin 9))
  let S := suite true C ⟨U, card⟩ sub expandA
  let Y := bitRing S ⟨rfl, fun _ => rfl⟩
  have key : Fintype.card GyreHelped.Links.Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have digest : Fintype.card GyreHelped.Links.Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨_, S, Y, Serving.under S.E Y.keying (0 : Fin 9) GyreHelped.Links.Key (fun _ => 0) (fun _ => 0) fun _ => 0,
    ⟨key, digest, (Fintype.card_fin 9).ge, (Fintype.card_fin 9).trans_le (by norm_num), (Fintype.card_fin 9).trans_le (by norm_num)⟩,
    fun h₁ h₂ h₃ => ⟨Serving.under_ok (E := S.E) (K := Y.keying) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
      (by decide : 4 + 2 ≤ Fintype.card (Fin 9))
      fun _ h => (notMem_empty _ h).elim, ⟨Serving.serves (E := S.E) (K := Y.keying) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
      (Fintype.equivFinOfCardEq key), fun _ => trivial⟩,
      toy _ fun _ z => (SeedEngine.Setup.Setting.Label.some _ z).some, toy_failure⟩, Fintype.card_fin _,
    bitRing_reads _ _ (Prep.Key.Design.program (Keygen.order _ _)) (fun A => Prep.Design.program (order _ false 0))
      ⟨rfl, fun _ => rfl⟩, runs_fits .., runs_sized ..,
    ⟨suite_fits .., (suite_rings ..).1, (suite_rings ..).2, (by decide : 9 ≤ 2 ^ 32), rfl, rfl, Keygen.places_le _ _,
      fun ν => ⟨ν, _, rfl, rfl⟩, fun x z h => by cases h; exact ⟨Keygen.last_le _ _, key_node_lt C _ sub expandA⟩⟩,
    fun A => ⟨Prep.deals _ _ (setup_fits ..).design, setup_fits .., (setup_rings ..).1, (setup_rings ..).2, (by decide : 10 ≤ 2 ^ 32),
      Prep.Witness.Full.places_le _, ⟨(0, none), (picker_first _).trans_ne nofun⟩, batch_rounds true C _ sub A, fun n hb hr => ?_⟩⟩
  clear key digest
  have step : (((S.J A).E.perStep : ℕ) : ℝ) ≤ 370 := by exact_mod_cast perStep_le _ (Fintype.card_fin 9) rfl
  have most : (((runs true C ⟨U, card⟩ sub).most : ℕ) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast (runs_sized true C ⟨U, card⟩ sub).most
  have hb' : ((n.batch.steps + n.batch.tests : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hb
  have hr' : (n.steps : ℝ) + n.approvals ≤ 2 ^ 128 := by exact_mod_cast hr
  simp only [Suite.reading, SeedEngine.Setting.readCost, Nat.cast_zero, zero_mul, zero_div, add_zero]
  calc _ ≤ (370 : ℝ) * 2 ^ 128 * (1 / 2 ^ 300) + 2 * (2 ^ 16 + 4 * (9 : ℕ) ^ 3) * 2 ^ 128 * (1 / 2 ^ 300) := by gcongr
    _ < _ := by
      rw [show (2 : ℝ) ^ 300 = 2 ^ 150 * 2 ^ 150 by rw [← pow_add]]
      norm_num
end ExactSeeds.Joined.Witness
