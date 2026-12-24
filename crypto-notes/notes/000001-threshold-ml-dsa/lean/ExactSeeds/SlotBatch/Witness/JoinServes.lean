import ExactSeeds.SlotBatch.Statement.WholeMet
import ExactSeeds.Joined.Witness.Whole
/-! # Keys, streams of bits and a set-up for each suite with one family for covers -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common
open SlotRuns (Engine)
open SeedEngine.Setting (hiddenKeys perKey)
open ExactSeeds.Joined.Witness (Bits Bits.read bits_near)
open scoped BigOperators

variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G)
/-- Keys of 256 bits, and under each label strings that are 300 bits longer than its values. -/
def bitRing (h : Γ.f = S.E.f ∧ ∀ A, (S.J A).E.f = S.E.f) : S.Keyring where
  Key := Fin (2 ^ 256)
  Raw₀ u := Bits u.Ans
  Raw₁ _ u := Bits u.Ans
  Raw₂ u := Bits u.Ans
  read₀ _ _ := Bits.read
  read₁ _ _ _ := Bits.read
  read₂ _ := Bits.read
  degree := h
theorem card_sets {α : Type} [Fintype α] (h : Fintype.card α ≤ 32) (s : Finset (Finset α)) : #s ≤ 2 ^ 32 :=
  (card_le_univ s).trans ((Fintype.card_finset ..).trans_le (Nat.pow_le_pow_right two_pos h))
/-- A step reads at most `2³⁹` times under hidden keys among at most 32 holders. -/
theorem perStep_le (E : SeedEngine.Setting) [E.Chosen] (few : Fintype.card E.H ≤ 32) : E.perStep ≤ 2 ^ 39 := by
  have c := SeedEngine.Keyed.termCount E {E.plus}
  have a := (Nat.choose_le_choose 2 ((Nat.sub_le _ #E.corrupt).trans few)).trans_eq (show Nat.choose 32 2 = 496 by decide)
  have b := card_sets few {B ∈ E.family | Disjoint B E.corrupt}
  refine (sum_le_card_nsmul _ _ 33 fun x _ => ?_).trans ?_
  · rcases x with _ | _ | _ <;> simp only [perKey] <;> omega
  · rw [c, smul_eq_mul, card_singleton]
    omega

open SeedEngine.Setup.Witness in
theorem setUpServes : SetUpServes := by
  intro Γ G S room few most f f' ⟨x, hx⟩ some two family covers
  let Y := bitRing S ⟨f.symm, fun A => (f' A).trans f.symm⟩
  have key : Fintype.card GyreHelped.Links.Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have digest : Fintype.card GyreHelped.Links.Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have card : Fintype.card S.E.H = Γ.N := (Fintype.card_congr S.holder.symm).trans (Fintype.card_fin _)
  have card' (A) : Fintype.card (S.J A).E.H = Γ.N := (Fintype.card_congr (S.J A).holder.symm).trans (Fintype.card_fin _)
  obtain ⟨z, -⟩ := Option.ne_none_iff_exists'.1 hx
  have p (A) : (S.J A).E.Program := (Option.ne_none_iff_exists'.1 (some A).choose_spec).choose.prog
  have sizes : ∀ B ∈ S.E.family, 2 ≤ #B := fun B h => by
    have e : (B.map S.holder.symm.toEmbedding).map S.holder.toEmbedding = B := by simp [map_map]
    exact (two _ ((family _).2 (e.symm ▸ h))).trans_eq (card_map _)
  refine ⟨Y, Serving.under S.E Y.keying (S.holder ⟨0, by omega⟩) GyreHelped.Links.Key (fun _ => 0) (fun _ => 0) fun _ => 0,
    ⟨key, digest, card.ge, card.trans_le (few.trans (by norm_num)), card.trans_le few⟩,
    fun h₁ h₂ h₃ => ⟨Serving.under_ok (E := S.E) (K := Y.keying) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (by rw [f, card]; exact room) sizes,
      ⟨Serving.serves (E := S.E) (K := Y.keying) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (Fintype.equivFinOfCardEq key), fun _ => trivial⟩,
      toy _ fun _ z => (SeedEngine.Setup.Setting.Label.some _ z).some, toy_failure⟩, Fintype.card_fin _,
    ⟨⟨by positivity, fun _ _ _ _ => bits_near _, .inr ⟨z.prog, fun _ _ _ => rfl⟩⟩,
      fun A => ⟨by positivity, fun _ _ _ _ => bits_near _, .inr ⟨p A, fun _ _ _ => rfl⟩⟩, fun _ => bits_near _, covers, family⟩,
    fun A n hb hr => ?_⟩
  clear key digest
  have step : (((S.J A).E.perStep : ℕ) : ℝ) ≤ 2 ^ 39 := by exact_mod_cast perStep_le _ ((card' A).trans_le few)
  have most' : ((G.most : ℕ) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast most
  have few' : ((Γ.N : ℕ) : ℝ) ≤ 32 := by exact_mod_cast few
  have sets : ((#G.family : ℕ) : ℝ) ≤ 2 ^ 32 := by exact_mod_cast card_sets ((Fintype.card_fin _).trans_le few) G.family
  have hb' : ((n.batch.steps + n.batch.tests : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hb
  have hr' : (n.steps : ℝ) + n.approvals ≤ 2 ^ 128 := by exact_mod_cast hr
  simp only [Suite.reading, SeedEngine.Setting.readCost, Nat.cast_zero, zero_mul, zero_div, add_zero]
  calc _ ≤ (2 : ℝ) ^ 39 * 2 ^ 128 * (1 / 2 ^ 300) + 2 * (2 ^ 16 + 4 * 32 ^ 3 + 2 ^ 32) * 2 ^ 128 * (1 / 2 ^ 300) := by gcongr
    _ < _ := by
      rw [show (2 : ℝ) ^ 300 = 2 ^ 150 * 2 ^ 150 by rw [← pow_add]]
      norm_num
end ExactSeeds.SlotBatch.Joined.Witness
