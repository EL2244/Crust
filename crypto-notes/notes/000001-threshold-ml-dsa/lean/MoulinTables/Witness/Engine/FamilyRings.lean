import MoulinTables.Witness.Engine.Family
import MoulinTables.Proof.Engine.Rules
import SeedEngine.MoreRings.Main

/-! # Frazil's program under the engine's figure on one family -/
noncomputable section
namespace MoulinTables.Run.Witness.Ten
open Common Finset SeedEngine SeedEngine.Setting Frame

/-- **The deployment at 21 of 25 and degree 10 meets the premises of `SeedEngine.MoreRings.CoveredAtSize`,** and its bound holds for up to eight cheaters, on each
family with a member over them and the keys for covers of four groups. It misses the premises on sizes and rings of `SeedEngine.CoveredAtSize`. -/
theorem two_rings : ∃ (F : Frame wider) (D : F.Deployment), F.most = 128 ∧
    ∀ (C : Finset wider.Party) (C' : Sets wider.Party wider.f), #C ≤ 8 → C ⊆ C'.1 →
      let G := F.setting C C'; let X := (D.rules C C').profile
      G.Ok ∧ X.Ok Frame.matching ∧ Anchored (G := G) keys X ∧ G.Untied 256 ∧ G.FewRings 256 X.used ∧ (∀ l, ¬ G.Sized l ∧ ¬ G.Rings l X.used) ∧
      ∀ 𝒰, C' ∈ 𝒰 → ∀ (α : Type) (A : Prog G.Call (Call.Ans _) α) (N : SeedEngine.Setting.Counts), N.Bound A → N.Capped X →
        statDist ((realOn (G := G) 𝒰 nought keys X).law A) ((ideal X Frame.matching).law (A.via (onMembers (G := G) 𝒰 nought keys))) < 1 / 2 ^ 120 := by
  obtain ⟨-, F, z, -, -, D, -, all⟩ := met
  refine ⟨F, D, z.most, fun C C' few h => ?_⟩
  obtain ⟨J, anchor, -⟩ := all C C' few h
  have ok := setting_ok F J.sets.1 h
  have good := (programGood _ F C C' _ J.frame J.rules).1
  have untied : (F.setting C C').Untied 256 := ⟨(SeedEngine.fieldResidues _ _ F.K ok.field).trans (by convert z.fields.1),
    inferInstanceAs (IsEmpty Empty), z.hash.1, z.hash.2⟩
  have rings : (F.setting C C').FewRings 256 univ := ⟨.inl rfl, fun r _ => by cases r; exacts [z.fields.2.1.ge, z.fields.2.2.2.ge],
    (card_le_univ _).trans (by decide : Fintype.card Bool ≤ 8)⟩
  exact ⟨ok, good, anchor, untied, rings, fun l => ⟨fun s => s.odd.choose.elim,
    fun r => Bool.false_ne_true ((r.2 true (mem_univ _)).2 false (mem_univ _))⟩,
    fun 𝒰 hU => MoreRings.coveredAtSize _ ok 𝒰 nought keys hU _ _ good anchor 256 (.inr (.inr untied)) rings⟩

end MoulinTables.Run.Witness.Ten
