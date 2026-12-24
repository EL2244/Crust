-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.AlgPlan`.
import MoulinHelped.Adaptive.Static.Proof.AlgPad
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgZs
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Moulin.Proof
variable {G : Setup} {t : Task G}

structure Setting (t : Task G) (H : Finset (Party G)) (S : SessionView G) : Prop where
  (ok : Ok t) (sized : Sized t) (honest : H ⊆ t.parties \ G.corrupt) (card : #H = width t) (keyed : S.Keyed t.parties t.parties)
def PointsMove : Prop := ∀ (G : Setup) (t : Task G) (H : Finset (Party G)) (S : SessionView G), Setting t H S → ∀ T δ,
  ∀ j ∈ t.parties \ G.corrupt, ∀ b, entry t j (S.holds (T + shiftP t H δ) j) b = entry t j (S.holds T j) b ∧
    (j ∈ dealtTo t b → points t j (S.holds (T + shiftP t H δ) j) b = points t j (S.holds T j) b + moveAt t δ b (G.point j))
def CoversMove : Prop := ∀ (G : Setup) (t : Task G) (H : Finset (Party G)) (S : SessionView G), Setting t H S → ∀ T δ,
  ∀ j ∈ t.parties \ G.corrupt, ∀ D, MoulinMajority.Deg (#t.parties - 1) D → (∀ c ∈ t.parties ∩ G.corrupt, D (G.point c) = 0) →
    (∀ s < t.slots, ∀ n < width t * coverDealings t, (D (slotAt s) n).1 = tieMove t δ s n) →
    toldCovers t j (S.holds (T + shiftP t H δ + veilP t H D) j) = toldCovers t j (S.holds T j) ∧
    ∀ n < width t * coverDealings t,
      covers t j (S.holds (T + shiftP t H δ + veilP t H D) j) n = covers t j (S.holds T j) n + (D (G.point j) n).1

theorem shifts_of (h1 : PointsMove) (h2 : CoversMove) (hs : Sizes) : Shifts := fun G t ht => by
  obtain ⟨H, hH, hw⟩ := exists_honest ht
  refine ⟨shiftP t H, veilP t H, fun δ i j u hu => ?_, fun D i j u hu => ?_, fun S hS T δ j hj => ?_⟩
  · cases u with
    | point b => exact absurd rfl (hu b)
    | _ => rfl
  · rcases u with _ | (_ | _) | _ | _ | _
    all_goals first | rfl | exact absurd rfl hu
  · have st : Setting t H S := ⟨ht, hs G t ht, hH, hw, hS⟩
    exact ⟨fun b => h1 G t H S st T δ j hj b, fun D hD hc hm => h2 G t H S st T δ j hj D hD hc hm⟩
end MoulinHelped.Adaptive.Packed
