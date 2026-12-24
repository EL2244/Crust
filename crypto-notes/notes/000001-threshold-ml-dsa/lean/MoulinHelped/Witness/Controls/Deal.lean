import MoulinHelped.Proof.Check.Sized
import MoulinHelped.Witness.Controls.Spec
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation
open Classical Finset Function Shared.Games Moulin.Proof

abbrev three : Setup := ⟨3, 0, 0, 0, 0, 0, {0, 1}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
def makeT : Task three := .keygen 0
def bare : Plan := ⟨0, 0, 0, 2741, 1, 0, fun _ _ => .done ⟨fun _ => none, fun _ _ => 0⟩⟩

theorem three_on (ρ : ℕ) : three.members ρ = if ρ = 0 then univ else ∅ := by
  ext j; by_cases h : ρ = 0 <;> simp [Setup.members, three, h, eq_comm]
theorem old_eq : makeT.parties = univ := by
  show three.members 0 = univ; rw [three_on]; rfl
theorem dealers_eq : makeT.dealers = [0, 1, 2] := by
  show (makeT.parties.sort (· ≤ ·)).take (2 * 1 + 1) = _
  rw [old_eq, Fin.sort_univ]; decide
theorem seeded_two : makeT.seeded false 2 = [0, 1] := by
  have hs : makeT.dealtTo false = [0, 1, 2] := dealers_eq
  simp only [Task.seeded, hs, dealers_eq]
  rfl

theorem part_same (S : SessionView three) (hS : S.t = makeT) (T T' : Table three) : part S false T' = part S false T := by
  obtain ⟨t, P, own⟩ := S
  simp only at hS; subst hS
  unfold part
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 : j = 2 := by
    simp only [dealers_eq] at hj
    revert hj; revert j; decide
  subst hj2
  congr 1; funext _
  unfold PartyState.curve through
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ∈ three.corrupt := by
    simp only [seeded_two] at hk
    revert hk; revert k; decide
  simp only [SessionView.holds, if_pos hk']

theorem bare_fits : bare.Fits makeT where
  sized := Plan.sized_of bare (by decide) (by decide)
  counts := by
    obtain ⟨-, -, -, hk⟩ := Plan.sized_of bare (by decide) (by decide)
    refine ⟨by decide, by decide, ?_, by decide, by decide⟩
    show bare.signs + bare.masks + 32 + 16 * bare.k1 + 16 * bare.k2 ≤ 2 ^ 22
    have h1 : bare.signs = 0 := rfl
    have h2 : bare.masks = 0 := rfl
    omega
  parts := by simp [Task.attempts, makeT, bare]
  within := fun y r => by simp [bare, Program.Within, Below]
  plain := rfl

theorem plus_three : Plus three := by
  refine ⟨fun j => ⟨by simp, by simp; omega⟩, fun ρ => ⟨fun a _ b _ h => by simpa using h, ?_, ?_⟩⟩
  · calc #(three.members ρ ∩ three.corrupt) ≤ #three.corrupt := card_le_card inter_subset_right
      _ = 2 := by decide
      _ ≤ three.f ρ + 1 := by show 2 ≤ (3 - 1) / 2 + 1; decide
  · rw [three_on]; split_ifs
    · exact .inr ⟨⟨le_rfl, by show (1 : ℕ) < 3; decide⟩, by show max 3 (2 * 1 + 1) ≤ #(univ : Finset (Fin 3)); decide, rfl⟩
    · exact .inl rfl

theorem not_ok : ¬ three.Ok := by
  intro h
  have := (h.2 0).2.1
  rw [three_on, if_pos rfl, univ_inter] at this
  exact absurd this (by decide)

theorem task_ok : makeT.Ok := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · show three.members 0 ⊆ three.members 0; exact le_rfl
  · rw [old_eq]; exact univ_nonempty
  · show three.minBatch 0 ≤ #(three.members 0); rw [three_on, if_pos rfl]; decide

def crew0 : SessionView three := ⟨makeT, bare, fun _ => (⟨fun _ => none, 0, ∅⟩, 0)⟩

theorem sum_same (T T' : Table three) :
    (∑ j ∈ makeT.dealers.toFinset \ three.corrupt, crew0.P.outputs makeT false [j] fun _ => (crew0.holds T' j).curve makeT j false 0) =
    ∑ j ∈ makeT.dealers.toFinset \ three.corrupt, crew0.P.outputs makeT false [j] fun _ => (crew0.holds T j).curve makeT j false 0 :=
  part_same crew0 rfl T T'

theorem not_shifts : ¬ ShiftsAt three makeT false := by
  rintro ⟨shift, -, h⟩
  have hK : crew0.Keyed makeT.dealers.toFinset (makeT.dealtTo false).toFinset := fun _ _ _ _ _ => ⟨rfl, rfl⟩
  obtain ⟨-, hp⟩ := h crew0 rfl bare_fits hK 0 (fun _ => 1)
  dsimp only at hp
  rw [sum_same] at hp
  have hc : cut (bare.count makeT false) (fun _ => (1 : Twin)) = 0 :=
    add_left_cancel (hp.symm.trans (add_zero _).symm)
  have h1 := congrArg Prod.fst (congrFun hc 0)
  have hpos : 0 < (bare.count makeT false).1 := by
    show 0 < bare.signs + bare.masks + 32 + 16 * bare.k1 + 16 * bare.k2; omega
  simp only [cut, if_pos hpos] at h1
  exact one_ne_zero h1

theorem tooMany : TooMany :=
  ⟨Iff.rfl, three, makeT, plus_three, not_ok, task_ok, fun S hS T T' => part_same S hS T T', not_shifts⟩
end MoulinHelped.Ablation
