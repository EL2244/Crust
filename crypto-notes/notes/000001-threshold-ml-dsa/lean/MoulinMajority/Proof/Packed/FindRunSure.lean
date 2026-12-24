import MoulinMajority.Proof.Findings.GoodCoins
import MoulinMajority.Proof.Packed.FindRunMet
import MoulinMajority.Proof.Packed.ShapeCoins
import MoulinMajority.Proof.Packed.ShapeProg
open Moulin
noncomputable section
namespace MoulinMajority.Packed.Tru
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Packed.Prog
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {V : Dealt}

theorem bit_true (R : Rooted t V) (M : Masked t γ V) {g j s : ℕ} (hg : g < attemptGroups t) (hj : j < 764) (hs : s < t.slots) :
    read (atSlot t V s) (out t 4 (3 * polysPerVector t + 764 * g + j)) = 0 ∨ read (atSlot t V s) (out t 4 (3 * polysPerVector t + 764 * g + j)) = 1 := by
  have lt : 3 * polysPerVector t + 764 * g + j < zeroed t 4 := by rw [zeroed_4]; omega
  have e := M.masked 4 (by simp) _ lt s hs
  obtain ⟨h1, h2⟩ := R (19 * polysPerVector t + (3 * polysPerVector t + 764 * g + j)) (by unfold roots; omega) s hs
  have c : (claimsAt t 4)[3 * polysPerVector t + 764 * g + j]? = some ⟨[sign t 2⁻¹ (19 * polysPerVector t + (3 * polysPerVector t + 764 * g + j))], (2⁻¹ : Fp) • 1, false⟩ := by
    show ((List.range (zeroed t 4)).map _)[_]? = _
    rw [List.getElem?_map, List.getElem?_range lt, Option.map_some]
    exact congrArg some (if_pos (by omega))
  rw [truthAt, c] at e
  change 2⁻¹ * aAt t V _ s * deltaAt t V _ s + 0 + 2⁻¹ * 1 = _ at e
  rw [read, ← e]
  have two : (2⁻¹ : Fp) * 2 = 1 := inv_mul_cancel₀ (by decide)
  rcases mul_eq_zero.1 h1 with a | a
  · right; rw [sub_eq_zero.1 a]; linear_combination 2⁻¹ * h2 + two
  · left; rw [eq_neg_of_add_eq_zero_left a]; linear_combination -2⁻¹ * h2
theorem meets {v : Dealt} {cl : List (Relation Affine)} {f : ℕ → Fp × Affine}
    (h : ∀ j (hj : j < cl.length), MeetsAt v cl[j] (f j) ∧ (cl[j].mask = none → (f j).1 = cl[j].truth v)) :
    List.Forall₂ (MeetsAt v) cl ((List.range cl.length).map f) ∧
      ∀ z ∈ cl.zip ((List.range cl.length).map f), z.1.mask = none → z.2.1 = z.1.truth v := by
  refine ⟨List.forall₂_iff_get.2 ⟨by simp, fun j h1 h2 => by simpa using (h j h1).1⟩, fun z hz => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  simpa using (h j (by simp at hj; exact hj)).2
theorem sure_prog (ht : Ok t) (S : Shaped t γ) (R : Rooted t V) (M : Masked t γ V) {s : ℕ} (hs : s < t.slots) {m : ℕ} (h1 : 1 ≤ m)
    (h7 : m ≤ 7) : Find.Sure (atSlot t V s) (prog t m) := by
  induction m, h1 using Nat.le_induction with
  | base => exact Find.sure_of_sureW (Find.coins_sure fun g hg j hj => bit_true R M hg hj hs)
  | succ m h1 ih =>
    obtain ⟨k, e⟩ := S.steps m (by omega)
    have ih := ih (by omega)
    have n : m + 4 ∈ Icc 4 10 := mem_Icc.2 (by omega)
    have A := meets (v := atSlot t V s) (cl := claimsAt t (m + 4)) (f := fun j => (0, out t (m + 4) j)) fun j hj => by
      have kind := (kinds_of ht.facts coins_prof).1 _ n _ (List.getElem_mem hj)
      have := M.masked _ n j (claims_len S n ▸ hj) s hs
      rw [truthAt_eq hj] at this
      exact ⟨⟨fun z => by simp [kind] at z, fun _ => this.symm⟩, fun z => by simp [kind] at z⟩
    rw [prog.eq_2, e]
    rw [e] at ih
    exact ih _ A.1 A.2
theorem test_eleven (ht : Ok t) (S : Shaped t γ) (R : Rooted t V) (M : Masked t γ V) (g : Good t γ V) : Test t γ 11 := by
  intro s hs
  obtain ⟨k, e⟩ := S.steps 7 (by omega)
  have sure := sure_prog ht S R M hs (m := 7) (by omega) le_rfl
  have prof := prog_prof ht.facts coins_prof 7 (by omega)
  have kinds := (kinds_of ht.facts coins_prof).2
  have len := claims_last S
  have A := meets (v := atSlot t V s) (cl := claimsAt t 11) (f := got t γ s) fun j hj => by
    have kind : (claimsAt t 11)[j].mask = if j < 2 * attemptGroups t then none else some true := by
      have := congrArg (·[j]?) kinds
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, List.getElem?_append, List.length_replicate,
        List.getElem?_replicate] at this
      split_ifs at this ⊢ with a b
      · exact Option.some.inj this
      · exact Option.some.inj this
    by_cases lo : j < 2 * attemptGroups t
    · rw [if_pos lo] at kind
      refine ⟨⟨fun _ => by simp only [got, if_pos lo, zero_add], fun z => absurd kind z⟩, fun _ => ?_⟩
      rw [← truthAt_eq hj, g j lo s hs]
    · rw [if_neg lo] at kind
      have := M.ties (j - 2 * attemptGroups t) (by omega) s hs
      rw [show 2 * attemptGroups t + (j - 2 * attemptGroups t) = j by omega, truthAt_eq hj] at this
      exact ⟨⟨fun z => by simp [kind] at z, fun _ => this.symm⟩, fun z => by simp [kind] at z⟩
  rw [e] at sure prof
  have a := sure _ A.1 A.2
  have b := prof.2.2 ((List.range (claimsAt t 11).length).map (got t γ s)) (by simp)
  simp only [ends, e]
  generalize k _ = p at a b
  cases p with
  | done x => rfl
  | fail => exact a.elim
  | step _ _ => exact b.elim
end MoulinMajority.Packed.Tru
