import Aggregate.Descent.Proof.Descent
/-! A chain of proofs in which nothing decodes. With free extractors the premises hold with no error, and the game is won
with certainty at each depth, so the bound is met with equality. With no extractor, each accepted object still has a
witness, folds are sound and the game at depth 0 is never won, while the game at depth 1 is always won. The bound also
fails with no error for folds, and with no law on the way down. -/
noncomputable section
namespace Aggregate.Descent.Witness
open Proof

/-- Object `n` has level `n`, and node `n` is its statement with the one child `n - 1`. -/
abbrev chain : Shape where
  Run := Unit
  Obj := ℕ
  Node := ℕ
  level := id
  kids n := [n - 1]
  rel _ := True
  tied _ _ := True
  accTrue _ := True
  claimsTrue _ := True
  bad _ _ := true
  opens w y := w = y

theorem lawful : chain.Lawful where
  tie := fun _ _ _ _ => trivial
  acc := fun _ _ => trivial
  down := by
    rintro r w y - - rfl - h
    exact ⟨w - 1, by simp, rfl, by simp only [id] at h ⊢; omega⟩

theorem pr_pure {α : Type} (a : α) (E : α → Prop) (h : E a) : pr (PMF.pure a) E = 1 := by
  simp [pr, PMF.toOuterMeasure_pure_apply, h]

theorem pr_pure_not {α : Type} (a : α) (E : α → Prop) (h : ¬ E a) : pr (PMF.pure a) E = 0 := by
  simp [pr, PMF.toOuterMeasure_pure_apply, h]

/-- Player `n` hands over node `n + 1` with its child, and extractor `n` adds node `n`. A step down costs one unit. -/
def free : Programs chain ℕ where
  Player := ℕ × ℕ
  Extractor := ℕ × ℕ
  size P := P.2
  law P := PMF.pure ⟨(), P.1 + 1, P.1⟩
  lawExt E := PMF.pure (⟨(), E.1 + 1, E.1⟩, E.1)
  down j E := (if E.1 = j + 1 then j else E.1, E.2 + 1)
  law_down j E := by
    rw [PMF.pure_map]
    by_cases h : E.1 = j + 1 <;> simp [step, h]

theorem pure_le {α β : Type} {a : α} {b : β} {E : α → Prop} {E' : β → Prop} (h : E a → E' b) :
    √(pr (PMF.pure a) E) ≤ √(0 + pr (PMF.pure b) E') + 0 := by
  rw [zero_add, add_zero]
  refine Real.sqrt_le_sqrt ?_
  by_cases ha : E a
  · exact ((pr_pure _ _ ha).trans (pr_pure _ _ (h ha)).symm).le
  · exact (pr_pure_not _ _ ha).le.trans (pr_nonneg _ _)

theorem free_premises (j : ℕ) : FoldSound free 0 j ∧ Grows free (extract free (fun _ => id) j) (· + 1) ∧ Knowledge free id 0 0 j :=
  ⟨fun _ _ _ => (pr_pure_not _ _ fun h => h.2.2 trivial).le, fun _ _ hP => Nat.succ_le_succ hP,
    fun _ _ _ => pure_le fun h => ⟨h, fun _ => ⟨rfl, trivial⟩⟩⟩

theorem free_wins (J : ℕ) : pr (free.law (J, 0)) (Win chain J) = 1 :=
  pr_pure _ _ ⟨trivial, trivial, trivial, by simp, le_rfl, rfl⟩

/-- One player, which hands over an object of level 1, and no extractor. -/
def blind : Programs chain Unit where
  Player := Unit
  Extractor := Empty
  size _ := ()
  law _ := PMF.pure ⟨(), 2, 1⟩
  lawExt := Empty.elim
  down _ := Empty.elim
  law_down _ E := E.elim

/-- Soundness of each level does not bound the game at depth 1. -/
theorem soundness_not_enough :
    (∀ y : chain.Obj, ∃ w, chain.opens w y ∧ chain.rel w) ∧ (∀ j, FoldSound blind 0 j) ∧
      (∀ P, pr (blind.law P) (Win chain 0) = 0) ∧ pr (blind.law ()) (Win chain 1) = 1 :=
  ⟨fun y => ⟨y, rfl, trivial⟩, fun _ _ _ _ => (pr_pure_not _ _ fun h => h.2.2 trivial).le,
    fun _ => pr_pure_not _ _ fun h => absurd h.2.2.2.2.1 (by decide),
    pr_pure _ _ ⟨trivial, trivial, trivial, by simp, le_rfl, rfl⟩⟩

/-- The chain in which each claim of a child is false, and the chain in which inner proofs decode. -/
abbrev falseClaims : Shape := { chain with claimsTrue := fun _ => False }
@[inherit_doc falseClaims] abbrev soundLeaf : Shape := { chain with bad := fun _ n => n ≠ 0 }
/-- A player that hands over an object of level 1, beside an extractor that extracts nothing. -/
def stuck : Programs falseClaims Unit where
  Player := Unit
  Extractor := Unit
  size _ := ()
  law _ := PMF.pure ⟨(), 2, 1⟩
  lawExt _ := PMF.pure (⟨(), 2, 1⟩, 2)
  down _ _ := ()
  law_down j _ := by rw [PMF.pure_map]; cases j <;> simp [step]
/-- The same player, beside an extractor that opens the object. -/
def opened : Programs soundLeaf Unit where
  Player := Bool
  Extractor := Bool
  size _ := ()
  law b := PMF.pure (if b then ⟨(), 2, 1⟩ else ⟨(), 1, 1⟩)
  lawExt b := PMF.pure (if b then ⟨(), 2, 1⟩ else ⟨(), 1, 1⟩, 1)
  down j b := b && j ≠ 0
  law_down j b := by rw [PMF.pure_map]; cases j <;> cases b <;> simp [step]

/-- The error of folds and the law `down` are needed: all other premises hold with no error, the game at depth 1 is won,
and no player wins at depth 0. -/
theorem needed :
    (falseClaims.Lawful ∧ Knowledge stuck id 0 0 0 ∧ pr (stuck.law ()) (Win _ 1) = 1 ∧ ∀ P, pr (stuck.law P) (Win _ 0) = 0) ∧
    FoldSound opened 0 0 ∧ Knowledge opened id 0 0 0 ∧ pr (opened.law true) (Win _ 1) = 1 ∧
      ∀ P, pr (opened.law P) (Win _ 0) = 0 :=
  ⟨⟨⟨fun _ _ _ _ => trivial, fun _ _ => trivial, lawful.down (r := ())⟩, fun _ _ _ => pure_le fun h => (h.2 rfl).elim,
      pr_pure _ _ ⟨trivial, trivial, trivial, by simp, le_rfl, rfl⟩,
      fun _ => pr_pure_not _ _ fun h => absurd h.2.2.2.2.1 (by decide)⟩,
    fun _ _ _ => (pr_pure_not _ _ fun h => h.2.2 trivial).le,
    fun _ P _ => pure_le fun h => ⟨h, fun _ => ⟨by cases P <;> rfl, trivial⟩⟩,
    pr_pure _ _ ⟨trivial, trivial, trivial, by simp, le_rfl, rfl⟩,
    fun P => pr_pure_not _ _ fun h => absurd h.2.2.2.2.1 (by cases P <;> decide)⟩

/-- A join of overlapping sets can lose decodability: the planted index's digits add. -/
theorem overlap_fails : ∃ (T : Trapdoor Unit Unit) (t₁ t : Tuple Unit Unit 101),
    Decodable T t₁ ∧ t.set = t₁.set ∪ t₁.set ∧ t.cs = 1 ∧ t.ci = t₁.ci + t₁.ci ∧ t.phase = t₁.phase + t₁.phase ∧
      ¬ Decodable T t := by
  refine ⟨⟨0, 0, 0, 0, some (), fun X => X () = 1, 10, 4, 4⟩, ⟨{()}, 1, 1, fun _ => 10⟩, ⟨{()}, 1, 2, fun _ => 20⟩,
    ⟨rfl, by decide, by decide, fun _ => 1, 0, fun _ => rfl, fun h => absurd rfl (h () (by simp)), fun _ => by simp⟩,
    by simp, rfl, rfl, by funext x; cases x; decide, ?_⟩
  rintro ⟨-, -, -, X, ν, hg, -, hr⟩
  obtain ⟨l, u, hp⟩ := hr ()
  have hX : X () = 1 := hg ⟨(), by simp, rfl⟩
  have hν : ν () = 0 := by simp at l u; omega
  rw [hX, hν] at hp
  exact absurd hp (by decide)

end Aggregate.Descent.Witness
