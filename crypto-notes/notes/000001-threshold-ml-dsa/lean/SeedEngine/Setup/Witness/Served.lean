import SeedEngine.Setup.Statement.Engine
import SeedEngine.Setup.Witness.Designs
import SeedEngine.Witness.PackedProgram
/-! # The setting of the designs serves the engine, with the anchors of the specification -/
noncomputable section
namespace SeedEngine.Setup.Witness.Served
open Finset Classical Common Function
open _root_.SeedEngine.Setup.Setting
open SeedEngine.Setting (Has)
open SeedEngine.Witness (Wide Close)
open GyreHelped.Links (Key Digest)

section Serves
variable {E : SeedEngine.Setting} [E.Chosen] {N : ℕ} (e : E.H ↪ Fin (N + 3)) (A : Finset (Finset E.H))

omit [E.Chosen] in
/-- The terms name the holders, the degree and the anchors of the engine. -/
def Fit (τ : Profile N) : Prop := τ.1.1 = univ.map e ∧ τ.1.2.1.val = E.f ∧ τ.1.2.2 = A.image (·.map e)

omit [E.Chosen] in
/-- The sets for covers are the anchors with one more holder. -/
def Anchored : Prop := ∀ B, B ∈ E.family ↔ ∃ O ∈ A, ∃ j ∉ O, B = insert j O

omit [E.Chosen] in
/-- The name of the key of a set. -/
def named : E.Sets ⊕ E.family ↪ Sets N :=
  ⟨Sum.map (·.1.map e) (·.1.map e), Sum.map_injective.2
    ⟨fun _ _ h => Subtype.ext (map_injective e h), fun _ _ h => Subtype.ext (map_injective e h)⟩⟩

variable {e A}
omit [E.Chosen] in
theorem members_named (hA : Anchored A) {τ : Profile N} (h : Fit e A τ) (U) :
    τ.members (named e U) = (univ.filter (Has · (setName U))).map e := by
  obtain ⟨a, b, c⟩ := h
  rcases U with U | B
  · refine (if_pos ⟨a ▸ map_subset_map.2 (subset_univ _), by rw [card_map, U.2, b]⟩).trans ?_
    ext j
    simp only [a, mem_sdiff, mem_map, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨⟨i, x⟩, y⟩ => ⟨i, fun z => y ⟨i, z, x⟩, x⟩, fun ⟨i, x, y⟩ => ⟨⟨i, y⟩, fun ⟨l, z, w⟩ => x (e.injective (w.trans y.symm) ▸ z)⟩⟩
  · obtain ⟨O, x, j, y, z⟩ := (hA B).1 B.2
    have t : τ.members (named e (.inr B)) = B.1.map e :=
      if_pos ⟨O.map e, c ▸ mem_image_of_mem _ x, e j, by simp [a, y], by ext l; simp [z]⟩
    rw [t]
    congr 1
    ext l
    rw [mem_filter, and_iff_right (mem_univ l)]
    exact (and_iff_left B.2).symm

variable (e A) (K : E.Keying) (n : ℕ) (Ek : Type) [Fintype Ek] [Nonempty Ek] (h₁ h₂ h₃)

/-- The set-up: the setting of the designs, with the corrupt holders and the labels of the engine. -/
abbrev setup : Setting := designs N n (E.corrupt.map e) Ek K.Label K.Ans h₁ h₂ h₃

variable {A K} in
/-- It serves the engine on all terms that fit, with any list of KEM keys. -/
def serves (hA : Anchored A) (k : Key ≃ K.Key) : Serves E K (setup e K n Ek h₁ h₂ h₃) :=
  ⟨e, fun _ => mem_map' e, fun τ => Fit e A τ.1, fun _ h => h.1, named e, fun _ h => members_named hA h, k, .refl _, fun _ => .refl _⟩

variable {A} in
omit [E.Chosen] in
theorem exists_fit (one : 1 ≤ E.f) (many : 2 * E.f + 1 ≤ Fintype.card E.H) (full : ∀ O ∈ A, O.Nonempty) : ∃ τ, Fit e A τ := by
  have := (Fintype.card_le_of_embedding e).trans_eq (Fintype.card_fin _)
  refine ⟨⟨(univ.map e, ⟨E.f, by omega⟩, A.image (·.map e)), one, by simpa using many, fun B hB => ?_⟩, rfl, rfl, rfl⟩
  obtain ⟨O, x, rfl⟩ := mem_image.1 hB
  exact ⟨map_subset_map.2 (subset_univ _), (full O x).map⟩

variable {A K} in
/-- **The setting of the designs serves the engine.** Take an engine with `f ≥ 1` and `2f + 1` or more holders among `N + 3` parties, whose sets
for covers are the anchors with one more holder. For any hashes the setting meets the premise on families and makes the keys of the engine.
For each list of KEM keys some terms fit, and on terms that fit it makes no other key. -/
theorem designs_serve (hA : Anchored A) (k : Key ≃ K.Key) (one : 1 ≤ E.f) (many : 2 * E.f + 1 ≤ Fintype.card E.H)
    (full : ∀ O ∈ A, O.Nonempty) : (setup e K n Ek h₁ h₂ h₃).Ok ∧ ∃ T : Serves E K (setup e K n Ek h₁ h₂ h₃),
      T.same = e ∧ (∀ ek, ∃ τ, T.fits (τ, ek)) ∧
      ∀ τ, T.fits τ → ∀ U, ((setup e K n Ek h₁ h₂ h₃).members τ U).Nonempty → U ∈ Set.range T.set := by
  refine ⟨designs_ok, serves e n Ek h₁ h₂ h₃ hA k, rfl, fun _ => exists_fit e one many full, fun τ ⟨a, b, c⟩ U hU => ?_⟩
  rcases U with U | B
  · have : U ⊆ τ.1.1.1 ∧ #U = τ.1.1.2.1 := by_contra fun x => hU.ne_empty (if_neg x)
    obtain ⟨V, -, rfl⟩ := subset_map_iff.1 (a ▸ this.1)
    exact ⟨.inl ⟨V, by rw [← b, ← this.2, card_map]⟩, rfl⟩
  · obtain ⟨O, x, j, y, rfl⟩ : ∃ O ∈ τ.1.1.2.2, ∃ j ∈ τ.1.1.1 \ O, B = insert j O := by_contra fun x => hU.ne_empty (if_neg x)
    rw [c] at x
    obtain ⟨V, v, rfl⟩ := mem_image.1 x
    obtain ⟨y, z⟩ := mem_sdiff.1 y
    rw [a] at y
    obtain ⟨i, -, rfl⟩ := mem_map.1 y
    refine ⟨.inr ⟨insert i V, (hA _).2 ⟨V, v, i, fun w => z (mem_map_of_mem e w), rfl⟩⟩, congrArg Sum.inr ?_⟩
    ext l; simp [eq_comm]
end Serves

/-! ## The anchors of the specification -/

/-- The number `n_c` of groups. -/
def groups (N f κ : ℕ) : ℕ := (N - f - 1) / (κ - 1)

/-- The holders below `f + n_c (κ - 1) + 1` form groups by their numbers modulo `n_c`, and each set of `κ` in a group is an anchor. -/
def anchors (N f κ : ℕ) : Finset (Finset (Fin N)) :=
  {O | #O = κ ∧ ∃ i, ∀ j ∈ O, j.val < f + groups N f κ * (κ - 1) + 1 ∧ j.val % groups N f κ = i}

/-- The terms that section 9 of `specs/seed-engine.md` takes for two or more slots. -/
structure Slotted where
  (N f κ : ℕ)
  two : 2 ≤ κ
  cap : κ ≤ f + 1
  many : 3 * f < N
  few : N ≤ 31
  corrupt : Finset (Fin N)
  plus : SeedEngine.Sets (Fin N) f
  within : corrupt ⊆ plus.1

/-- The engine with these slots and keys for covers. -/
@[reducible] def Slotted.wide (S : Slotted) : Wide where
  N := S.N
  f := S.f
  κ := S.κ
  one := by have := S.two; have := S.cap; omega
  pos := ⟨by have := S.two; omega⟩
  room := by have := S.few; have := S.cap; have := S.many; omega
  corrupt := S.corrupt
  plus := S.plus
  within := S.within
  family := {B | ∃ O ∈ anchors S.N S.f S.κ, ∃ j ∉ O, B = insert j O}

instance (S : Slotted) : S.wide.setting.Chosen := ⟨S.plus⟩

theorem mem_anchors {N f κ O} : O ∈ anchors N f κ ↔
    #O = κ ∧ ∃ i, ∀ j ∈ O, j.val < f + groups N f κ * (κ - 1) + 1 ∧ j.val % groups N f κ = i := by simp [anchors]

theorem Slotted.mem_family (S : Slotted) {B} : B ∈ S.wide.family ↔ ∃ O ∈ anchors S.N S.f S.κ, ∃ j ∉ O, B = insert j O := by
  simp

theorem Slotted.anchored (S : Slotted) : Anchored (E := S.wide.setting) (anchors S.N S.f S.κ) := fun B => by
  convert S.mem_family (B := B)

/-- **The anchors of the specification meet the rule on spare parties,** so a packed program on these keys lies under the bound. -/
theorem Slotted.spare (S : Slotted) : S.wide.program.Spare ∧ Close S.wide.profile := by
  have two := S.two; have cap := S.cap; have many := S.many
  have le : groups S.N S.f S.κ * (S.κ - 1) ≤ S.N - S.f - 1 := Nat.div_mul_le_self _ _
  have pos : 0 < groups S.N S.f S.κ := Nat.div_pos (by omega) (by omega)
  have spare : S.wide.program.Spare := by
    refine ⟨?_, (Fintype.card_fin _).trans_le cap, fun B hB => ?_, fun (A : Finset (Fin S.N)) _ hA => ?_⟩
    · show 2 * S.f + Fintype.card (Fin S.κ) ≤ #(univ : Finset (Fin S.N))
      simp only [Fintype.card_fin, card_univ]; omega
    · obtain ⟨O, x, j, y, rfl⟩ := S.mem_family.1 hB
      rw [card_insert_of_notMem y, (mem_anchors.1 x).1]
      exact congrArg (· + 1) (Fintype.card_fin _).symm
    · have hA : S.N ≤ #A + S.f := (card_fin S.N).symm.trans_le hA
      obtain ⟨O, x, y, i, z⟩ := SeedEngine.Proof.anchors (Fin S.N) (groups S.N S.f S.κ) S.κ S.f
        ((univ : Finset (Fin (S.f + groups S.N S.f S.κ * (S.κ - 1) + 1))).map (Fin.castLEEmb (by omega))) A
        (fun j => ⟨j.val % _, Nat.mod_lt _ pos⟩) (by
          have : #A + #Aᶜ = S.N := (card_add_card_compl A).trans (Fintype.card_fin _)
          convert (by omega : #Aᶜ ≤ S.f)) (by simp)
      replace y (j) (h : j ∈ O) : j ∈ A ∧ j.val < S.f + groups S.N S.f S.κ * (S.κ - 1) + 1 := by
        have := y h
        simp only [mem_inter, mem_map, mem_univ, true_and] at this
        obtain ⟨a, b, rfl⟩ := this
        exact ⟨a, b.2⟩
      refine ⟨O, fun j h => (y j h).1, x.trans (Fintype.card_fin _).symm, fun j _ h => ?_⟩
      exact (S.anchored _).2 ⟨O, mem_anchors.2 ⟨x, i, fun l k => ⟨(y l k).2, congrArg Fin.val (z l k)⟩⟩, j, h, by convert rfl⟩
  exact ⟨spare, Wide.packed_at_size spare⟩

end SeedEngine.Setup.Witness.Served
