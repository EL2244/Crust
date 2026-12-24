import SeedEngine.Witness.ProgramPlainWired
import SeedEngine.Witness.ProgramPlainShape
import SeedEngine.Witness.ProgramPlainClaims

/-! # The premises of the theorem are met by two plain programs -/
noncomputable section
namespace SeedEngine.Witness.Pair
open Finset Function Classical Setting Proof.Plain Sizes

variable (Z : Sizes)

theorem first_good (width : ℕ) : (first Z).Good (matching (first Z)) (profile (parse Z) width) :=
  let ⟨a, b, c, d, e⟩ := plainRules _ _ _ _ (gap (first Z)) (first_shape width) first_plain
  ⟨first_shape width, first_framed.separates, first_meets, a, b, c, d, e, first_gaps⟩

theorem second_good (width : ℕ) (rid : Digest) : (second Z rid).Good (matching (second Z rid)) (profile (parse Z) width) :=
  let ⟨a, b, c, d, e⟩ := plainRules _ _ _ _ (gap (second Z rid)) (second_shape width rid) (second_plain rid)
  ⟨second_shape width rid, (second_framed rid).separates, second_meets rid, a, b, c, d, e,
    fun h => absurd h not_nonempty_empty⟩

theorem card_fields {S : Setting} (y : S.Request) (g : S.Dg) (h : ∀ s c, (y.source s c).1 = g) :
    #y.fields ≤ Fintype.card S.H + 1 := by
  unfold Request.fields
  refine (card_union_le _ _).trans (add_le_add (card_image_le.trans (card_le_univ _)) (card_le_one.2 fun a ha b hb => ?_))
  obtain ⟨s, c, -, rfl⟩ := (mem_filter.1 ha).2
  obtain ⟨s', c', -, rfl⟩ := (mem_filter.1 hb).2
  rw [h, h]

/-- **The premises can be met.** For up to 255 holders, each `f ≥ 1` with `2f + 1` or more holders, and each `C ⊆ C⁺`, the
setting and the profile of the two programs meet the premises of the theorem. -/
theorem plain_ok : (G Z).Ok ∧ ∃ M, (profile (parse Z) (Z.N + 1)).Ok M := by
  refine ⟨Z.setting_ok _, matching, profile_ok _ _ _ (by have := Z.many; have := Z.one; omega) ?_⟩
  rintro ⟨salt, _ | ⟨rid, g⟩⟩ y ⟨⟩
  · exact ⟨first_good Z _, (card_fields (S := G Z) _ 0 fun _ _ => rfl).trans_eq (congrArg (· + 1) (Fintype.card_fin _))⟩
  · exact ⟨second_good Z _ rid, (card_fields (S := G Z) _ g fun _ _ => rfl).trans_eq (congrArg (· + 1) (Fintype.card_fin _))⟩

/-- **What the first program holds:** inputs, a kept product, a bare open place, a sum place with a cut that is not the identity,
a note, a loose place with a product on a lasting wire and one target, an own claim with a product, a link, outputs with
addresses, and a ring that does not fold. It is not sealed. -/
theorem first_holds :
    (∃ v, (first Z).role .bit = .input 0 v) ∧ (∃ φ, (first Z).role .gate = .kept univ φ ∧ φ.prods ≠ []) ∧
    (first Z).Opens .shown .bare ∧ (∃ a w c b, (first Z).role .total = .sum univ a w c b ∧ w ≠ [] ∧ c ≠ id) ∧
    (∃ v, (first Z).role .void = .note 0 v) ∧
    (∃ φ, (first Z).role .tag = .loose univ φ (some 1) ∧ ∃ t ∈ φ.prods, ∀ e, (t.2.lasting .res () e).isSome) ∧
    (∃ φ, (first Z).claim () = some (0, φ) ∧ φ.prods ≠ []) ∧ (first Z).Linked ∧
    (∀ b, ∃ u, (first Z).out .bit b = some u ∧ u.tag = some b) ∧ ¬ (first Z).Folds (.more ()) ∧ (first Z).Folds .two ∧
    ¬ (first Z).Sealed := by
  refine ⟨⟨_, rfl⟩, ⟨_, rfl, nofun⟩, ⟨_, _, rfl⟩, ⟨_, _, _, _, rfl, nofun, fun h => ?_⟩, ⟨_, rfl⟩,
    ⟨_, rfl, _, List.mem_singleton_self _, fun e => ?_⟩, ⟨_, rfl, nofun⟩, singleton_nonempty _, ?_, fun h => h rfl, nofun,
    fun h => h Place.shown⟩
  · have : cut 1 = 1 := congrFun h (1 : ZMod q)
    rw [cut, ZMod.val_one] at this
    exact zero_ne_one (α := ZMod q) (by simpa using this)
  · simp [Wire.map, Wire.last, Wire.single]
  · rintro (_ | _) <;> exact ⟨_, rfl, rfl⟩

/-- **The second program carries the outputs of the first:** it names the addresses that a batch of the first program gives
under the name `rid`, it multiplies the carried wires, and it is sealed. -/
theorem second_carries (rid : Digest) :
    (∀ b, (second Z rid).reads .bit b =
      ((first Z).out .bit b).bind fun u => u.tag.map fun a => ⟨rid, a, u.wire.slot, u.knows⟩) ∧
    (second Z rid).role .gate = .kept univ
      ⟨[(Wire.carry (G := G Z) 0 .bit false, Wire.carry (G := G Z) 0 .bit true)], []⟩ ∧
    (∃ v, (second Z rid).role .bit = .input 0 v) ∧ ((second Z rid).claim ()).isSome ∧ (second Z rid).Sealed := by
  refine ⟨?_, rfl, ⟨_, rfl⟩, rfl, fun p => ?_⟩
  · rintro (_ | _) <;> rfl
  · cases p <;> trivial

end SeedEngine.Witness.Pair
