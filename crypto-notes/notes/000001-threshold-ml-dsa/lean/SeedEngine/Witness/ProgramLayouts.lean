import SeedEngine.Witness.ProgramExactRules
import SeedEngine.Witness.ProgramRelaid

/-! # A tree in the order 0, and the form with no fold

The program with an exact sum takes two further layouts. In the first, each layer of a tree puts its new variable first, and a
dealer has one pair of weights for each layer. In the second no ring folds, which needs `3f + 1` preparers. -/
noncomputable section
namespace SeedEngine.Witness.Exact
open Finset Function Classical Setting Sizes Proof.Plain

variable (Z : Sizes)

/-- Each list of salts names a request for the program. -/
def parseTo (P : (G Z).Program) (x : Fin Z.N → Digest) : Option (G Z).Request := some ⟨P, x, fun _ c => c.elim⟩

theorem relaid_ok {order pair scale blocks}
    (hb : blocks = (program Z).blocks ∨ (blocks = fun _ => []) ∧ 3 * Z.f + 1 ≤ #(program Z).preparers)
    (sep : (relaid (program Z) order pair scale blocks).Separates) :
    (G Z).Ok ∧ ∃ M, (profile (n := names Z.N) (parseTo Z (relaid (program Z) order pair scale blocks)) Z.N).Ok M := by
  obtain ⟨ok, M, hM⟩ := exact_ok Z
  refine ⟨ok, fun _ => M (program Z), profile_ok _ _ _ hM.two fun x y hy => ?_⟩
  cases hy
  exact ⟨good_relaid (hM.good x _ rfl).1 rfl rfl hb sep, (hM.good x _ rfl).2⟩

/-- The layer of a step. -/
def layerOf (i : Fin (parts 10)) : Fin (parts 10) :=
  ⟨#{k ∈ range 10 | parts (k + 1) ≤ i.val}, (card_filter_le _ _).trans_lt (by decide)⟩

/-- All steps of a layer take one name. -/
def byLayer : (G Z).Line → (G Z).Line
  | .layer j i => .layer j (layerOf i)
  | l => l

/-- The program with each new variable first, and one pair for each layer. -/
def turned : (G Z).Program := relaid (program Z) (fun _ _ => 0) (Z.pairs _ ∘ byLayer Z) (program Z).scale (program Z).blocks

theorem turned_separates : (turned Z).Separates := by
  refine pairsSeparate _ _ (fun c l l' h h' e => ?_) fun _ _ _ => isUnit_one
  have key : ∀ i i' : Fin (parts 10), (∃ k < 10, i.val + 1 = parts (k + 1)) → (∃ k < 10, i'.val + 1 = parts (k + 1)) →
      layerOf i = layerOf i' → i = i' := by decide +kernel
  have e : byLayer Z l = byLayer Z l' := Z.pairs_injective _ e
  cases l <;> cases l' <;> simp only [byLayer, Line.layer.injEq, reduceCtorEq] at e <;> try exact e
  rw [e.1, key _ _ h.2.2 h'.2.2 e.2]

/-- **A tree in the order 0 meets all rules,** for each corrupt set and each `C⁺`. -/
theorem turned_ok : (G Z).Ok ∧ ∃ M, (profile (n := names Z.N) (parseTo Z (turned Z)) Z.N).Ok M :=
  relaid_ok Z (.inl rfl) (turned_separates Z)

/-- All holders are dealers. After two layers the point holds the last coin first, where the first layout holds it last. The 55
steps of a tree take ten pairs. -/
theorem turned_holds : (turned Z).dealers = univ ∧ (∀ j k, (turned Z).order j k = 0) ∧
    (∀ j o W v, let z := (Seen.step v 7).z j
      ((turned Z).stage j o W v 3).u = [z 2, z 1] ∧ ((program Z).stage j o W v 3).u = [z 1, z 2]) ∧
    ∀ j, parts ((turned Z).layers j) = 55 ∧ #(univ.image fun i => (turned Z).pair (.layer j i)) = 10 := by
  refine ⟨rfl, fun _ _ => rfl, fun j o W v => ⟨?_, ?_⟩, fun j => ⟨(by decide : parts 10 = 55), ?_⟩⟩
  · simp [Program.stage, Stage.afterAt, Stage.stepAt, Stage.Ends, putAt]
    rfl
  · simp [Program.stage, Stage.afterAt, Stage.stepAt, Stage.Ends, putAt]
    rfl
  · have : #(univ.image layerOf) = 10 := by decide +kernel
    refine Eq.trans ?_ this
    rw [← card_image_of_injective (univ.image layerOf) (f := fun i => Z.pairs (names Z.N) (.layer j i))
      fun a b e => (Line.layer.inj (Z.pairs_injective _ e)).2, image_image]
    rfl

/-- The program with no fold. -/
def flat : (G Z).Program := relaid (program Z) (program Z).order (program Z).pair (program Z).scale fun _ => []

/-- **The form with no fold meets all rules among `3f + 1` or more holders,** for each corrupt set and each `C⁺`. -/
theorem flat_ok (h : 3 * Z.f + 1 ≤ Z.N) : (G Z).Ok ∧ ∃ M, (profile (n := names Z.N) (parseTo Z (flat Z)) Z.N).Ok M :=
  relaid_ok Z (.inr ⟨rfl, h.trans_eq (card_fin _).symm⟩)
    (pairsSeparate _ _ (fun _ _ _ _ _ e => Z.pairs_injective _ e) fun _ _ _ => isUnit_one)

/-- No ring folds, and the rings of bits and of residues check products. -/
theorem flat_holds : (∀ c, ¬ (flat Z).Folds c) ∧
    ∀ o W v, (flat Z).entries .two o W v 0 ≠ [] ∧ (flat Z).entries (.odd ()) o W v 0 ≠ [] := by
  have key (c o W v l t) (h : ((flat Z).row c o W v l).prods = [t]) : (flat Z).entries c o W v 0 ≠ [] :=
    List.ne_nil_of_mem (List.mem_flatMap.2 ⟨l, mem_toList.2 (mem_univ l), List.mem_map.2
      ⟨t, List.mem_filter.2 ⟨h ▸ List.mem_singleton_self t, @decide_eq_true _ (_) (Subsingleton.elim _ _)⟩, rfl⟩⟩)
  have zero : 0 < parts 10 := by decide
  exact ⟨fun c h => h rfl, fun o W v => ⟨key _ o W v (.layer 0 ⟨0, zero⟩) _
    (congrArg Row.prods (if_pos ⟨mem_univ _, zero, le_rfl⟩)), key _ o W v (.place .square) _ rfl⟩⟩

/-- Control: among `3f` or fewer holders this form does not have the shape that the rules ask for. -/
theorem flat_fails (h : Z.N ≤ 3 * Z.f) (X : (G Z).Profile) : ¬ (flat Z).Shape X := fun hs => by
  let W : (G Z).World := ⟨⟨fun _ => Classical.arbitrary _, fun _ c => c.elim, fun _ c => c.elim, fun _ c => c.elim⟩,
    fun _ => Classical.arbitrary _⟩
  have := hs.folds (.odd ()) none W [] 0
  rw [if_neg ((flat_holds Z).1 _)] at this
  refine this.elim ((flat_holds Z).2 none W []).2 fun many => ?_
  have : 3 * Z.f + 1 ≤ Z.N := many.trans_eq (card_fin _)
  omega

/-- There are sizes with 25 holders, `f = 8` and eight corrupt holders. -/
theorem flat_sizes : ∃ Z : Sizes, Z.N = 25 ∧ Z.f = 8 ∧ #Z.corrupt = 8 ∧ 3 * Z.f + 1 ≤ Z.N := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 8) (by simp)
  exact ⟨⟨25, 8, by norm_num, by norm_num, by norm_num, S, ⟨S, hS⟩, Subset.rfl⟩, rfl, rfl, hS, le_rfl⟩

end SeedEngine.Witness.Exact
