import SeedEngine.Witness.ProgramExactRules
import SeedEngine.Witness.ProgramBasis
import SeedEngine.Witness.ProgramRelaid

/-! # Eleven rows of residues in one group

The program keeps eleven products of drawn residues. Their rows share one weight, and take the elements of a basis of the field
of `q¹¹` elements as factors. -/
noncomputable section
namespace SeedEngine.Witness.Group
open Finset Function Classical Setting Sizes Proof.Plain

/-- The sources in a stream: pieces of two residues for each place. -/
abbrev Src := Fin 11 → ZMod q × ZMod q

/-- The names. A stream holds the sources and a piece of each mask, and a request is named by its salts. -/
@[reducible] def names (N : ℕ) : Names where
  Place := Fin 11
  Claim := Empty
  Tie := Empty
  Num := Empty
  Digit := Empty
  sort _ := .res
  claimSort _ := .res
  Car _ := Empty
  Las _ := Empty
  Out _ := Fin 11
  Stream := Src × (Fin 11 → ZMod q)
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Src × (Fin 11 → ZMod q)
  Name := Fin N → Digest

variable (Z : Sizes)

/-- The setting. -/
abbrev G : Setting := Z.setting (names Z.N)

instance : (G Z).Chosen := ⟨Z.plus⟩

theorem plus_eq : (G Z).plus = Z.plus := rfl

/-- The layout of the streams. -/
def layout : (G Z).Layout := ⟨Src, Prod.fst, .refl _⟩

/-- A drawn residue. -/
def drawn (g : Src → ZMod q) : (G Z).Wire Z.res := .drawn 0 fun t => ⟨g t.1, trivial⟩

/-- The outputs are the kept products. -/
def out : (s : Row4) → Fin 11 → Option ((G Z).Output (Z.kind s))
  | .res, p => some ⟨.held (G := G Z) p 0 none fun t => t.2 p, none, ∅⟩
  | _, _ => none

/-- The program with a pair for each row. -/
def core : (G Z).Program :=
  { Z.empty (names Z.N) with
    round := fun _ => 1, role := fun p => .kept univ ⟨[(drawn Z fun a => (a p).1, drawn Z fun a => (a p).2)], []⟩
    mask := fun p t => t.2 p, out := out Z }

/-- All places share a pair. -/
def pair : (G Z).Line → (G Z).A × Option (G Z).B
  | .place _ => (.inl (0 : Fin 11), none)
  | l => Z.pairs _ l

/-- The factors of their rows are a basis. -/
def scale : (c : (G Z).Rg) → (G Z).Line → ((G Z).ring c).Λ
  | .odd _, .place p => basisF p
  | _, _ => 1

/-- The program with one group. -/
def program : (G Z).Program := relaid (core Z) (core Z).order (pair Z) (scale Z) (core Z).blocks

/-- Each list of salts names a request. -/
def parse (x : Fin Z.N → Digest) : Option (G Z).Request := some ⟨program Z, x, fun _ c => c.elim⟩

theorem framed : Framed (core Z) := ⟨rfl, rfl, rfl, fun h => absurd h not_nonempty_empty, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shape (width : ℕ) : (core Z).Shape (profile (parse Z) width) := by
  refine (framed Z).shape _ _ (by simp) ⟨fun p S φ _ h => ?_, fun c => c.elim⟩ (fun _ => .inl rfl)
    (fun p => ⟨⟨le_rfl, (framed Z).panel _, ⟨fun t ht => ?_, nofun⟩, (framed Z).checks _⟩, le_rfl⟩) le_rfl (fun c => c.elim)
    (fun s o u h => ?_) (fun h => absurd h not_nonempty_empty) (fun j hj => absurd hj (notMem_empty j)) fun ι => ι.2.elim
  · rcases h with h | ⟨_, h⟩ <;> cases h
    simp
  · cases List.mem_singleton.1 ht
    exact ⟨placed_drawn _ _ _, placed_drawn _ _ _, rfl⟩
  · cases s <;> cases h
    exact ⟨placed_held _ _ _ _ _, nofun⟩

theorem plain : (core Z).Plain (layout Z) := by
  have built {v A B} (g) : (core Z).Built (layout Z) v A B (drawn Z g) :=
    .family (G := G Z) (L := layout Z) (k := Z.res) 0 _ fun a : Src => ⟨g a, trivial⟩
  refine ⟨⟨⟨fun a b h h' => Prod.ext h (funext fun p => h' p trivial), fun a m => ⟨(a.1, m), rfl, fun _ _ => rfl⟩⟩,
    fun p => ⟨fun t ht => ?_, nofun⟩, fun c => c.elim, fun j hj => absurd hj (notMem_empty j), fun ι => ι.2.elim,
    fun s o u h => ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun p ⟨S, φ, h⟩ => by cases h⟩
  · cases List.mem_singleton.1 ht
    exact ⟨built fun a => (a p).1, built fun a => (a p).2, rfl⟩
  · cases s <;> cases h
    exact ⟨.kept (G := G Z) (P := core Z) (p := o) trivial rfl, Z.res_exact⟩

theorem lies {c l} (h : (program Z).Lies c l) : c = .odd () ∧ ∃ p, l = .place p := by
  cases l with
  | place p =>
    cases c with
    | odd m => exact ⟨rfl, p, rfl⟩
    | _ => cases h.2
  | claim n => exact n.elim
  | coin b => exact absurd h.2 not_nonempty_empty
  | layer j i => exact absurd h.2.1 (notMem_empty j)
  | leaves j => exact absurd h.2 (notMem_empty j)

/-- The program meets the premise of `BasesSeparate`. -/
theorem grouped (c a) : ∃ A : Subring ((G Z).ring c).Λ,
    (∀ l, (program Z).Lies c l → (program Z).pair l = a → (program Z).Within c A l) ∧
    LinearIndependent A fun l : {l // (program Z).Lies c l ∧ (program Z).pair l = a} => (program Z).scale c l := by
  by_cases e : c = .odd ()
  · subst e
    choose place hp using fun l : {l // (program Z).Lies (.odd ()) l ∧ (program Z).pair l = a} => (lies Z l.2.1).2
    refine ⟨(algebraMap (ZMod q) FieldF).range, fun l h _ => ?_, ?_⟩
    · obtain ⟨-, p, rfl⟩ := lies Z h
      rintro ι ⟨⟩
      exact ⟨one_mem _, fun w _ => ⟨w, rfl⟩⟩
    · have := (independent_range basisF.linearIndependent).comp place fun l l' e => Subtype.ext (by rw [hp, hp, e])
      exact (funext fun l => (congrArg (scale Z (.odd ())) (hp l)).symm : basisF ∘ place = fun l => scale Z (.odd ()) l.1) ▸ this
  · have : IsEmpty {l // (program Z).Lies c l ∧ (program Z).pair l = a} := ⟨fun l => e (lies Z l.2.1).1⟩
    exact ⟨⊤, fun l h => (e (lies Z h).1).elim, linearIndependent_empty_type⟩

/-- **A program whose rows form a group along a basis meets all rules,** for each corrupt set and each `C⁺`. -/
theorem group_ok : (G Z).Ok ∧ ∃ M, (profile (n := names Z.N) (parse Z) Z.N).Ok M := by
  refine ⟨Z.setting_ok _, fun _ => (core Z).natural (layout Z) 0,
    profile_ok _ _ _ (by have := Z.one; have := Z.many; omega) fun x y hy => ?_⟩
  cases hy
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := plainRules _ _ _ _ 0 (shape Z Z.N) (plain Z)
  refine ⟨good_relaid ⟨shape Z _, (framed Z).separates, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅,
    fun h => absurd h not_nonempty_empty⟩ rfl rfl (.inl rfl) (basesSeparate _ _ (grouped Z)), ?_⟩
  exact (Exact.fields_le (G := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)

/-- Each of the eleven places keeps a product, which the field of `q¹¹` elements checks. All rows share one pair, and their factors
are the basis. -/
theorem group_holds (p : Fin 11) : (∃ φ, (program Z).role p = .kept univ φ ∧ φ.prods ≠ []) ∧ (program Z).Lies (.odd ()) (.place p) ∧
    (∀ p', (program Z).pair (.place p) = (program Z).pair (.place p')) ∧ (program Z).scale (.odd ()) (.place p) = basisF p :=
  ⟨⟨_, rfl, nofun⟩, ⟨.inl ⟨_, _, rfl⟩, rfl⟩, fun _ => rfl, rfl⟩

end SeedEngine.Witness.Group
