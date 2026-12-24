import SeedEngine.Witness.ProgramPlainOk
import SeedEngine.Witness.GameSmall
import SeedEngine.Statement.Sampler

/-! # The written sampler on two plain programs, and what its tools must do -/
noncomputable section
namespace SeedEngine.Witness.Pair
open Finset Function Classical Setting Sizes

variable {Z : Sizes}

/-- The pieces of masks stand at the positions of their places. -/
def tools (P : (G Z).Program) : (G Z).Tools where
  reset a m := (a.1, fun p => if P.Masked p then m p else a.2 p)
  base ρ := (ρ.1.1, fun p => if P.Masked p then ρ.2 p else ρ.1.2 p)

theorem tools_fit {P : (G Z).Program} (hm : P.mask = fun p t => t.2 p) : (tools P).Fit P (layout P) where
  src a m := Prod.ext rfl (funext fun p => by by_cases k : P.Masked p <;> simp [layout, tools, k])
  mask a m p k := by rw [hm]; exact if_pos k
  base a m := ⟨Prod.ext rfl (funext fun p => by
      show (if P.Masked p then 0 else if P.Masked p then m p else if P.Masked p then 0 else a.2 p) = if P.Masked p then 0 else a.2 p
      split_ifs <;> rfl),
    fun p k _ => by rw [hm]; exact if_pos k⟩

variable (Z)

/-- **The premises can be met.** The profile of the two programs, of which the first is not sealed, meets all premises of
`RealizesSampled` on programs. -/
theorem sampled_ok : (G Z).Ok ∧ ¬ (first Z).Sealed ∧ ∃ M, (profile (parse Z) (Z.N + 1)).Ok M ∧
    ∃ J : (G Z).Program → (G Z).Tools, ∀ x y, (profile (parse Z) (Z.N + 1)).parse x = some y → ¬ y.prog.Sealed →
      ∃ L gap, y.prog.Plain L ∧ (J y.prog).Fit y.prog L ∧ M y.prog = y.prog.natural L gap := by
  refine ⟨Z.setting_ok _, fun h => h Place.shown, matching,
    profile_ok _ _ _ (by have := Z.many; have := Z.one; omega) ?_, tools, ?_⟩
  · rintro ⟨salt, _ | ⟨rid, g⟩⟩ y ⟨⟩
    · exact ⟨first_good Z _, (card_fields (S := G Z) _ 0 fun _ _ => rfl).trans_eq (congrArg (· + 1) (Fintype.card_fin _))⟩
    · exact ⟨second_good Z _ rid, (card_fields (S := G Z) _ g fun _ _ => rfl).trans_eq (congrArg (· + 1) (Fintype.card_fin _))⟩
  · rintro ⟨salt, _ | ⟨rid, g⟩⟩ y ⟨⟩ -
    · exact ⟨_, _, first_plain, tools_fit rfl, rfl⟩
    · exact ⟨_, _, second_plain rid, tools_fit rfl, rfl⟩

end SeedEngine.Witness.Pair

namespace SeedEngine.Witness
open Finset Function Classical Setting

/-- **A fitting tool finds each stream from its sources and masks.** -/
theorem reset_inverts {G : Setting} [G.Chosen] {P : G.Program} {L : G.Layout} {J : G.Tools} (hl : P.Laid L) (hf : J.Fit P L)
    {a b : G.Stream} (h : L.src a = L.src b) : J.reset a (fun p => P.mask p b) = b :=
  hl.1 _ _ ((hf.src _ _).trans h) fun p k => hf.mask _ _ p k

namespace Small

/-- The program with one input whose mask is `π` of the stream. -/
@[reducible] def turned (π : Z ≃ Z) : G.Program :=
  { prog {0, 1, 2} Role.input.get none (fun _ => none) with mask := fun _ t => π t }

/-- No sources. -/
def lay : G.Layout := ⟨Unit, fun _ => (), ⟨fun x => x.2 (), fun a b e => Prod.ext rfl (funext fun _ => e)⟩⟩

theorem turned_plain (π : Z ≃ Z) : (turned π).Plain lay :=
  ⟨⟨⟨fun a b _ k => π.injective (k () trivial), fun _ m => ⟨π.symm (m ()), rfl, fun _ _ => π.apply_symm_apply _⟩⟩,
    fun _ _ _ _ _ _ => rfl, fun c => c.elim, fun _ h => absurd h (notMem_empty _), fun ι => ι.2.elim, nofun,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ ⟨_, _, k⟩ => by cases k⟩

theorem turned_shape (π : Z ≃ Z) : (turned π).Shape (profile fun _ => turned π) :=
  have s := shape (T := {0, 1, 2}) (ρ := .input) (a := none) (out := fun _ => none) (Subset.refl _) (fun _ => turned π) nofun
  { preparers := s.preparers, places := s.places, depth := s.depth, claims := s.claims, outputs := nofun, link := s.link,
    dealers := fun _ h => absurd h (notMem_empty _), sides := fun ι => ι.2.elim, wide := s.wide, narrow := s.narrow, rowed := s.rowed,
    lines := s.lines, blocks := s.blocks
    folds := fun c o W v σ => by
      have this (l : G.Line) : ((turned π).row c o W v l).prods = [] := by
        cases l with
        | claim n => exact n.elim
        | layer j i => exact i.elim0
        | place p => rcases c with _ | _ | r; exacts [rfl, rfl, r.elim]
        | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, Program.Linked], rfl, r.elim]
        | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow], rfl, r.elim]
      rw [if_neg (by simp [Program.Folds])]
      exact .inl (by simp [Program.entries, this]) }

/-- **The tools of the sampler may have to invert any permutation.** For each permutation `π` a plain program of the stated shape
has the mask `π`, and each fitting `reset` is the inverse of `π`. -/
theorem tools_invert (π : Z ≃ Z) : (turned π).Shape (profile fun _ => turned π) ∧ (turned π).Plain lay ∧
    ∀ J : G.Tools, J.Fit (turned π) lay → ∀ a m, J.reset a m = π.symm (m ()) :=
  ⟨turned_shape π, turned_plain π, fun _ h a m => π.eq_symm_apply.2 (h.mask a m () trivial)⟩

end Small
end SeedEngine.Witness
