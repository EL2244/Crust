import SeedEngine.Statement.Rules
/-! # A program that leaves out the ring of a modulus -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting

variable {E : Setting}
/-- The leaf is no part of a sum for the modulus. -/
def spares (m : E.Mod) : E.Leaf → Prop
  | .num .. => True
  | .nu t _ | .quot t _ => t.1 ≠ m
/-- The program with no row, no fold, no sum and no test in the ring of the modulus. -/
@[reducible] def without (P : E.Program) (m : E.Mod) : E.Program :=
  { P with
    into := fun s c => if c = .odd m then none else P.into s c
    blocks := fun c => if c = .odd m then [] else P.blocks c
    under := fun j n => P.under j n ∧ n ≠ m
    leafAt := fun j x => (P.leafAt j x).filter fun l => spares m l
    rings := some (univ.erase (.odd m)) }

variable [E.Chosen] {P : E.Program} {m : E.Mod} {X : E.Profile}
theorem uses_without (j l) : (without P m).Uses j l ↔ P.Uses j l ∧ spares m l := by
  cases l <;> simp [Program.Uses, spares]
theorem place_without (c o W v p) : ((without P m).row c o W v (.place p)).prods.length ≤ (P.row c o W v (.place p)).prods.length ∧
    (c = .odd m → ((without P m).row c o W v (.place p)).prods = []) := by
  by_cases e : c = .odd m
  · have : ((without P m).row c o W v (.place p)).prods = [] := by
      simp only [Program.row, if_pos e]
      split <;> first | rfl | contradiction
    exact ⟨this ▸ Nat.zero_le _, fun _ => this⟩
  · refine ⟨le_of_eq ?_, fun h => absurd h e⟩
    simp only [Program.row, if_neg e]
    rfl
theorem entries_without (claims : ∀ c, P.claim c = none) (o W v s) : (without P m).entries (.odd m) o W v s = [] := by
  refine List.flatMap_eq_nil_iff.2 fun l _ => ?_
  have : ((without P m).row (.odd m) o W v l).prods = [] := by
    cases l with
    | place p => exact (place_without _ o W v p).2 rfl
    | claim n => simp only [Program.row, claims]
    | _ => rfl
  rw [this]
  rfl
/-- **The rules on sizes and layouts stay,** if no place is checked in this ring and no tie of the modulus is in use. -/
theorem shape_without (h : P.Shape X) (used : X.used = univ) (alone : P.joins = fun _ _ => none) (claims : ∀ c, P.claim c = none)
    (checks : ∀ p, P.Checked p → ∃ c ≠ .odd m, (P.into (E.sort p) c).isSome)
    (zero : ∀ j ∈ P.dealers, ∀ l ∈ P.numbers j, ∀ ι e, ι.1 = m → P.factor j l ι e = 0)
    (sides : ∀ ι, ι.1 = m → ∀ o h e, P.wire (P.side ι) o h e = 0)
    (folds : ∀ c ≠ .odd m, ∀ o W v s,
      if P.Folds c then ∀ i ≤ ((without P m).entries c o W v s).length, ∃! n, n < (P.blocks c).prod ∧ P.layout c s n = some i
      else 3 * E.f + 1 ≤ #P.preparers) : (without P m).Shape X where
  preparers := h.preparers
  places p := by
    refine ⟨?_, (h.places p).2⟩
    have f := (h.places p).1
    have k (c : P.Checked p) : (without P m).Checks (E.sort p) := let ⟨c, ne, s⟩ := checks p c; ⟨c, by simpa [ne] using s⟩
    unfold Program.Fitted at f ⊢
    dsimp only at f ⊢
    split <;> rename_i e <;> rw [e] at f
    · exact f
    · exact f
    · exact f
    · exact ⟨f.1, f.2.1, f.2.2.1, k (.inl ⟨_, _, e⟩)⟩
    · exact ⟨f.1, f.2.1, f.2.2.1, k (.inr ⟨_, _, _, e⟩)⟩
    · exact f
    · exact f
  depth := h.depth
  claims c j φ e := nomatch (claims c).symm.trans e
  outputs := h.outputs
  link l := ⟨(h.link l).1, (h.link l).2.1, (h.link l).2.2.1, fun _ => used ▸ mem_univ _⟩
  dealers j hj := by
    obtain ⟨a, b, c, d, e, f⟩ := h.dealers j hj
    have g (x l) : (without P m).leafAt j x = some l ↔ P.leafAt j x = some l ∧ spares m l := by
      simp [Option.filter_eq_some_iff]
    refine ⟨a, b, c, d, fun x l k => (uses_without j l).2 ⟨e x l ((g x l).1 k).1, ((g x l).1 k).2⟩, fun l k => ?_⟩
    obtain ⟨u, s⟩ := (uses_without j l).1 k
    obtain ⟨x, hx, one⟩ := f l u
    exact ⟨x, ⟨hx.1, (g x l).2 ⟨hx.2, s⟩⟩, fun y hy => one y ⟨hy.1, ((g y l).1 hy.2).1⟩⟩
  sides := h.sides
  wide := h.wide
  narrow := h.narrow
  rowed s c k := by
    by_cases e : c = .odd m
    · exact absurd k (by simp [e])
    · exact h.rowed s c (by simpa [e] using k)
  lines := h.lines
  blocks c := by
    by_cases e : c = .odd m
    · simp [e, Program.Folds]
    · simpa [e, Program.Folds] using h.blocks c
  folds c o W v s := by
    by_cases e : c = .odd m
    · subst e
      exact (if_neg fun f => f (if_pos rfl)).mpr (.inl (entries_without claims o W v s))
    · have b : (without P m).blocks c = P.blocks c := if_neg e
      have k := folds c e o W v s
      by_cases f : P.Folds c
      · refine (if_pos (show (without P m).Folds c from fun g => f (b ▸ g))).mpr ?_
        rw [b, Program.products_alone (P := without P m) alone]
        exact (if_pos f).mp k
      · exact (if_neg fun g : (without P m).Folds c => f fun n => g (b.trans n)).mpr (.inr ((if_neg f).mp k))
  packs := h.packs
  late := h.late
  rings R e := by
    cases e
    refine ⟨⟨.two, by simp⟩, by rw [used]; exact subset_univ _, fun c t => mem_erase.2 ⟨?_, mem_univ _⟩⟩
    rintro rfl
    obtain ⟨s, k⟩ | k | ⟨-, k | ⟨n, k, j, hj⟩⟩ := t
    · simp at k
    · exact k (if_pos rfl)
    · cases k
    · cases k
      simp [Program.dealing] at hj
  fair := h.fair
  short := h.short
  factors j hj l hl ι e k := by
    by_cases c : ι.1 = m
    exacts [zero j hj l hl ι e c, h.factors j hj l hl ι e fun u => k ⟨u, c⟩]
  unused l ι k := by
    by_cases c : ι.1 = m
    · exact sides ι c
    · refine h.unused l ι (eq_empty_of_forall_notMem fun j hj => notMem_empty j (k ▸ ?_))
      simp only [Program.dealing, mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2, c⟩
  joins := Program.joins_alone alone
end ExactSeeds.Joined.Specified.Witness
