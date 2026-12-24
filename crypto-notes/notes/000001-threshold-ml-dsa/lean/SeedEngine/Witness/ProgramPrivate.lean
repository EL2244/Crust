import SeedEngine.Main
import SeedEngine.Witness.ProgramAtSize

/-! # The engine hides a private value at the sizes in use

A sealed plain program that reads a private input bit in a kept product. -/
noncomputable section
namespace SeedEngine.Witness.Pair
open Finset Function Classical Common Setting Proof.Plain Sizes
variable (Z : Sizes)

/-- The input of holder 0, and the kept product. -/
def thirdRole : (p : Place) → (G Z).Role (Z.kind (sort p))
  | .bit => .input 0 fun o _ => o.priv
  | .gate => .kept univ ⟨[(held .bit (some 0), drawn Z.bit (·.r))], []⟩
  | _ => .idle

/-- A private input bit of holder 0, and a kept product of it with a drawn bit. The product is an output with no address. -/
def third : (G Z).Program :=
  { Z.empty (names Z) with
    round := fun | .bit => 1 | .gate => 2 | _ => 0
    role := thirdRole Z
    mask := fun p t => t.2 p
    depth := 2
    out := fun | .bit, false => some ⟨held .gate none, none, ∅⟩ | _, _ => none }

/-- Each input names this program. -/
def parseThird : (names Z).Name → Option (G Z).Request := fun x => some ⟨third Z, x.1, fun _ b => (0, b)⟩

variable {Z}
theorem third_framed : Framed (third Z) := ⟨rfl, rfl, rfl, fun h => absurd h not_nonempty_empty, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem third_shape (width : ℕ) : (third Z).Shape (profile (parseThird Z) width) := by
  have hF := third_framed (Z := Z)
  refine hF.shape _ _ card_names ⟨?_, ?_⟩ (fun _ => .inl rfl) (fun p => ⟨?_, ?_⟩) one_le_two ?_ ?_
    (fun h => absurd h not_nonempty_empty) (fun j hj => absurd hj (notMem_empty j)) fun _ => placed_public _ _ _
  · rintro p S φ - (h | ⟨how, h⟩) <;> cases p <;> cases h <;> simp
  · rintro c j φ - ⟨⟩
  · cases p
    case gate =>
      refine ⟨one_le_two, hF.panel _, ⟨fun t ht => ?_, nofun⟩, hF.checks _⟩
      cases List.mem_singleton.1 ht
      exact ⟨placed_held _ _ _ _ _, ⟨nofun, nofun⟩, rfl⟩
    case bit => exact ⟨le_rfl, mem_univ _⟩
    all_goals rfl
  · cases p <;> exact Nat.le_of_ble_eq_true rfl
  · rintro c j φ ⟨⟩
  · rintro (_ | _ | _ | _) (_ | _) u ⟨⟩
    exact ⟨placed_held _ _ _ _ _, nofun⟩

theorem third_plain : (third Z).Plain (layout (third Z)) := by
  refine ⟨⟨laid rfl, fun p => ?_, ?_, fun j hj => absurd hj (notMem_empty j),
    fun _ => Program.Built.public' (P := third Z) (k := Z.res) (0 : Fin 1) 0, ?_, fun j _ _ _ => rfl,
    fun j _ _ _ => rfl⟩, ?_⟩
  · cases p
    case bit => exact fun x y t t' h => rfl
    case gate =>
      refine ⟨fun t ht => ?_, nofun⟩
      cases List.mem_singleton.1 ht
      exact ⟨built_input rfl rfl (.bit) (by decide : 1 < 2) rfl, built_drawn _ _, rfl⟩
    all_goals trivial
  · rintro c j φ ⟨⟩
  · rintro (_ | _ | _ | _) (_ | _) u ⟨⟩
    exact ⟨built_kept rfl rfl .gate trivial rfl, Z.bit_exact⟩
  · rintro p ⟨S, φ, h⟩
    cases p <;> cases h

theorem third_good (width : ℕ) : (third Z).Good (matching (third Z)) (profile (parseThird Z) width) :=
  let ⟨a, b, c, d, e⟩ := plainRules _ _ _ _ (gap (third Z)) (third_shape width) third_plain
  ⟨third_shape width, third_framed.separates, fun _ _ _ _ _ _ _ k => (by cases k), a, b, c, d, e, fun h => absurd h not_nonempty_empty⟩

theorem untagged (s o u) (k : (third Z).out s o = some u) : ¬ u.tag.isSome := by
  revert k
  rcases s with _ | _ | _ | _ <;> rcases o with _ | _ <;> rintro ⟨⟩
  nofun

/-- **The premises can be met.** If holder 0 lies outside `C⁺`, the choice of the values 0 and 1 is fair. An environment that reads
no result and keeps to the caps tells the two runs apart with advantage under `2⁻¹¹⁹`. -/
theorem choice_hidden (h0 : 0 ∉ Z.plus.1) :
    (∀ x, Choice.Fair (G := G Z) ⟨0, x, fun b => (b.toNat : ZMod 2)⟩ (profile (parseThird Z) (Z.N + 1))) ∧
    ∀ (α : Type) (A : (G Z).Testing α) (N : Counts), (∀ b, N.Bound (A.via (taking (profile (parseThird Z) (Z.N + 1)) b))) →
      N.Capped (profile (parseThird Z) (Z.N + 1)) → A.Calls (fun | .inl (.result ..) => true | _ => false) 0 →
      statDist ((real (profile (parseThird Z) (Z.N + 1))).law (A.via (taking (profile (parseThird Z) (Z.N + 1)) false)))
        ((real (profile (parseThird Z) (Z.N + 1))).law (A.via (taking (profile (parseThird Z) (Z.N + 1)) true))) < 1 / 2 ^ 119 := by
  refine ⟨fun x => ⟨h0, fun y k => ?_⟩, fun α A N hN cap no => ?_⟩
  · cases k
    refine ⟨fun p => by cases p <;> trivial, trivial, trivial, fun t x p => ⟨fun v k => ?_, fun e y => ?_⟩⟩
    · cases p <;> cases k
    · cases p <;> rfl
  · have ok : (profile (parseThird Z) (Z.N + 1)).Ok matching := by
      refine profile_ok _ _ _ (by have := Z.many; have := Z.one; omega) ?_
      rintro x y ⟨⟩
      exact ⟨third_good _, (card_fields (S := G Z) _ 0 fun _ _ => rfl).trans_eq (congrArg (· + 1) (Fintype.card_fin _))⟩
    obtain ⟨g, sized, rings, -⟩ := close_of_rings (Nat.succ_le_succ Z.few) ⟨_, ok⟩
    refine hidesAtSize _ g _ matching ok 256 (.inl sized) rings α A N hN cap
      (.inr ⟨no.of_le fun c k => by rcases c with c | c | c <;> first | exact k | (cases c <;> exact k), ?_, .inr ?_⟩)
    · rintro x y ⟨⟩ _ _ _ _ _ _ _ _ _ _ _ _
      exact ⟨fun _ => rfl, fun s o u k t => absurd t (untagged s o u k)⟩
    · rintro x y ⟨⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      exact ⟨fun _ => rfl, fun s o u k t => absurd t (untagged s o u k)⟩

end SeedEngine.Witness.Pair
