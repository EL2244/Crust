import SeedEngine.Main
import SeedEngine.Witness.ProgramNarrowed
import SeedEngine.Witness.ProgramPlainOk
import SeedEngine.Witness.ProgramCoveredRules
import SeedEngine.Witness.ProgramLayouts
import SeedEngine.Witness.ProgramGroup
import SeedEngine.Witness.ProgramLiftedRules

/-! # Programs under the bound `2⁻¹²⁰`

The profiles of the other witnesses test three rings, of `2²⁵⁶`, `q¹¹` and `2²⁵⁶` residues, and meet all premises of `AtSize` at 256.
Programs on bits, residues and whole values meet them also with the first two rings alone. The program with a lifted bit needs the
third. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Setting Sizes

/-- The setting and the profile meet the premises of `AtSize` at 256, and its bound holds for each environment with at most `2¹²⁷`
calls of the hash, `2¹¹²` steps, `2¹²⁸` salts, `2⁸⁰` tests and `2⁶⁴` names. -/
def Close {G : Setting} [G.Chosen] (X : G.Profile) : Prop := G.Ok ∧ G.Sized 256 ∧ G.Rings 256 X.used ∧ ∃ M, X.Ok M ∧
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A → N.hashes ≤ 2 ^ 127 → N.steps ≤ 2 ^ 112 →
    N.salts ≤ 2 ^ 128 → N.tests ≤ 2 ^ 80 → N.names ≤ 2 ^ 64 → statDist ((real X).law A) ((ideal X M).law A) < 1 / 2 ^ 120

theorem close_of_rings {Z : Sizes} {n : Names} {X : (Z.setting n).Profile} (hw : X.width ≤ 256) (ok : ∃ M, X.Ok M) : Close X := by
  obtain ⟨M, ok⟩ := ok
  have sized : (Z.setting n).Sized 256 := ⟨residues_galoisField 2 256, ⟨(), ⟨rfl, residues_galoisField q 11⟩, fun _ => rfl⟩, rfl,
    (Z.setting_sizes n).2.2.2.1, (Z.setting_sizes n).2.2.2.2.1⟩
  have rings : (Z.setting n).Rings 256 X.used := ⟨.inl rfl, fun _ _ => ⟨large.residues_eq, fun _ _ => rfl⟩⟩
  refine ⟨Z.setting_ok n, sized, rings, M, ok, fun α A N hN a b c d e => atSize _ (Z.setting_ok n) _ M ok 256 sized rings α A N hN
    ⟨?_, e, d, c, hw.trans (by norm_num)⟩⟩
  change N.hashes + (2 + (Fintype.card (Fin Z.N) + 1) * parts 10) * N.steps ≤ _
  have := Z.few
  rw [Fintype.card_fin, show parts 10 = 55 from rfl]
  calc _ ≤ 2 ^ 127 + (2 + (255 + 1) * 55) * 2 ^ 112 := by gcongr
    _ ≤ _ := by norm_num

/-- The claim for a profile with three rings, and for its form with two. -/
def Both {G : Setting} [G.Chosen] (X : G.Profile) : Prop := Close X ∧ Close (narrow X)

theorem close_of_ok {Z : Sizes} {n : Names} {parse : n.Name → Option (Z.setting n).Request} {width : ℕ} (hw : width ≤ 256)
    (ok : ∃ M, (profile parse width).Ok M) (hp : ∀ p, n.sort p ≠ .word) (hc : ∀ c, n.claimSort c ≠ .word)
    (into : ∀ x y, parse x = some y → y.prog.into = Z.ways n) : Both (profile parse width) := by
  refine ⟨close_of_rings hw ok, close_of_rings hw ?_⟩
  obtain ⟨M, ok⟩ := ok
  have checks (x y) (e : parse x = some y) (s : Row4) (hs : s ≠ .word) : (narrowed y.prog).Checks s := by
    cases s
    exacts [⟨.two, by change (y.prog.into _ _).isSome; rw [into x y e]; rfl⟩,
      ⟨.odd (), by change (y.prog.into _ _).isSome; rw [into x y e]; rfl⟩,
      ⟨.odd (), by change (y.prog.into _ _).isSome; rw [into x y e]; rfl⟩, absurd rfl hs]
  exact narrow_ok ok fun x y e => ⟨fun p => checks x y e _ (hp p), fun c => checks x y e _ (hc c)⟩

variable (Z : Sizes)

/-- **Two plain programs under the bound.** -/
theorem Pair.plain_close : Both (profile (Pair.parse Z) (Z.N + 1)) := by
  refine close_of_ok (Nat.succ_le_succ Z.few) (Pair.plain_ok Z).2 (fun p => by cases p <;> nofun) nofun ?_
  rintro ⟨salt, _ | ⟨rid, g⟩⟩ y ⟨⟩ <;> rfl

/-- **Further programs under the bound:** a covered place, an exact sum, a tree in the order 0, a group along a basis, and no fold
among `3f + 1` or more holders. -/
theorem more_close : Both (profile (n := Covered.names Z.N) (Covered.parse Z) 255) ∧
    Both (profile (n := Exact.names Z.N) (Exact.parse Z) Z.N) ∧
    Both (profile (n := Exact.names Z.N) (Exact.parseTo Z (Exact.turned Z)) Z.N) ∧
    Both (profile (n := Group.names Z.N) (Group.parse Z) Z.N) ∧
    (3 * Z.f + 1 ≤ Z.N → Both (profile (n := Exact.names Z.N) (Exact.parseTo Z (Exact.flat Z)) Z.N)) := by
  have few : Z.N ≤ 256 := Z.few.trans (by norm_num)
  refine ⟨close_of_ok (by norm_num) (Covered.covered_ok Z).2 nofun nofun ?_, close_of_ok few (Exact.exact_ok Z).2 nofun nofun ?_,
    close_of_ok few (Exact.turned_ok Z).2 nofun nofun ?_, close_of_ok few (Group.group_ok Z).2 nofun nofun ?_,
    fun h => close_of_ok few (Exact.flat_ok Z h).2 nofun nofun ?_⟩ <;> rintro x y ⟨⟩ <;> rfl

/-- **The program with a lifted bit under the bound,** with values modulo 16 in the third ring. -/
theorem Lifted.lifted_close : Close (profile (n := Lifted.names Z.N) (Lifted.parse Z) Z.N) :=
  close_of_rings (Z.few.trans (by norm_num)) (Lifted.lifted_ok Z).2

end SeedEngine.Witness
