import Sylvanite.Spec.Suite
import Sylvanite.Witness.MoreFinal
import Sylvanite.Witness.ClientLost
import Sylvanite.Spec.Final.Claims
/-!
Uniqueness, the batch game and UNLINK, with a random oracle and no hypothesis. The plain suite loses
all three, and so do clients that ignore the check value. In the verifiable suites a server that makes
one of `s.guesses` guesses wins uniqueness and the batch game with at least `1 - 2^-70` times the inverse
of that number; the same figure says nothing for UNLINK, where a blind guess wins with 1/2.
-/
open ENNReal
namespace Sylvanite.Witness
open Final Final.Scheme Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec} {Good : P.PkWit → Prop}
  {β : Bridge Final.Bytes Block (C.seeding N).Q (C.seeding N).R}

theorem completes_rom (F : Facts W Good) (hs : Small W β) {α δ}
    (A : Alive (C.seeding N) W (8 * unit76) α δ) (fin) : Completes W Good β fin Rom (1 - 1 / 2 ^ 70) := by
  intro d i hd t x₀ x₁ xss hx
  have n : ∀ k : ℕ, k ≤ 8 → (k : ℝ≥0∞) * (8 * unit76) ≤ 1 / 2 ^ 70 := fun k hk => by
    rw [← mul_assoc]; exact_mod_cast units_le (n := k * 8) (k := 70) (by omega)
  have h := fun xss => shift_fails F hs A t (fin := fin) hd x₀ xss [x₀, x₁]
    (ok := fun sk => every [distinct t x₀ d i sk, distinct t x₁ d i sk]) fun _ _ => by
      rw [lift_every]; exact failsAt_every _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  exacts [ge_of_fails ((h [x₁]).trans (n _ (by simp))), ge_of_fails ((h [x₁, x₀]).trans (n _ (by simp)))]

theorem ShiftLinks.of_eq {fin M p p'} (h : ShiftLinks W Good β fin M p) (e : p' = p) :
    ShiftLinks W Good β fin M p' := e ▸ h

theorem MoveLinks.of_eq {fin M i j p p'} (h : MoveLinks W Good β fin M i j p) (e : p' = p) :
    MoveLinks W Good β fin M i j p' := e ▸ h

end Sylvanite.Witness

namespace Sylvanite.Suites
open Witness Final
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.links (s : SuiteId) : ShiftLinks s.codec s.priv.Good s.bridge s.suite.finalize Rom
    ((s.guesses : ℝ≥0∞)⁻¹ * (1 - 1 / 2 ^ 70)) :=
  have ⟨_, _, _, _, h, e⟩ := s.covers
  e ▸ (links_root s.facts s.small_clientsuites Model.lifts_rom (completes_rom s.facts s.small_clientsuites s.alive _) _ s.l_gt_one h).1

protected theorem _root_.Sylvanite.SuiteId.links_noCheck (s : SuiteId) : ShiftLinks s.codec s.priv.Good s.bridge finalizeNoCheck Rom (1 - 1 / 2 ^ 70) :=
  (links_noCheck s.facts s.small_clientsuites Model.lifts_rom (completes_rom s.facts s.small_clientsuites s.alive _) ⟨0, s.C.hmain⟩ s.l_gt_one).1

/-- Positions inside a batch. -/
theorem B192_moves (j) (hj : j ≠ ⟨0, consts_B192.hmain⟩) : MoveLinks SuiteId.B192.codec Privacy.cB192.Good SuiteId.B192.bridge suite_B192.finalize Rom ⟨0, consts_B192.hmain⟩ j
    (((Nat.choose 225 7 : ℕ) : ℝ≥0∞)⁻¹ * (1 - 1 / 2 ^ 70)) :=
  ((links_root SuiteId.B192.facts SuiteId.B192.small_clientsuites Model.lifts_rom (completes_rom SuiteId.B192.facts SuiteId.B192.small_clientsuites SuiteId.B192.alive _) ⟨0, consts_B192.hmain⟩ l_gt_one B192_covers).2 j hj).of_eq (by rw [card_seven])

theorem B192_moves_noCheck (i j) (hj : j ≠ i) :
    MoveLinks SuiteId.B192.codec Privacy.cB192.Good SuiteId.B192.bridge finalizeNoCheck Rom i j (1 - 1 / 2 ^ 70) :=
  (links_noCheck SuiteId.B192.facts SuiteId.B192.small_clientsuites Model.lifts_rom (completes_rom SuiteId.B192.facts SuiteId.B192.small_clientsuites SuiteId.B192.alive _) i l_gt_one).2 j hj

end Sylvanite.Suites
