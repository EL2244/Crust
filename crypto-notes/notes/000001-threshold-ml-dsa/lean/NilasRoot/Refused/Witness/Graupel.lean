import NilasRoot.Refused.Proof.Born
import Graupel.Heeded.Witness.Won
/-! # Under Graupel a refused command voids the first root, and not the root whose key counts from its birth -/
noncomputable section
namespace NilasRoot.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof Proof Graupel

/-- Beside `T - 1` corrupt members, one refused command to an honest member and then a forgery with unbounded time has chance 0
against the root of `NilasRoot.UnderGraupel` and chance 1 against this one. -/
def GraupelWon : Prop := ∀ E (F : Graupel.Primitives E) T N (C : Finset Graupel.Party) i msg, #C + 1 = T → i ∉ C →
  (∀ j ∈ insert i C, j.val < N) → let M := Graupel.model F T N; let A := Graupel.Heeded.spoiler F T N i msg
  (Root.scheme graupelHash M C id 4).forge (outOfScheme graupelHash M C id 4 A) = 0 ∧
  (Root.born graupelHash M C id 4).forge (outOfScheme graupelHash M.bearing C id 4 A) = 1
theorem graupelWon : GraupelWon := by
  intro E F T N C i msg most hi inside M A
  have w := (Heeded.won E F T N C i msg most hi inside).2.1 .opened
  have a := Proof.attained graupelOracles types (scheme F T N) graupelHash
  refine ⟨le_antisymm ?_ ENNReal.toReal_nonneg, le_antisymm (Env.pr_le_one ..) ?_⟩
  · have h := (Threshold.hierarchy _ _ _ _ M (.random Oracle.dist) C A ⟨fun _ _ _ _ => pure 0, Eq⟩ fun _ _ h => h).2.2 4
    exact (a M C id 4 A).2.trans_le ((h.1.trans h.2.1).trans_eq w.1)
  refine w.2.ge.trans (le_of_le_of_eq ?_ ((a M.bearing C id 4 A).2.trans (adv_bearing ..)).symm)
  have quiet : Leaves (fun r => ∀ j run q, ¬ r.2.log.Started j run (.sign q)) (M.play C A) := by
    refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun d _ => ?_
    refine Leaves.bind (P := fun r => ∀ j run q, ¬ r.2.log.Started j run (.sign q)) ?_ fun r h => ?_
    · refine leaves_ite (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) ?_) fun j run q ⟨o, n, m⟩ => by simp at m
      rintro ⟨⟨y, t⟩, z⟩ - j run q ⟨o, n, m⟩
      simp [Log.add] at m
    · exact fun _ _ _ _ => h
  refine adv_le_on (O := graupelOracles) (M := M) (win := (goal F T N .opened).heeded Output.refused)
    (quiet.and (Heeded.static_play A)) ?_ (fun f g => forged_eq (O := graupelOracles) M 4
      (Unsigned F T N .opened) f { g with log := g.log.heeded Output.refused }) (forged_eq (O := graupelOracles) M.bearing 4 _) _
  rintro f g ⟨q, s, k⟩ ⟨p, n⟩
  refine ⟨protects_bearing.2 (born_heeded ▸ p.1), new_bearing.2 fun h l ⟨r, _, e, _⟩ => ?_⟩
  obtain rfl : h = f.origin := by
    cases l with
    | first => rfl
    | next _ _ _ u => obtain ⟨_, -, _, _, -, _, _, _, m, u⟩ := u; exact absurd u (k _ _ _ _ _ m _)
  have fit : M.Fit g.log f.origin := fit_heeded ▸ p.2 _ .first
  exact not_le.2 fit (e.trans (card_le_card (monotone_filter_right _ fun c _ o =>
    o.resolve_left fun ⟨j, _, run, st⟩ => q j run r st)))
end NilasRoot.Refused
