import Graupel.Tamper.Refused.Statement
import Common.Threshold.Refused.Proof.Staged
/-! # The games after a change follow the swap -/
noncomputable section
namespace Graupel.Tamper.Refused.Deaf
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem blocks_voided (w : Log (scheme F T N)) : blocks F T N w.voided = blocks F T N w :=
  sum_voided w _ fun _ _ x _ _ => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem attempts_voided (w : Log (scheme F T N)) : attempts F T N w.voided = attempts F T N w := by
  ext τ; simp only [attempts, Set.mem_ofPred_eq, Proof.sign_voided]
theorem deaf : (model F T N).Deaf where
  step i run x := by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  allows w i run x := and_congr (by rw [← blocks_voided F T N (w.add _)]; rfl) (by rw [← attempts_voided F T N (w.add _)]; rfl)
  corruptible _ _ := Iff.rfl
abbrev inner (s : Bool × Keys × Config (scheme F T N)) : Bool × Keys × Config (scheme F T N) := (s.1, s.2.1, void s.2.2)
theorem step (i run x s) : answer F T N C (.inl (.step i run (voided x))) (inner F T N s) =
    (fun r => (r.1, inner F T N r.2)) <$> answer F T N C (.inl (.step i run x)) s := by
  simp only [answer, Move.isOracle, Bool.false_eq_true, or_false]
  split_ifs
  · rw [step_void (deaf F T N), ← comp_map, ← comp_map]; rfl
  · rfl
theorem follows : Follows (swapBeside voidMove) (answer F T N C) (inner F T N) := fun x s => by
  rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | d
  · refine (serve_call ..).trans ?_
    simp only [answer, Move.isOracle, or_true, if_true]
    rw [oracle_void (deaf F T N), ← comp_map, ← comp_map]; rfl
  · exact (serve_call ..).trans (step F T N C i run x s)
  · refine (serve_call ..).trans ?_
    simp only [answer, Move.isOracle, Bool.false_eq_true, or_false]
    split_ifs
    · rw [corrupt_void (deaf F T N), ← comp_map, ← comp_map]; rfl
    · rfl
  · exact x.elim
  · refine (serve_call ..).trans ?_
    simp only [answer]
    split_ifs <;> rfl
variable (test : Release.Test E)
abbrev noted (s : (Bool × Keys × Config (scheme F T N)) × List Graupel.Release.Entry) :
  (Bool × Keys × Config (scheme F T N)) × List Graupel.Release.Entry := (inner F T N s.1, s.2)
theorem entries_step (κ g i run x r) : Release.entries F T N test κ (void g) (.step i run (voided x)) r =
    Release.entries F T N test κ g (.step i run x) r := by
  rcases x with (_ | _ | _ | _ | _) | x
  case inr => rfl
  all_goals rfl
theorem followsAt : Follows (swapBeside voidMove) (Release.answer F T N C test) (noted F T N) := fun x s => by
  have u := follows F T N C x s.1
  rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | d
  case inl.ideal => exact x.elim
  case inl.step =>
    refine (serve_call ..).trans ?_
    simp only [Release.answer]
    rw [step, ← comp_map, ← comp_map]
    exact congrArg (· <$> _) (funext fun r => congrArg (fun l => (r.1, inner F T N r.2, l ++ s.2)) (entries_step ..))
  all_goals
    refine (serve_call ..).trans ?_
    simp only [Release.answer]
    rw [(serve_call ..).symm.trans u, ← comp_map, ← comp_map]
    rfl
theorem finished_voided (w : Log (scheme F T N)) : Finished F T N w.voided = Finished F T N w := by
  funext y c r; simp only [Finished, Proof.sign_voided, Proof.noted_voided]
  exact propext (and_congr_right' (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_right' (and_congr inr_voided inr_voided))))
theorem released_voided (l) (w : Log (scheme F T N)) :
    Graupel.Release.Released F T N l w.voided = Graupel.Release.Released F T N l w := by
  funext y z c r; simp only [Graupel.Release.Released, finished_voided, Proof.sign_voided]
theorem unsigned_voided {m w f} (h : Unsigned F T N m w f) : Unsigned F T N m w.voided f := by
  cases m
  · intro y; rw [Proof.released_voided]; exact Proof.new_voided (h y)
  · intro y; rw [finished_voided]; exact Proof.new_voided (h y)
theorem marks {c : Move (scheme F T N) ⊕ Change → Bool} (h : ∀ i r x, c (.inl (.step i r (voided x))) = c (.inl (.step i r x))) (x) :
    Law.Calls (R := Named (Moves F T N) Change) c (swapBeside voidMove x) (c x).toNat := by
  rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | d
  case inl.step => exact ⟨(congrArg Bool.toNat (h ..)).le, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem passes (x) (h : isOracle F T N x) : swapBeside (R' := fun _ => Unit) voidMove x = call x := by
  rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | d
  case inl.step => cases h
  all_goals rfl
end Graupel.Tamper.Refused.Deaf
