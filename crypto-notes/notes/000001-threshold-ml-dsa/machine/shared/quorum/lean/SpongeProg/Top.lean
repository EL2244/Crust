import SpongeProg.Start
import SpongeProg.First
import SpongeProg.Idle
import SpongeProg.Static
import SpongeProg.Wiped
/-! The programs in which ML-KEM asks oracles refine the specification. -/
namespace Threshold.Moulin.Ora
open Lang JPf.Ora
open JPf (eng room bndOf zeros_eq)
open JCode.Ora (entry_fits entry_fine)
open KCode.Ora (asking)

attribute [local irreducible] JCode.Ora.entry in
theorem refines_code [Kit] : Refines JCode.Ora.entry (room eng) (Rep eng) where
  make O coins hN h := by
    have g := make_gives O hN coins.toArray h
    rw [show JCode.Ora.j_makee = JCode.Ora.entry .make by unfold JCode.Ora.entry; rfl] at g
    exact Proc.Gives.marks (ins := [[], [], [], [], [], coins]) (entry_fits ..) g
  start W h O o T hN d d' i e seed hedge ek ek' file x a b inp coins hi hs hh he h1 h2 hf hg bi bc := by
    have g := start_gives O W h o T hN d d' i e seed hedge ek ek' file x a b inp coins hi hs hh he h1 h2 hf hg bi bc
    have k : startOf e = JCode.Ora.entry e := by
      cases e <;> first | (unfold JCode.Ora.entry; rfl) | exact absurd hg (by simp [given])
    rw [k, zeros_eq, zeros_eq] at g
    exact Proc.Gives.marks (ins := [.replicate a 0, .replicate b 0, inp, ek i ++ x.1, secretOf (keyGen seed).2 hedge ++ x.2, coins])
      (entry_fits ..) g
  call W h O o T hN e he inp msg s bi bm := by
    rcases List.mem_cons.1 he with rfl | he
    · have m : ∀ {Q : Events → Prop}, JCode.Ora.j_firste.Gives O [s.1.toArray, s.2.toArray, inp.toArray, msg.toArray, #[], #[]] Q →
          Q (marks O (JCode.Ora.entry .first) [s.1, s.2, inp, msg, [], []]) := fun g =>
        Proc.Gives.marks (ins := [s.1, s.2, inp, msg, [], []]) (entry_fits ..) (by unfold JCode.Ora.entry; exact g)
      exact ⟨fun r => m (j_firste.none O o W _ _ _ _ _ _ _ r), fun P r => m (j_firste.some O T hN W _ P _ _ _ _ _ _ r (bndOf bi) (bndOf bm))⟩
    · rw [show JCode.Ora.entry e = JCode.entry e by cases e <;> first | exact absurd he (by decide) | (unfold JCode.Ora.entry; rfl)]
      exact later_call O h T he inp msg s bi bm
  hear := by
    rw [show JCode.Ora.entry .hear = JCode.entry .hear by unfold JCode.Ora.entry; rfl]
    exact JPf.refines.hear
  checked e := by
    have k := entry_fine e
    simp only [JCode.Ora.fine, Bool.and_eq_true, Bool.not_eq_true'] at k
    exact ⟨k.1.1.1, k.1.1.2, k.1.2⟩
  cost e := by
    have k := entry_fine e
    simp only [JCode.Ora.fine, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at k
    exact k.2.imp fun _ a => a.symm
/-- **The programs refine the specification over each oracle of ML-KEM, and the stores are wiped.** -/
theorem refines_wiped (k : Kit) : ∃ Rep, Refines (fun e => asking (JCode.entry e)) fits Rep ∧
    ∀ W U o P s, Rep W U o P s → Wiped s ∧ Staged U P s :=
  ⟨_, by rw [funext JCode.Ora.asking_entry, ← room_eq]; exact refines_code, fun _ _ _ _ _ h => ⟨JPf.Ora.wiped_of h, JPf.Ora.staged_of h⟩⟩
theorem refines (k : Kit) : ∃ Rep, Refines (fun e => asking (JCode.entry e)) fits Rep := (refines_wiped k).imp fun _ h => h.1
end Threshold.Moulin.Ora
