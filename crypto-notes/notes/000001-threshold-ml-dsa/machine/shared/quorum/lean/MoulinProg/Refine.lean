import MoulinProg.SStep
import MoulinProg.SClose
import MoulinProg.SFirst
import MoulinProg.SStart
import MoulinProg.OBegin
import MoulinProg.OPhase
import MoulinProg.OFree
import MoulinProg.Hear
import MoulinProg.Static
/-! The programs refine the specification. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical

theorem bndOf {l : Bytes} (hl : IsBytes l) : Bnd l.toArray 256 := Bnd.toArray (by decide) hl
theorem zeros_eq (n : Nat) : Lang.zeros n = (List.replicate n 0).toArray := by simp [Lang.zeros]
attribute [local irreducible] JCode.entry in
theorem refines : Moulin.Refines JCode.entry (room eng) (Rep eng) where
  make O coins h := by
    have g := make_gives O coins.toArray h
    rw [show j_makee = JCode.entry .make by unfold JCode.entry; rfl] at g
    exact Proc.Gives.marks (ins := [[], [], [], [], [], coins]) (entry_fits ..) g
  start W h O o T d d' i e seed hedge ek ek' file x a b inp coins hi hs hh he h1 h2 hf hg bi bc := by
    have g := start_gives O W h o T d d' i e seed hedge ek ek' file x a b inp coins hi hs hh he h1 h2 hf hg bi bc
    have k : startOf e = JCode.entry e := by
      cases e <;> first | (unfold JCode.entry; rfl) | exact absurd hg (by simp [Moulin.given])
    rw [k, zeros_eq, zeros_eq] at g
    exact Proc.Gives.marks (ins := [.replicate a 0, .replicate b 0, inp, ek i ++ x.1, secretOf (Kem.keyGen seed).2 hedge ++ x.2, coins])
      (entry_fits ..) g
  call W h O o T e he inp msg s bi bm := by
    have m : ∀ {Q : Events → Prop}, (JCode.entry e).Gives O [s.1.toArray, s.2.toArray, inp.toArray, msg.toArray, #[], #[]] Q →
        Q (marks O (JCode.entry e) [s.1, s.2, inp, msg, [], []]) := fun g => Proc.Gives.marks (ins := [s.1, s.2, inp, msg, [], []]) (entry_fits ..) g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    refine ⟨fun r => m ?_, fun P r => m ?_⟩
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold JCode.entry
      · exact j_firste.none O o W _ _ _ _ _ _ _ r
      · exact j_stepe.none O o W _ _ _ _ _ _ _ r
      · exact j_begin.none O o W _ _ _ _ _ _ _ r
      · exact j_phase.none O o W _ _ _ _ _ _ _ r
      · exact j_closee.none O o W _ _ _ _ _ _ _ r
      · exact j_handede.none O o W _ _ _ _ _ _ _ r
      · exact j_free.none O o W _ _ _ _ _ _ _ r
      · exact j_assist.none O o W _ _ _ _ _ _ _ r
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold JCode.entry
      · exact j_firste.some O T W _ P _ _ _ _ _ _ r (bndOf bi) (bndOf bm)
      · exact j_stepe.some O T W _ P _ _ _ _ _ _ r (bndOf bi) (bndOf bm)
      · exact j_begin.some O T W _ P _ _ _ _ _ _ r (bndOf bi) (bndOf bm)
      · exact j_phase.some O T W _ P _ _ _ _ _ _ r (bndOf bi) (bndOf bm)
      · exact j_closee.some O T W _ P _ _ _ _ _ _ r (bndOf bi) (bndOf bm)
      · exact j_handede.some O T W _ P _ _ _ _ _ _ r (bndOf bi) (bndOf bm)
      · exact j_free.some O T W _ P _ _ _ _ _ _ r (bndOf bi) (bndOf bm)
      · exact j_assist.some O T W _ P _ _ _ _ _ _ r (bndOf bi) (bndOf bm)
  hear W O o h T d i x inp hi hx hn bi := by
    have g := hear_gives O W o h T d i x inp hi hx hn bi
    rw [show j_hear = JCode.entry .hear by unfold JCode.entry; rfl] at g
    exact Proc.Gives.marks (ins := [[], [], inp, filePub W (d, i) x, fileSec W (d, i) x, []]) (entry_fits ..) g
  checked e := ⟨entry_checked e, entry_bare e, entry_pub e⟩
  cost := entry_cost
end Threshold.JPf
