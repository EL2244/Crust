import Refine.SeedEngine.Statement.Capped
import Refine.SeedEngine.Base
import Refine.SeedEngine.Proof.Program.Parts
/-! # The cap on rounds, and a string from dealer to holder -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Batch Classical
open seed_engine.program hiding Ring Unit

theorem settle_cap (c : Program) (h : (Build.settle c).refused = false) : rounds (Build.settle c).plan < 65535 := by
  have a := ((Build.need_refused ..).1 h).2.1
  have b : Build.roundsOf c < 65535 := by omega
  show (Build.vec _).val.length < 65535
  rw [Build.vec_val (by simp; omega)]
  simpa using b
theorem cutRounds_same (c : Program) : (Spread.cutRounds c).refused = c.refused ∧ (Spread.cutRounds c).plan.rounds = c.plan.rounds := by
  unfold Spread.cutRounds
  split
  · generalize List.range' 1 c.plan.weighed.val = l
    induction l generalizing c with
    | nil => exact ⟨rfl, rfl⟩
    | cons r l ih =>
      have e : (Spread.cutRound c r).refused = c.refused ∧ (Spread.cutRound c r).plan.rounds = c.plan.rounds ∧
          (Spread.cutRound c r).hides = c.hides := by unfold Spread.cutRound; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
      have := ih (Spread.cutRound c r) (e.2.2 ▸ ‹_›)
      exact ⟨this.1.trans e.1, this.2.trans e.2.1⟩
  · exact ⟨rfl, rfl⟩

theorem capped : Capped := fun c => by
  refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · unfold Build.finish at hP
    split at hP
    · rename_i h; cases hP; exact settle_cap _ h.2.2.1
    · cases hP
  · unfold Spread.finish at hP
    split at hP
    · rename_i h
      cases hP
      have a := ((Build.need_refused ..).1 h.2.2.1).1
      unfold Spread.closed at *
      generalize Spread.checked _ = d at *
      exact (congrArg (·.val.length) (cutRounds_same _).2).trans_lt (settle_cap d ((cutRounds_same _).1 ▸ a))
    · cases hP
  · unfold Full.finish at hP
    split at hP
    · rename_i h
      cases hP
      have h5 := h.2.2.2.2.1
      unfold Full.closed Full.ending at h5 ⊢
      have a := ((Build.need_refused ..).1 h5).2.1
      generalize Full.checked _ = d at *
      have b : Build.roundsOf d < 65535 := by omega
      show (Build.vec _).val.length < 65535
      rw [Build.vec_val (by simp; omega)]
      simpa using b
    · cases hP

theorem delivered : Delivered := fun W k d f o => by
  have H := Proof.hands_holds W
  have fit : FitBy none k := ((families.2.2.2.2.1 W).1 _).1 f
  obtain ⟨r, e, h⟩ := spec_imp_exists (H.1 none k fit)
  rw [o, if_neg nofun] at h
  obtain ⟨z, rfl, hz⟩ := Option.map_eq_some_iff.1 h
  refine ⟨z, e, ?_⟩
  obtain ⟨r, e', h'⟩ := spec_imp_exists (H.2 k.terms k.me d (.from [] (by simp)) z.val.deref).1
  have hb : bytes z.val.deref.val = sentForm k := by simpa using hz
  rw [hb] at h'
  cases r with
  | Ok k' => exact ⟨k', e', h'.1.1.plain, h'.1.2.2⟩
  | Err x =>
    have s : SentAs none d (sentForm k) k := ⟨fit, o, rfl⟩
    simp only [TakenBy, if_pos (⟨_, s⟩ : ∃ k', SentAs none d (sentForm k) k')] at h'
    simpa using h' _ s

end Refine.SeedEngine
