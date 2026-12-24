import Refine.Frazil.Statement.View
import Common.Tools.Challenge
import Common.Tools.Prog
/-! # Pick is that of the model -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group)
open Common (Bytes Mat Vec)
open Refine.Mldsa (read Gives)
open _root_.Moulin (Digits phase)

theorem filter_iff (c : Fin 256 → ℤ) : Moulin.Filter c ↔ MoulinTables.Admitted c := Iff.rfl
theorem pickOn_fit {A μ w x} (h : x ∈ pickOn A μ w) : MoulinTables.Fit x.c := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨?_, fun i => ?_, by dsimp only; exact Common.sampleInBall_sum _⟩
  · have := List.find?_some (show List.find? _ _ = _ from hj)
    have := of_decide_eq_true this
    dsimp only
    exact (filter_iff _).1 this
  · rcases Common.sampleInBall_trit (H (Common.take 48 (H (Moulin.hashPoint A μ w j)))) i with e | e | e <;>
      (dsimp only; rw [e]; decide)
/-- A chosen challenge is admitted and has at most 49 signs. -/
theorem chosen_fit {A μ w y x} (h : chosen A μ w y = some x) : MoulinTables.Fit x.pick.c := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  exact pickOn_fit hz
theorem each_pure {M : Type → Type 1} [Monad M] [LawfulMonad M] {β : Type} :
    ∀ (n : ℕ) (f : Fin n → β), Common.each n (fun j => (pure (f j) : M β)) = pure f
  | 0, f => by rw [Common.each]; congr 1; funext j; exact j.elim0
  | n + 1, f => by rw [Common.each, each_pure n fun j => f j.succ, pure_bind, pure_bind]; exact congrArg pure (Fin.cons_self_tail f)
theorem pickJoined_holds : PickJoined := fun A μ w => by
  refine ⟨fun M _ _ => ?_, fun x h => pickOn_fit h, fun p y hp => ?_⟩
  · simp only [Moulin.pick, map_pure, each_pure, pure_bind]
    rfl
  · have first (c : Fin 16 → Fin 256 → ℤ) : MoulinTables.firstAdmitted c = (Moulin.firstPassing c).map c := by
      rw [MoulinTables.firstAdmitted, List.find?_map]; rfl
    have e (j) : μ ++ Common.w1Encode (p.candidate A w y j) = Moulin.hashPoint A μ (w + phase (A.app (Common.modq y.int))) j := by
      rw [MoulinTables.Profile.candidate, Moulin.hashPoint, hp]
    simp only [e]
    have key (f : Fin 16 → Moulin.Pick) (g : Moulin.Pick → Chosen) (hg : ∀ x, (g x).pick = x) (o : Option (Fin 16)) :
        ((o.map f).map g).map (·.pick.c) = o.map fun j => (f j).c := by cases o <;> simp [hg]
    rw [first, chosen, pickOn]
    dsimp only
    rw [key _ _ (fun _ => rfl)]

end Refine.Frazil.Proof
