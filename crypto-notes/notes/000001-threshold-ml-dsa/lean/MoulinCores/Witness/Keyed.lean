import MoulinCores.Proof.Quantum.Keys
import MoulinCores.Witness.Quantum
import MoulinCores.Witness.Rows
import MoulinCores.Witness.Play

/-! # Witnesses for many keys: the premises can be met, and the game can be won -/
noncomputable section
namespace MoulinCores.Witness.Keyed
open Common Common.KeyOnly Common.Ladder Quantum Classical Function Finset

/-- Two keys with different profiles. -/
abbrev two : Fin 2 → Profile := ![alone, inRuns]
abbrev KQ := Bytes ⊕ (g : Fin 2) × Call (two g)
abbrev KR : KQ → Type := Two (fun _ => Out) fun x => x.2.Reply
def kcode : (x : KQ) → KR x → Out | .inl _, o => o | .inr _, _ => 0
/-- It asks for both keys, calls the hash once in superposition, and outputs under the second key. -/
def both : Quantum.Attacker Unit KQ KR (Fin 2 × Bytes × Sig) :=
  ⟨slot, point, fun _ => .ask (.inr ⟨0, .key⟩) fun _ => .ask (.inr ⟨1, .key⟩) fun _ =>
    .layer Finset.univ (fun b => .ask (.inl (if b then [0] else [1])) fun o => .ret (kcode _ o)) (.ret (1, [], ⟨[], 0, fun _ => false⟩))⟩
/-- All premises of `QuantumKeyed` hold together at two keys with different profiles, the full caps and W = 2^96. -/
theorem keyed_met : Sends Sum.isLeft both.shadow 2 ∧ both.Usual Sum.isLeft kcode 1 1 0 ∧ both.Caps Sum.isLeft 1 1 1 0 ∧
    (∀ g, (two g).Ok ∧ #(∅ : Finset (two g).Party) ≤ (two g).f ∧ (2 ^ 67 : ℕ) ≤ 2 ^ 67 ∧ (2 ^ 65 : ℕ) ≤ 2 ^ 65) ∧ 68 * (2 + 1) ≤ 2 ^ 96 := by
  have u : both.Usual Sum.isLeft kcode 1 1 0 :=
    ⟨mass_point, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨fun b => ⟨_, rfl, rfl⟩, (Finset.card_univ.trans (Fintype.card_fin 1)).le, le_rfl, trivial⟩⟩⟩⟩
  refine ⟨fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ?_⟩⟩, u, usualCaps _ _ _ _ _ _ _ _ _ _ u, fun g => ⟨?_, by simp, le_rfl, le_rfl⟩, by norm_num⟩
  · have one (b : Bool) : Law.Calls (fun x : KQ => !x.isLeft) (.ask (.inl (if b then [0] else [1])) fun o => .ret (kcode _ o) :
        Prog KQ KR Out) 0 := ⟨le_rfl, fun _ => trivial⟩
    exact Hop.calls_le (m := 0) (Law.calls_map.2 (Hop.calls_each fun _ => one _)) (fun _ => trivial) (by simp)
  · fin_cases g
    · exact alone_ok
    · exact inRuns_ok

open Profiles Gained
variable {G : ℕ} {p : Fin G → Profile} (C : (g : Fin G) → Finset (p g).Party) (N : Fin G → Counts) (g : Fin G)
def up : (x : Bytes ⊕ Call (p g)) → Prog (Bytes ⊕ (g : Fin G) × Call (p g)) (Two (fun _ => Out) fun x => x.2.Reply) (Two (fun _ => Out) Call.Reply x)
  | .inl x => call (R := Two (fun _ => Out) fun x : (g : Fin G) × Call (p g) => x.2.Reply) (.inl x)
  | .inr x => call (R := Two (fun _ => Out) fun x : (g : Fin G) × Call (p g) => x.2.Reply) (.inr ⟨g, x⟩)
/-- An adversary against one key, in the game with many keys. -/
def onKey (A : Adversary (p g) (Bytes × Sig)) : Keyed p := (g, ·) <$> A.via (up g)
theorem up_serve {α : Type} (key : Fin G → Key) (A : Adversary (p g) α) (st : Books p) :
    (A.via (up g)).serve (allHost C N key) st = (fun r => (r.1, update st g r.2)) <$> A.serve (oneHost (C g) (N g) (key g)) (st g) := by
  induction A generalizing st with
  | ret a => show Prog.ret (a, st) = Prog.ret (a, update st g (st g)); rw [update_eq_self]
  | draw l k ih => exact congrArg _ (funext fun b => ih b st)
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg _ (funext fun b => ih b st)
    · show ((fun r => (r.1, update st g r.2)) <$> whole (C g) (N g) (key g) x (st g)).bind (fun r => ((k r.1).via (up g)).serve (allHost C N key) r.2) =
        ((whole (C g) (N g) (key g) x (st g)).bind fun r => (k r.1).serve (oneHost (C g) (N g) (key g)) r.2).bind _
      rw [Law.map_bind, Law.bind_assoc]
      refine congrArg _ (funext fun r => ?_)
      rw [ih]
      simp only [update_self, update_idem]
      rfl
/-- The game with many keys can be won: each forger against one key wins as often there. -/
theorem keyed_wins (A : Adversary (p g) (Bytes × Sig)) : Pr (game (C g) (N g) A) ≤ Pr (gameKeyed C N (onKey g A)) := by
  have := lift_sum (ι := Unit) (game (C g) (N g) A) (fun _ => gameKeyed C N (onKey g A)) fun H => by
    rw [Fintype.sum_unique]
    simp only [gameKeyed_eq, game_whole, fixed_bind, fixed_sample, bind_true, onKey, Common.serve_map, up_serve, Functor.map_map, bind_map_left, update_self]
    rw [mean_each_update _ g]
    simp only [update_self, Common.mean_const]
    exact le_rfl
  simpa using this
theorem keyed_winnable : 0.6 ≤ Pr (gameKeyed C N (onKey g (thief (pure () : Adversary (p g) Unit)))) :=
  (winnable (C g) (N g) (pure () : Adversary (p g) Unit) trivial).2.trans (keyed_wins C N g _)

end MoulinCores.Witness.Keyed
