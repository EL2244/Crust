import MoulinTables.Proof.Keys.Lifts
import MoulinTables.Witness.Play
import MoulinTables.Witness.Rows
import MoulinTables.Witness.Two.Play
import MoulinTables.Witness.Two.Rows
import MoulinCores.Witness.Quantum

/-! # Witnesses for many keys and quantum calls -/
noncomputable section
namespace MoulinTables.Witness.Keyed
open Common Common.KeyOnly Common.Ladder Quantum Classical Function Finset Keys
open MoulinCores.Witness (slot point mass_point)
variable {G : ℕ} (s : Fin G → Setup) (g : Fin G)

def up : (x : Bytes ⊕ (s g).Call) → Prog (Bytes ⊕ (g : Fin G) × (s g).Call) (Two (fun _ => Out) fun x => (s x.1).Reply x.2)
    (Two (fun _ => Out) (s g).Reply x)
  | .inl x => call (R := Two (fun _ => Out) fun x : (g : Fin G) × (s g).Call => (s x.1).Reply x.2) (.inl x)
  | .inr x => call (R := Two (fun _ => Out) fun x : (g : Fin G) × (s g).Call => (s x.1).Reply x.2) (.inr ⟨g, x⟩)
/-- An adversary against one key, in the game with many keys. -/
def onKey (A : (s g).Adversary) : Keyed s := (g, ·) <$> A.via (up s g)
theorem up_serve {α : Type} (key : Fin G → Key) (A : Prog (Bytes ⊕ (s g).Call) (Two (fun _ => Out) (s g).Reply) α) (st : States s) :
    (A.via (up s g)).serve (allHost s key) st = (fun r => (r.1, update st g r.2)) <$> A.serve (oneHost (s g) (key g)) (st g) := by
  induction A generalizing st with
  | ret a => show Prog.ret (a, st) = Prog.ret (a, update st g (st g)); rw [update_eq_self]
  | draw l k ih => exact congrArg _ (funext fun b => ih b st)
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg _ (funext fun b => ih b st)
    · show ((fun r => (r.1, update st g r.2)) <$> (s g).whole (key g) x (st g)).bind (fun r => ((k r.1).via (up s g)).serve (allHost s key) r.2) =
        (((s g).whole (key g) x (st g)).bind fun r => (k r.1).serve (oneHost (s g) (key g)) r.2).bind _
      rw [Law.map_bind, Law.bind_assoc]
      refine congrArg _ (funext fun r => ?_)
      rw [ih]
      simp only [update_self, update_idem]
      rfl
/-- **Each forger against one key wins as often in the game with many keys.** -/
theorem keyed_wins (A : (s g).Adversary) : Pr ((s g).game A) ≤ Pr (gameKeyed s (onKey s g A)) := by
  have := MoulinCores.Profiles.lift_sum (ι := Unit) ((s g).game A) (fun _ => gameKeyed s (onKey s g A)) fun H => by
    rw [Fintype.sum_unique]
    simp only [gameKeyed_eq, game_whole, fixed_bind, fixed_sample, bind_true, onKey, Common.serve_map, up_serve, Functor.map_map, bind_map_left,
      update_self]
    rw [mean_each_update _ g]
    simp only [update_self, Common.mean_const]
    exact le_rfl
  simpa using this
/-- **The game with many keys can be won** under each key, by a forger with no bound on its work. -/
theorem winnable : ∃ A : (s g).Adversary, 0.66 ≤ Pr (gameKeyed s (onKey s g A)) := by
  suffices ∀ t : Setup, ∃ A : t.Adversary, 0.66 ≤ Pr (t.game A) from (this (s g)).imp fun A h => h.trans (keyed_wins s g A)
  rintro (⟨p, C, C', Q⟩ | ⟨p, C, C', Q⟩)
  · exact ⟨_, (Witness.winnable C C' Q (pure () : Adversary p Unit) trivial).2⟩
  · exact ⟨_, (Two.Witness.winnable C C' Q (pure () : Two.Adversary p Unit) trivial).2⟩
/-- **Two keys in two forms are in bounds** at the cap, on the row 17 of 25, for all sets `C ⊆ C⁺` of at most eight holders. -/
theorem mixed_ok (C C' : Finset (Fin 25)) (h : C ⊆ C') (f : #C' ≤ 8) :
    ∀ g, (![Setup.three Witness.large C C' (2 ^ 65), .two Two.Witness.large C C' (2 ^ 65)] g).Ok := by
  intro g
  fin_cases g
  exacts [⟨Witness.rows_ok.1, h, f, le_rfl⟩, ⟨Two.Witness.rows_ok.1, h, f, le_rfl⟩]

abbrev Calls := Bytes ⊕ (g : Fin G) × (s g).Call
abbrev Replies : Calls s → Type := Two (fun _ => Out) fun x => (s x.1).Reply x.2
def code : (x : Calls s) → Replies s x → Out | .inl _, o => o | .inr _, _ => 0
/-- It makes one call under the key `g`, calls the hash once in superposition, and outputs under this key. -/
def once (x : (s g).Call) : Quantum.Attacker Unit (Calls s) (Replies s) (Fin G × Bytes × Sig) :=
  ⟨slot, point, fun _ => .ask (.inr ⟨g, x⟩) fun _ =>
    .layer Finset.univ (fun b => .ask (.inl (if b then [0] else [1])) fun o => .ret (code s _ o)) (.ret (g, [], ⟨[], 0, fun _ => false⟩))⟩
/-- **The premises on counts of `QuantumKeyed` hold together,** at `W = 2^96`. -/
theorem counts_met (x : (s g).Call) : Sends Sum.isLeft (once s g x).shadow 1 ∧ (once s g x).Usual Sum.isLeft (code s) 1 1 0 ∧
    (once s g x).Caps Sum.isLeft 1 1 1 0 ∧ 2 ^ 19 * (1 + 1) ≤ 2 ^ 96 := by
  have u : (once s g x).Usual Sum.isLeft (code s) 1 1 0 :=
    ⟨mass_point, fun _ => ⟨le_rfl, fun _ => ⟨fun b => ⟨_, rfl, rfl⟩, (Finset.card_univ.trans (Fintype.card_fin 1)).le, le_rfl, trivial⟩⟩⟩
  refine ⟨fun _ => ⟨by simp, fun _ => ?_⟩, u, usualCaps _ _ _ _ _ _ _ _ _ _ u, by norm_num⟩
  have one (b : Bool) : Law.Calls (fun x : Calls s => !x.isLeft) (.ask (.inl (if b then [0] else [1])) fun o => .ret (code s _ o) :
      Prog (Calls s) (Replies s) Out) 0 := ⟨le_rfl, fun _ => trivial⟩
  exact Hop.calls_le (m := 0) (Law.calls_map.2 (Hop.calls_each fun _ => one _)) (fun _ => trivial) (by simp)

end MoulinTables.Witness.Keyed
