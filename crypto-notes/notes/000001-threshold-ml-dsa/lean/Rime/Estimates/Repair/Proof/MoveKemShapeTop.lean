import Rime.Estimates.Repair.Proof.MoveCountFlat
import Rime.Estimates.Repair.Proof.MoveKemShape
import Rime.Estimates.Repair.Proof.OverUp
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Shape
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.Count
open Rime.Estimates.Repair.Still.Keygen (Fit)
open Rime.Estimates.Repair.Keygen (calls_right' calls_true)
variable {G : Setting} {T : Signer G} [M : Caps] {α : Type} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem opened_host (c : Win) (y : Still.Call T) (t : Still.State T) : (opened T c).host y t = lower (openHost y t) := by
  cases y <;> rfl
theorem calls_openedFirst (c : Win) : Law.Calls (fun _ => true) ((opened T c).first ()) G.n := by
  show Law.Calls _ ((Still.Keygen.seeded T c).first ()) _
  simp only [Still.Keygen.seeded, Game.on]
  refine calls_lower (Law.calls_mono (n := G.n * 1 + 0) (calls_add (calls_each (n := 1) fun i => ?_) fun _ => calls_pure _) (by simp))
  exact calls_ite (Law.calls_map.2 (calls_one _)) (calls_pure _)
theorem calls_openedLast (c : Win) (f : Forgery G) (t : Still.State T) :
    Law.Calls (fun _ => true) ((opened T c).last f t) (G.width + 18) := by
  show Law.Calls _ ((Still.Keygen.seeded T c).last f t) _
  simp only [Still.Keygen.seeded, Game.on, Still.Keygen.game_last]
  exact calls_lower (calls_thru (fun _ => calls_one _) (calls_raise (calls_lower (Still.Keygen.cost_ending c f t))))
theorem calls_pass {Z : Type} {V : Z → Type} {p : Prog (Empty ⊕ Z) (Two Nothing V) α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (fun _ => true) (pass (G := G) p) n :=
  calls_thru (fun | .inl e => e.elim | .inr _ => calls_one _) h
theorem inner_msg (fit : Fit T C' ld w) (c : Win) (y : Still.Call T) (t : Still.State T) :
    Law.Calls (fun _ => true) ((openedL T c).inner (lastMoves T).V (.inl (.inr y)) t) (100 * (G.width + 1) ^ 2 + w) := by
  refine calls_right' (calls_true ?_)
  show Law.Calls _ (pass ((opened T c).host y t)) _
  rw [opened_host]
  exact calls_pass (calls_lower (calls_openHost fit y t))
theorem inner_ora (c : Win) (z : Ora T) (t : Still.State T) :
    Law.Calls (fun _ => true) ((openedL T c).inner (lastMoves T).V (.inl (.inr (.ora z))) t) 1 := by
  refine calls_right' (calls_true ?_)
  show Law.Calls _ (pass ((opened T c).host (.ora z) t)) _
  rw [opened_host]
  exact calls_pass (calls_lower (calls_openOra z t))
theorem steps_all (fit : Fit T C' ld w) (c : Win) :
    (toLasting T c).Steps Call.isOra (fun _ => true) (fun _ => True) (Keygen.work G w) := by
  have hn : G.n ≤ G.width := Nat.le_add_right _ _
  have big : G.width + 18 ≤ Keygen.work G w := by
    simp only [Keygen.work, Still.Keygen.work]; nlinarith [Nat.zero_le w, Nat.zero_le (G.n * (G.n + 1))]
  have hm : ∀ y t, msgs (T := T) y = true →
      Law.Calls (fun _ => true) ((openedL T c).inner (lastMoves T).V y t) (100 * (G.width + 1) ^ 2 + w) := fun
    | .inl (.inr y), t, _ => inner_msg fit c y t
    | .inl (.inl x), _, h => by cases h
    | .inr z, _, h => by cases h
  have hl : ∀ y t, msgs (T := T) y = false → Law.Calls (fun _ => true) ((openedL T c).inner (lastMoves T).V y t) 1 := fun
    | .inl (.inr (.ora z)), t, _ => inner_ora c z t
    | .inl (.inl x), t, _ => calls_right' (calls_true ⟨le_rfl, fun _ => trivial⟩)
    | .inr z, t, _ => ⟨le_rfl, fun _ => trivial⟩
    | .inl (.inr (.name _)), _, h | .inl (.inr (.start _)), _, h | .inl (.inr (.step ..)), _, h | .inl (.inr (.recover ..)), _, h
    | .inl (.inr (.request ..)), _, h | .inl (.inr (.away ..)), _, h | .inl (.inr (.spare ..)), _, h | .inl (.inr (.adopt ..)), _, h =>
      by cases h
  refine ⟨fun i => spends_of ?_ (leaves_true _), fun x st hx _ => spends_of ?_ (leaves_true _), fun a st _ => ?_⟩
  · refine Law.calls_mono (calls_add (n := G.n) (m := 0) (calls_right' (calls_true ?_)) fun y => Law.calls_map.2 trivial) (le_trans (by omega) big)
    exact calls_pass (calls_openedFirst c)
  · obtain ⟨s, t⟩ := st
    refine Law.calls_map.2 (Law.calls_mono (calls_serve2 hm hl (lastHost_calls (C := fun _ => true) marks_all (fun _ => Bool.toNat_le _) s x
      (by simpa using hx)) (lastHost_calls (C := msgs) marks_msgs' (fun _ => le_rfl) s x (by simpa using hx)) t) ?_)
    have h2 : lastBound G 1 1 1 1 1 1 1 ≤ 7 * G.n + 11 := by simp only [lastBound, bound]; omega
    have h3 : lastBound G 0 0 1 1 1 1 0 ≤ 2 := by simp only [lastBound, bound]; omega
    have h4 := Nat.mul_le_mul h3 (le_refl (100 * (G.width + 1) ^ 2 + w))
    simp only [Keygen.work, Still.Keygen.work]
    nlinarith [Nat.zero_le w, Nat.zero_le (G.n * (G.n + 1))]
  · refine Law.calls_mono (calls_add (n := 0) (m := G.width + 18) (by exact trivial) fun r => calls_right' (calls_true ?_)) (le_trans (by omega) big)
    exact calls_pass (calls_openedLast c r.1 r.2)
theorem lastMoves_ora (z : Ora T) (s : (lastMoves T).σ) : (lastMoves T).host (.ora z) s = (·, s) <$> up (below (.ora z)) := by
  show (if s.lost then _ else _) = _
  cases s.lost <;> rfl
theorem reads (c : Win) (o' : Last G → Bool) :
    (toLasting T c).Reads Call.isOra o' (fun _ => ()) (fun _ => oraBy) (fun _ => 1) := by
  refine ⟨fun st x h => ?_, fun t x k h => ?_⟩
  · obtain ⟨s, t⟩ := st
    cases x <;> try cases h
    show (fun r => (r.1.1, r.1.2, r.2)) <$> ((lastMoves T).host _ s).serve _ t = _
    simp only [lastMoves_ora]
    rfl
  · cases x <;> try cases h
    exact weigh_side _ le_rfl
end Rime.Estimates.Repair.Moves.Shape
