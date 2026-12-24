import HelpedWhiteout.Proof.PassTools
import HelpedWhiteout.Proof.PlanSessions
/-! # Counts of the simulator's calls -/
noncomputable section
namespace HelpedWhiteout.Sessions
open Common Common.Hop Classical Finset Function HelpedWhiteout.Pass
variable {G : Setting} {w : ℕ} {α : Type} {a e : ℕ} {c : Bytes ⊕ Nonces.Call Place → Bool}

theorem calls_padOf (x : Label G) (d) : Law.Calls (onBelow c) (padOf x d) 0 := calls_call _ le_rfl
theorem calls_readCom (x : Label G) (sd K) : Law.Calls (onBelow c) (readCom x sd K) 0 :=
  calls_elim (calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => calls_add (m := 0) (calls_padOf ..) fun _ => trivial)
    fun _ => trivial
section
variable (h : ∀ y, (c y).toNat ≤ if y.isLeft then a else e)
include h
theorem calls_readH (y) (K : Kept G) : Law.Calls (onBelow c) (readH y K) a := calls_elim (calls_call _ (h _)) fun _ => trivial
/-- An oracle call makes one call of the hash, and a request two calls of the hash and one in the game on nonces, at most. -/
theorem calls_sim (i₀ : Given G) (x : Call G) (s) :
    Law.Calls (onBelow c) (step (sim i₀) x s) (a * x.isAsk.toNat + (2 * a + e) * (!x.isAsk).toNat) := by
  have non (y) : Law.Calls (onBelow c) (nonces (G := G) y) e := calls_call _ (h _)
  obtain ⟨L, K⟩ := s
  cases x with
  | h y => exact Law.calls_map.2 (Law.calls_mono (calls_readH h ..) (by simp [Call.isAsk]))
  | com x sd => exact Law.calls_map.2 (Law.calls_mono (calls_readCom ..) (Nat.zero_le _))
  | lend j β k =>
    exact calls_ite (Law.calls_map.2 (calls_le (m := 0) (non _) (fun _ _ _ => trivial) (by simp [Call.isAsk]))) trivial
  | commit i β k => exact calls_ite (Law.calls_map.2 fun _ _ => trivial) trivial
  | bind i β rq =>
    refine calls_elim trivial fun t => calls_ite (Law.calls_map.2 (calls_draw fun sd => calls_ite ?_ ?_)) trivial
    · exact calls_le (m := a + (e + 0)) (calls_row (k := 0) _ fun _ => calls_ite (calls_padOf ..) trivial) (fun _ => calls_draw fun _ =>
        calls_add (calls_call _ (h (.inl _))) fun _ => calls_add (non _) fun _ => trivial) (by simp [Call.isAsk]; omega)
    · exact calls_le (m := 0) (non _) (fun _ => trivial) (by simp [Call.isAsk])
  | answer i β k sd =>
    refine calls_elim trivial fun t => calls_elim trivial fun rq => calls_ite (Law.calls_map.2 (calls_le (m := 0)
      (calls_challenged (fun _ => calls_readH h ..) (fun _ _ => calls_readCom ..) ..) (fun o => ?_) (by simp [Call.isAsk]))) trivial
    rcases o with _ | ⟨ct, c⟩
    exacts [trivial, calls_ite trivial (calls_ite trivial fun _ _ => trivial)]
/-- The calls of a player, for a caller with `q` oracle calls and `n` requests. -/
theorem calls_player {q n : ℕ} {B : Caller G w} {o : Call G → Bool} (ho : a = 0 ∨ o = Call.isAsk) (hq : ∀ i, Law.Calls o (B i) q)
    (s : Sends Call.isAsk B n) (E A t) : Law.Calls c (player (α := α) E B A t) (a * q + (2 * a + e) * n + 7 * w * a) := by
  have host (x) (s : (simulator (w := w) E).σ) : Law.Calls (onBelow c) ((simulator E).host x s)
      (a * (o x).toNat + (2 * a + e) * (!x.isAsk).toNat) :=
    Law.calls_map.2 (Law.calls_mono (calls_sim h s.1 x s.2) (by rcases ho with rfl | rfl <;> simp))
  exact Law.calls_mono (calls_run (simulator E) (a := 0) (fun _ _ _ _ _ => trivial) host
    (fun _ _ => Law.calls_map.2 (calls_verified (fun _ => calls_readH h ..) ..)) hq s (A, t)) (by omega)
end
theorem sim_profile (E : (f : Output w) → Prop → (Fin f.n → Read) → Kept G → α) :
    (simulator E).Profile Call.isAsk Sum.isLeft (max · 2) := by
  intro x s hx
  rcases x with y | ⟨x, sd⟩ | _ | _ | _ | _
  · refine ⟨readH y s.2.2, Functor.map_map .., fun k => ?_⟩
    rw [readH]; cases s.2.2.set y
    exacts [weigh_below rfl (le_max_left ..), trivial]
  · refine ⟨readCom x sd s.2.2, Functor.map_map .., fun k => ?_⟩
    rw [readCom]; cases s.2.2.cells (x, sd)
    exacts [weigh_mono (weigh_bind (weigh_side _ le_rfl) fun _ => weigh_bind (m := 0) (weigh_side _ le_rfl) fun _ => trivial)
      (le_max_right ..), trivial]
  all_goals cases hx
theorem Plan.asks : Plan.Asks := fun _ _ _ _ s _ E A t => by
  simpa using calls_player (c := Sum.isRight) (a := 0) (e := 1) (q := 0) (fun y => by cases y <;> exact le_rfl) (.inl rfl)
    (fun _ => calls_unmarked _) s E A t
end HelpedWhiteout.Sessions
