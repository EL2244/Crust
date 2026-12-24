import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyPlain
import MoulinMajority.Proof.LinkCoreDeep
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Early
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Linking.Core (Deep deep_batching)
variable {G : Setup} {α β : Type} {N N' : ℕ}

inductive Shape (N : ℕ) : PreCommit G β → ℕ → Prop
  | done {b n} : n = N → Shape N (.done b) n
  | fail {n} : 3 ≤ n → n ≤ 16 → Shape N .fail n
  | send {s k n} : n < N → s.spread = false → (∀ y, s.step ≠ .testValue y) → (∀ r l, Shape N (k r l) (n + 1)) → Shape N (.send s k) n
variable {n : ℕ}
theorem Shape.bind {p : PreCommit G α} {f : α → PreCommit G β} (h : Shape N p n) (hN : N ≤ N') (u : ∀ a, Shape N' (f a) N) :
    Shape N' (p >>= f) n := by
  show Shape N' (p.bind f) n
  induction h with
  | done e => exact e ▸ u _
  | fail a b => exact .fail a b
  | send a b c _ ih => exact .send (by omega) b c ih
theorem shape_round {s : Outgoing G (PartyState G)} (a : s.spread = false) (b : ∀ y, s.step ≠ .testValue y) : Shape (n + 1) (exchange s : PreCommit G _) n :=
  .send (by omega) a b fun _ _ => .done rfl
theorem shape_require (p : Prop) (a : 3 ≤ n) (b : n ≤ 16) : Shape n (require p : PreCommit G _) n := by
  unfold require; split_ifs; exacts [.done rfl, .fail a b]
theorem shape_fitted (s : Finset (Party G)) (f l) (a : 3 ≤ n) (b : n ≤ 16) : Shape n (fitted s f l : PreCommit G _) n := by
  unfold fitted; cases fit G.point s f l; exacts [.fail a b, .done rfl]
variable {t : MoulinMajority.Task G} {i : Party G}
theorem shape_listing (s e : Finset (Party G)) (x) : Shape (n + 1) (listing i s e x : PreCommit G _) n :=
  (shape_round (by rfl) (by intro _ e; cases e)).bind le_rfl fun _ => .done rfl
theorem shape_coin (x) (a : 2 ≤ n) (b : n ≤ 15) : Shape (n + 1) (openCoin t i x) n :=
  (shape_listing ..).bind le_rfl fun _ => (shape_fitted _ _ _ (by omega) (by omega)).bind le_rfl fun _ => .done rfl
theorem shape_summing (m R x) : Shape (n + 1) (foldRound t i m R x) n := (shape_round (by rfl) (by intro _ e; cases e)).bind le_rfl fun _ => .done rfl
theorem shape_check (P : Plan) (l m) : Shape 16 (P.check t i l m) 10 :=
  (shape_coin _ (by omega) (by omega)).bind (by omega) fun _ => (shape_summing ..).bind (by omega) fun _ =>
  (shape_coin _ (by omega) (by omega)).bind (by omega) fun _ => (shape_summing ..).bind (by omega) fun _ =>
  (shape_coin _ (by omega) (by omega)).bind (by omega) fun _ => (shape_require _ (by omega) (by omega)).bind (by omega) fun _ =>
  (shape_listing ..).bind (by omega) fun _ => (shape_fitted _ _ _ (by omega) (by omega)).bind le_rfl fun _ =>
  (shape_require _ (by omega) (by omega)).bind le_rfl fun _ => (shape_fitted _ _ _ (by omega) (by omega)).bind le_rfl fun _ => .done rfl
theorem shape_shows (P : Plan) {Q : β → Prop} {p : MoulinMajority.Program Affine β} {d : ℕ} (h : Deep Q p d) :
    ∀ n at' seen m x, 3 ≤ n → n + d ≤ 16 → Shape (n + d) (P.openings t i p at' seen m x) n := by
  induction h with
  | done => exact fun _ _ _ _ _ _ _ => .done rfl
  | fail => exact fun _ _ _ _ _ a b => .fail a (by omega)
  | step _ ih =>
    intro n _ _ _ _ a b
    refine .send (by omega) rfl (by intro _ e; cases e) fun r l => ?_
    rw [← Nat.add_assoc, Nat.add_right_comm]
    exact ih _ (n + 1) _ _ _ _ (by omega) (by omega)
theorem shape_engine (P : Plan) {Q} (deep : ∀ e live, Deep Q (P.program e live) 7) : Shape 17 (P.engine t i) 2 := by
  unfold Plan.engine
  refine (shape_round (by rfl) (by intro _ e; cases e)).bind (by omega) fun _ =>
    (shape_require _ (by omega) (by omega)).bind (by omega) fun _ => ?_
  exact (shape_shows _ (deep _ _) 3 _ _ _ _ le_rfl (by omega)).bind (by omega) fun _ =>
    (shape_check ..).bind (by omega) fun _ => (shape_round (by rfl) (by intro _ e; cases e)).bind le_rfl fun _ => .done rfl
theorem shape_party (h : Plain t) : Shape 17 (t.plan.party t i) 0 := by
  have hK := h.attempts.1
  obtain ⟨S, key, K, rfl⟩ := h.form
  refine (shape_round (by rfl) (by intro _ e; cases e)).bind (by omega) fun _ => ?_
  rw [if_neg (by simp [Task.slots])]
  refine (shape_round (by rfl) (by intro _ e; cases e)).bind (by omega) fun _ => ?_
  rw [if_pos (show Task.receivers _ = ∅ from rfl)]
  exact shape_engine _ fun _ _ => deep_batching _ _ _ hK _
end Refine.MoulinMajorityFull.Coordinator.Early
