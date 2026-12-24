import MoulinMajority.WithoutKeyFile.Approvals.Solver.Statement
import MoulinMajority.WithoutKeyFile.Approvals.Proof.Noted
import MoulinMajority.WithoutKeyFile.Algorithms.Main
/-! # The theorem -/
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Exact
open Classical Finset MoulinMajority MoulinMajority.WithoutKeyFile MoulinMajority.WithoutKeyFile.Approvals Common Moulin.Proof Shared.Games
open Common.Hop MoulinMajority.UniformRelay MoulinMajority.WithoutKeyFile.UniformRelay
open MoulinMajority.WithoutKeyFile.Approvals.Join
variable {G : Setup}
theorem quiet (x : Call G) (h : isOra x = true) (y) : taken x y = false := by
  rcases x with w | x
  · cases h
  · cases x <;> first | rfl | cases h
theorem noting_shaped : ShapedAbove (noting (G := G)) isOra isOra (fun _ => ()) (fun _ => True) id 0 1 1 False :=
  ⟨fun _ x => .ask (.inl x) .ret, fun _ => True,
    ⟨fun s x h => by simp only [noting, quiet x h]; rfl, fun _ x k h => ⟨h, le_rfl, fun _ => trivial⟩⟩,
    ⟨fun _ => trivial, fun x s h _ => ⟨(show (isOra x).toNat ≤ 0 by simpa using h), fun _ => trivial⟩, fun _ _ _ => trivial⟩,
    ⟨fun _ => trivial, fun x s h _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
theorem given_solver : GivenSolver := fun G k n h hk => by
  intro F
  obtain ⟨sm, u, -⟩ := WithoutKeyFile.UniformRelay.Approved.claims
  obtain ⟨-, b, c, -⟩ := u G k (List (Call G)) (fun _ => .inl (.shareModQ 0 0)) hk
  obtain ⟨e, ⟨w, w1, sh⟩, fl⟩ := (b (unmatched k) (c _)).1 n h
  refine ⟨MoulinMajority.Algorithms.of_shape (Hop.small_of_kinds _ (sm G).1 (sm G).2.1) MoulinMajority.Algorithms.unmarked
    ⟨fun A i => by rw [Hop.run_comp]; exact e _ i, ⟨_, w1, (Shaped.comp le_rfl noting_shaped sh).mono (by norm_num) fun _ _ => trivial⟩, MoulinMajority.UniformRelay.kinds_comp MoulinMajority.UniformRelay.none_kind fl⟩, fun A N u => ?_⟩
  have hM : Common.Sends isOra (noting.run A) N := noting_run A ▸ fun i => calls_noted (u i)
  have small : MoulinMajority.WithoutKeyFile.Approvals.Small (G := G) fun _ : List (Call G) => pure (true, .shareModQ 0 0) := small_of fun _ _ => cnt_pure _
  have b : Common.Sends ByteMove.isOra ((gate k).run (noting.run A)) (1 * (N + 2)) :=
    MoulinMajority.UniformRelay.Approved.passed (gate_profile k _) (gate_steps k _ (!ByteMove.isOra ·) 1
      (fun x s => (answer_cnt k x s).2.1) fun a s => Law.calls_mono (small a s).2.1 (Nat.zero_le _)) hM
  exact @MoulinMajority.UniformRelay.Approved.kem_sends G k n h _ _ _ (@MoulinMajority.UniformRelay.Approved.above_sent G _ k hk (unmatched k) _ _ b) (MoulinMajority.UniformRelay.Approved.sums N).2.1
end MoulinMajority.WithoutKeyFile.Approvals.Exact
