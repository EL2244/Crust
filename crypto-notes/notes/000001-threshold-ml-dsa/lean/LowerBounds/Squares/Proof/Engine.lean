import LowerBounds.Squares.Statement.Engine
import LowerBounds.Squares.Proof.Count
import LowerBounds.Squares.Proof.Leak

/-! # The count and the leak, joined -/

noncomputable section

namespace LowerBounds.Squares

theorem engineCount_holds : EngineCountClaim := by
  intro F Cell Run View _ k m E
  refine forall_and.1 fun v => ?_
  obtain ⟨-, h1, h2⟩ := count_holds F (AlgebraicClosure F) Cell (E.roots v) (E.list v) k (E.poly v) (E.triangular v)
    (E.squares v) (E.pinned v)
  have sub : E.nonce '' {r | E.shown r = v} ⊆ E.lift v '' nonces F (E.list v) (E.poly v) := by
    rintro _ ⟨r, rfl, rfl⟩
    exact ⟨_, ⟨E.cells r, E.solves r, rfl⟩, rfl⟩
  exact ⟨(h1.image _).subset sub, (Set.ncard_le_ncard sub (h1.image _)).trans ((Set.ncard_image_le h1).trans
    (h2.trans (Nat.pow_le_pow_right (by norm_num) (E.few v))))⟩

theorem squares_holds : SquaresClaim := by
  intro F Cell Run View _ _ _ _ _ _ _ K m E P _ a Γ e ha hΓ he hm Ω _
  have := leak_holds Run View K (2 ^ m) P E.shown E.nonce a Γ e ha hΓ he (engineCount_holds F Cell Run View K m E).2 hm Ω
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using this

end LowerBounds.Squares

end
