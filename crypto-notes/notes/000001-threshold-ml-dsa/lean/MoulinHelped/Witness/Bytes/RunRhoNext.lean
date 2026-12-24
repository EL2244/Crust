import MoulinHelped.Witness.Bytes.RunRhoLayer
import MoulinHelped.Witness.Bytes.RunRhoSteps
import MoulinHelped.Witness.OnBytes.RunWalkReply
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open MoulinHelped.ByteMove.Run (Sit kit keyTask dgOf ridOf commonOf privateOf at' heard listOf)
open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound Steps yOf lap tK)

theorem kl_shape : ByteMove.Run.Walk.Shape tK := ByteMove.Run.Walk.shape (Or.inl rfl)
theorem kl_late_nonces (n : ℕ) : Field.nonces ∉ at' tK (n + 1) := fun m => (kl_shape.late n _ m).1 rfl
theorem kl_late_caps (n : ℕ) (a a' : _) : Field.ciphertexts a a' ∉ at' tK (n + 1) := fun m => (kl_shape.late n _ m).2 a a' rfl

variable {S : Script} {ct : Sit → Sit → Bytes} {y : Bytes} {h : Bytes → Dig}

theorem kl_next_rho24 (ok : S.Ok) (hν : ∀ i, (S.ν i).length = 64) {τ : Trace KG} (hn : τ.n = 24) (mk : τ.makes = true) :
    (τ.next h ((lap S ct y).common 24) (privateOf tK (at' tK 24) (S.B 24) ct τ.party)).r.rho = S.key.rho := by
  unfold Trace.next
  dsimp only
  rw [if_pos ⟨mk, hn⟩]
  obtain ⟨c₁, c₃, h1, -, hr, -⟩ := kl_script_key S ok τ.party
  have nn : Field.nonces ∉ at' tK 24 := kl_late_nonces 23
  have hc : ∀ a a', Field.ciphertexts a a' ∉ at' tK 24 := kl_late_caps 23
  have hx := kl_fitted (S := S) (ct := ct) (y := y) (τ := τ) hn hν (by decide) nn hc
  rw [hx, h1, hr, Option.getD_some]
theorem kl_next_rho_keep {τ : Trace KG} {a b : Bytes} (hn : τ.n ≠ 24) : (τ.next h a b).r.rho = τ.r.rho := by
  unfold Trace.next
  dsimp only
  rw [if_neg fun c => hn c.2]
  split_ifs <;> rfl
theorem kl_next_T_keep {τ : Trace KG} {a b : Bytes} (hn : τ.n ≠ 26) : (τ.next h a b).r.t = τ.r.t := by
  unfold Trace.next
  dsimp only
  split_ifs with h1 h2
  · rfl
  · exact absurd h2.2 hn
  · rfl
theorem kl_next_T26 (ok : S.Ok) (hν : ∀ i, (S.ν i).length = 64) {τ : Trace KG} (hn : τ.n = 26) (mk : τ.makes = true) :
    (τ.next h ((lap S ct y).common 26) (privateOf tK (at' tK 26) (S.B 26) ct τ.party)).r.t = S.key.t := by
  unfold Trace.next
  dsimp only
  rw [if_neg fun c => by rw [hn] at c; exact absurd c.2 (by decide), if_pos ⟨mk, hn⟩]
  obtain ⟨c₁, c₃, -, h3, -, hT⟩ := kl_script_key S ok τ.party
  have nn : Field.nonces ∉ at' tK 26 := kl_late_nonces 25
  have hc : ∀ a a', Field.ciphertexts a a' ∉ at' tK 26 := kl_late_caps 25
  have hx := kl_fitted (S := S) (ct := ct) (y := y) (τ := τ) hn hν (by decide) nn hc
  rw [hx, h3, hT, Option.getD_some, ByteMove.Run.Ideal.home_zero]
  refine congrArg Moulin.Proof.reduced (funext fun c => ?_)
  have hc2 : (c : ℕ) < 1536 := c.2
  simp only [MoulinMajority.cut, if_pos hc2]
  rfl
end MoulinHelped.OnBytes.Witness
