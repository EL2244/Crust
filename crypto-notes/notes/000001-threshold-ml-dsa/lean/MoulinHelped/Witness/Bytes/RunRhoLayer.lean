import MoulinHelped.Witness.Bytes.RunKeyLateSeat
import MoulinHelped.Witness.OnBytes.RunIdealStart
import MoulinHelped.Witness.OnBytes.RunWalkHeard
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open MoulinHelped.ByteMove.Run (Sit kit keyTask dgOf ridOf commonOf privateOf at' heard listOf)
open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound Steps yOf lap tK)

theorem kl_fitted {S : Script} {ct : Sit → Sit → Bytes} {y : Bytes} {τ : Trace KG} {n : ℕ} (hn : τ.n = n)
    (hν : ∀ i, (S.ν i).length = 64) (n1 : n ≠ 1) (nn : Field.nonces ∉ at' tK n)
    (hc : ∀ a a', Field.ciphertexts a a' ∉ at' tK n) :
    τ.fitted ((lap S ct y).common n) (privateOf tK (at' tK n) (S.B n) ct τ.party) =
      (MoulinMajority.fit ByteMove.Run.Tri.point tK.parties tK.f (S.got n).list).getD 0 := by
  unfold Trace.fitted
  dsimp only
  rw [ByteMove.Run.Ideal.home_zero]
  have e' : ({ party := τ.party, task := tK, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := τ.n } : Link KG).fields =
      at' tK n := by simp [Link.fields, at', hn]
  rw [show (lap S ct y).common n = commonOf tK (at' tK n) (S.B n) S.ν from rfl,
    ByteMove.Run.Walk.cut_eq rfl e' hν (fun a a' _ hm _ => absurd hm (hc a a'))]
  rw [Option.bind_some, ByteMove.Run.Walk.heard_eq (first := none) rfl rfl ⟨by rw [hn]; exact n1, nn⟩ rfl]
  rfl
end MoulinHelped.OnBytes.Witness
