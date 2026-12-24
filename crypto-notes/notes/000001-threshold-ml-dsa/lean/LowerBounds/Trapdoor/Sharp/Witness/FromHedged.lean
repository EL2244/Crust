import LowerBounds.Trapdoor.Hedged.Main
import LowerBounds.Trapdoor.Sharp.Main
/-! # The strong premise from the hedged signer

For a forger with one request, strong unforgeability on uniform nonces follows from that of the hedged signer, at the
advantage of one written distinguisher and `2^-256`. -/
noncomputable section
namespace LowerBounds.Trapdoor.Sharp.Witness
open Classical Function Common Middle Hedged
/-- A forger with one request makes one call. -/
theorem one_call {Γ : Scheme} {α : Type} (before : Γ.PK → PMF α) (request : α → Option Bytes)
    (after : Γ.PK → α → Option Γ.Sig → PMF (Bytes × Γ.Sig)) (pk) : (oneRequest before request after pk).Calls Sum.isRight 1 := by
  intro a
  show Prog.Calls _ (match request a with
    | some m => (call (Sum.inr m) : Asks Γ _).bind fun s => sample (after pk a s)
    | none => sample (after pk a none)) 1
  split
  · exact ⟨by simp, fun r b => trivial⟩
  · exact fun _ => trivial
/-- **The strong premise of `Sharp` follows from the hedged signer's.** -/
theorem sharp_from_hedged (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) {K α : Type} [Fintype K] [Nonempty K]
    (F : K → (Fin 32 → Fin 256) × Bytes → Fin L → Retrieval.Block) (before : (mldsa H expandA full L).PK → PMF α) request after :
    (mldsa H expandA full L).suf Env.closed (oneRequest before request after) ≤
      (hedged (stock H expandA full L) F).suf Env.closed (oneRequest (Γ := mldsa H expandA full L) before request after) +
      |(forgery (oneRequest before request after)).advantage (stock H expandA full L) F| + 1 / 2 ^ 256 := by
  have c : (Fintype.card (Fin 32 → Fin 256) : ℝ) = 2 ^ 256 := by simp; norm_num
  have s := abs_le.1 (swap (forgery (oneRequest before request after)) _ F 1 (exact H expandA full L)
    fun z => one_call before request after z.1)
  rw [forgery_uniform, forgery_hidden, c] at s
  have := neg_abs_le ((forgery (oneRequest before request after)).advantage (stock H expandA full L) F)
  simp only [Nat.cast_one, one_pow] at s
  linarith [s.1]
end LowerBounds.Trapdoor.Sharp.Witness
