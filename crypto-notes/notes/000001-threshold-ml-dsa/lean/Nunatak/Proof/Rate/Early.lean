import Nunatak.Proof.Completes
/-! # A view with room to spare passes both tests

At step 3 the first signer knows `ψ'` up to its low 7 bits, so the values that it tests lie within 127 of the true one. If (T1)
and (T2) hold for all values within 127 of `ψ'`, both named rules let it go on, and the public test needs only (T3) more. -/
noncomputable section
namespace Nunatak.Protocol.RateProof
open Classical Function Common
open Finset hiding image

/-- (T1) and (T2) hold with room for a move of 127 in each coefficient of `ψ'`. -/
def Roomy (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) (psi' : Vec 6 Fq) : Prop :=
  (∀ k, 3775 ≤ (psi' k).val ∧ (psi' k).val < q - 3775) ∧
  #{k | 261888 < (((psi' k).val : ℤ) + 127 + (w1 k).val - 8 * G + 432) / 16 + scale c (low t) k ∨
    -((429 - (((psi' k).val : ℤ) - 127 + (w1 k).val - 8 * G)) / 16) + scale c (low t) k ≤ -261888} ≤ 55

variable {t : Vec 6 Fq} {c : Fin 256 → ℤ} {w1 : Vec 6 (ZMod 16)} {psi' : Vec 6 Fq}

/-- A value within 127 of a roomy one passes, if (T3) holds. -/
theorem Roomy.passes (h : Roomy t c w1 psi') {v : Vec 6 Fq} {psi : Vec 5 Fq}
    (hv : ∀ k, (psi' k).val ≤ (v k).val + 127 ∧ (v k).val ≤ (psi' k).val + 127)
    (h3 : ∀ i, 1696 ≤ (psi i).val ∧ (psi i).val < q - 1696) : Passes t c (w1, v, psi) := by
  unfold Passes
  dsimp only
  refine ⟨fun k => ?_, le_trans (card_le_card fun k hk => ?_) h.2, h3⟩
  · have := h.1 k; have := hv k; simp only [q] at *; omega
  · rw [mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h2 := hk.2
    have := hv k
    simp only [G] at *
    omega

/-- Both named rules let the first signer go on. -/
theorem Roomy.opens {E : EarlyRule} (hE : E.Named) {own v : Vec 6 Fq} (h : Roomy t c w1 (own + v)) :
    E.opens t c w1 own (topBits v) := by
  have near (k : Fin (6 * 256)) (l : ℕ) (hl : l < 128) :
      (own k + ((128 * ((v k).val / 128) + l : ℕ) : Fq)).val + (v k).val % 128 = ((own + v) k).val + l := by
    have := h.1 k
    rw [Pi.add_apply] at this ⊢
    exact own_top (own k) (v k) l hl (by omega) (by simp only [q] at *; omega)
  rcases hE with rfl | rfl
  · intro lo
    have e2 : (1696 : Fq).val = 1696 := by decide +kernel
    refine h.passes (fun k => ?_) fun i => by rw [e2]; norm_num [q]
    have := near k (lo k).val (lo k).isLt
    have hl := (lo k).isLt
    rw [Pi.add_apply own (joinBits _ _), joinBits, topBits_val]
    omega
  · refine ⟨fun k => ?_, ?_⟩
    · have hv : (v k).val < 8380417 := ZMod.val_lt _
      rw [topBits_val]; omega
    · have val (k : Fin (6 * 256)) :
          (own k + ((128 * (topBits v k).val : ℕ) : Fq)).val + (v k).val % 128 = ((own + v) k).val := by
        have := near k 0 (by norm_num)
        rwa [add_zero, add_zero, ← topBits_val] at this
      unfold Early
      dsimp only
      refine ⟨fun k => ?_, le_trans (card_le_card fun k hk => ?_) h.2⟩
      · have := val k; have := h.1 k; simp only [q] at *; split_ifs <;> omega
      · rw [mem_filter] at hk ⊢
        refine ⟨hk.1, ?_⟩
        have h2 := hk.2
        have := val k
        simp only [G] at *
        split_ifs at h2 <;> omega

/-- An attempt whose view is roomy and meets (T3) passes both tests. -/
theorem passesBoth_of_roomy {E : EarlyRule} (hE : E.Named) (H : Bytes → Out) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (roles : Roles) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (msg : Bytes)
    (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (c : Fin 256 → ℤ)
    (hc : c = cOf H (fixedMu H (.of a (image a.2 s)) msg) (w1Of (commit a.2 X P)))
    (h : Roomy (image a.2 s) c (w1Of (commit a.2 X P)) (psi'Of (commit a.2 X P) c s))
    (h3 : ∀ i, 1696 ≤ (psiOf X c s i).val ∧ (psiOf X c s i).val < q - 1696) :
    ∃ σ, PassesBoth E H a s piece roles J X P msg σ := by
  have ok : Passes (image a.2 s) c (w1Of (commit a.2 X P), psi'Of (commit a.2 X P) c s, psiOf X c s) :=
    h.passes (fun k => by omega) h3
  have hset : ∃ x σ, settleOut H a.2 s J X P (fixedMu H (.of a (image a.2 s)) msg) = (x, some σ) := by
    unfold settleOut
    dsimp only
    rw [← hc, if_pos ok]
    exact ⟨_, _, rfl⟩
  obtain ⟨x, σ, hx⟩ := hset
  refine ⟨σ, ?_, x, by rw [settle_fixed, hx]⟩
  have hs3 := congrArg Prod.snd (sum_responses a.2 X P c (keyPieceAt piece roles) s (by rw [sum_keyPieceAt, hsum]))
  rw [Fin.sum_univ_three] at hs3
  change E.opens (image a.2 s) (cOf H (fixedMu H (.of a (image a.2 s)) msg) (w1Of (commit a.2 X P))) (w1Of (commit a.2 X P)) _ _
  rw [show highBitsOf a.2 X P = w1Of (commit a.2 X P) from rfl, ← hc]
  beta_reduce
  refine Roomy.opens hE ?_
  rw [add_right_comm]
  rw [Prod.snd_add, Prod.snd_add, show x's a.2 X (fun K => maskImage a.2 (P K)) (fun K => dither'Of (P K)) =
    commit a.2 X P from rfl] at hs3
  dsimp only at hs3
  rw [hs3]
  exact h
end Nunatak.Protocol.RateProof
