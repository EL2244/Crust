import Nunatak.Proof.Protocol.Couple.Step1
/-! # The responses of the three pieces, completed from the online view -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

theorem complete_snd (J : Piece) (known f : Piece → ModPair) (x : Vec 5 Fq) (ψ : Vec 6 Fq) (hψ : ψ = (∑ K, f K).2)
    (hk : ∀ K, K ≠ J → known K = f K) (K : Piece) : (complete J known (x, ψ) K).2 = (f K).2 := by
  by_cases h : K = J
  · subst h
    simp only [complete, update_self, Prod.snd_sub, hψ]
    rw [← Finset.add_sum_erase _ _ (mem_univ K), Finset.sum_congr rfl fun K' hK' => hk K' (Finset.ne_of_mem_erase hK')]
    simp only [Prod.snd_add]; abel
  · simp only [complete, update_of_ne h, hk K h]

theorem responseAt_named (hpn : ∀ p, p ≠ c.party → piece p = named p) {nL nS : NonceRec} {tL tS : AttemptRec M}
    {nO : Nunatak.NonceRec} (hn : NonceRel c nL nS nO) (hP : ∀ K, K ≠ hid c nL.roles → tL.P K = tS.P K)
    (ch : Fin 256 → ℤ) (K : Piece) (hK : K ≠ hid c nL.roles) :
    responseAt a.2 named nS tS ch K = responseAt a.2 piece nL tL ch K := by
  simp only [responseAt]
  rw [← hn.roles, ← hn.g, hn.XS K hK, ← hP K hK, keyPieceAt_named c piece named hpn nL.roles K hK]

theorem sum_responseAt (hsum : ∑ p, piece p = (modq s.1, modq s.2)) {nL : NonceRec} (tL : AttemptRec M)
    (hgX : nL.g = gOf nL.X) (ch : Fin 256 → ℤ) :
    ∑ K, responseAt a.2 piece nL tL ch K = (psiOf nL.X ch s,
      psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) ch s) := by
  simp only [responseAt, hgX]
  exact sum_responses a.2 nL.X tL.P ch _ s (by rw [sum_keyPieceAt, hsum])

/-- The second signer's piece of `ψ'`, found from the online `ψ'`. -/
theorem complete_true_snd (hpn : ∀ p, p ≠ c.party → piece p = named p) (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    {nL nS : NonceRec} {tL tS : AttemptRec M} {nO : Nunatak.NonceRec} (hn : NonceRel c nL nS nO)
    (hP : ∀ K, K ≠ hid c nL.roles → tL.P K = tS.P K) (ch : Fin 256 → ℤ) (x : Vec 5 Fq) (K : Piece) :
    (complete (hid c nL.roles) (responseAt a.2 named nS tS ch)
      (x, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) ch s) K).2 =
      (responseAt a.2 piece nL tL ch K).2 :=
  complete_snd _ _ _ x _ (by rw [sum_responseAt a s piece hsum tL hn.gX]) (fun K hK =>
    responseAt_named c a piece named hpn hn hP ch K hK) K

/-- All three responses, found from the online `ψ` and `ψ'`. -/
theorem complete_true (hpn : ∀ p, p ≠ c.party → piece p = named p) (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    {nL nS : NonceRec} {tL tS : AttemptRec M} {nO : Nunatak.NonceRec} (hn : NonceRel c nL nS nO)
    (hP : ∀ K, K ≠ hid c nL.roles → tL.P K = tS.P K) (ch : Fin 256 → ℤ) :
    complete (hid c nL.roles) (responseAt a.2 named nS tS ch) (psiOf nL.X ch s,
      psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) ch s) =
      responseAt a.2 piece nL tL ch :=
  complete_eq _ _ _ _ (sum_responseAt a s piece hsum tL hn.gX ch).symm fun K hK =>
    responseAt_named c a piece named hpn hn hP ch K hK
end Nunatak.Protocol
