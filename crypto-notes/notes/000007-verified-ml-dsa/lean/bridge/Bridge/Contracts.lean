import Bridge.Reveals
import Bridge.Standard
import OnProgram.Met
import Proof.Twin.DsaValues
/-! From the contracts on lists to those on note 000014. -/
namespace Bridge
open MlDsa Standards Standards.Fips204 Agree.MlDsa PQ.Twin.Dsa
open PQ.Spec hiding Byte

theorem entries_eq (σ v) : Twin.entries P σ v = entries S σ v := by
  induction v with
  | nil => rfl
  | cons x v ih => rw [Twin.entries, entries, ih, show P = params S from rfl, fullC_eq]
theorem signing_eq (ρ l) : Twin.signing P ρ l = signing S ρ l := by rw [Twin.signing, signing, entries_eq]; rfl
theorem complete_of {l} (h : S.lam = 256 ∨ Complete S l) : P = Dsa.mldsa87 ∨ Twin.Complete P l :=
  h.imp (fun e => ((refused []).1 ⟨e, rfl⟩).1) fun c => by rwa [Twin.Complete, show P = params S from rfl, fullC_eq]
attribute [local irreducible] PQ.Dsa.generating PQ.Dsa.opening PQ.Dsa.attempts PQ.Dsa.attemptsOn PQ.MlDsa.generating PQ.MlDsa.opening
  PQ.MlDsa.attempts PQ.MlDsa.attemptsOn
set_option maxRecDepth 8000
theorem key_length {ξ sk : List Byte} {pk} (k : Gives keccakOracle (Fips.keyGen (nat ξ)) (some (pk, nat sk))) : sk.length = PQ.MlDsa.skBytes S :=
  ((length_nat sk).symm.trans (PPf.key_fits k).1).trans (by decide +kernel)
theorem seen_keygen (Q : ParameterSet) (ξ) : (PQ.Dsa.keygen (params Q)).seen [ξ] = (PQ.MlDsa.keygen Q).seen [ξ] :=
  congrFun generating_eq ξ
theorem seen_signMu {Q : ParameterSet} {sk μ rnd} (hs : sk.length = PQ.MlDsa.skBytes Q) (hμ : μ.length = 64) (hr : rnd.length = 32) :
    (PQ.Dsa.signMuC (params Q)).seen [sk, μ, rnd] = (PQ.MlDsa.signMuC Q).seen [sk, μ, rnd] := by
  show PQ.Dsa.opening _ sk ++ PQ.Dsa.attempts _ sk μ rnd = PQ.MlDsa.opening Q sk ++ PQ.MlDsa.attempts Q sk μ rnd
  rw [opening_eq hs, attempts_eq hs hμ hr]
theorem seen_sign {Q : ParameterSet} {sk M a ctx b rnd} (hs : sk.length = PQ.MlDsa.skBytes Q) (hr : rnd.length = 32) :
    (PQ.Dsa.signC (params Q)).seen [sk, M, a, ctx, b, rnd] = (PQ.MlDsa.signC Q).seen [sk, M, a, ctx, b, rnd] := by
  show a :: b :: a :: b :: (PQ.Dsa.opening _ sk ++ PQ.Dsa.attemptsOn _ sk ctx M rnd) =
    a :: b :: a :: b :: (PQ.MlDsa.opening Q sk ++ PQ.MlDsa.attemptsOn Q sk ctx M rnd)
  rw [opening_eq hs, attemptsOn_eq hs hr]
attribute [local irreducible] Gives PQ.Meaning.seen Twin.signing Twin.generating nat View.reveals Signer.Leaky.exec Fips.keyGen in
theorem reveals : Reveals S where
  keyGen ξ l g := by rw [← seen_keygen S ξ]; exact (revealsTwin.keyGen ξ l g).trans (by rw [Twin.generating, generating]; rfl)
  signMu ξ pk sk μ rnd quick l k hμ hr g c := by
    have hs := @key_length ξ sk pk k
    rw [← seen_signMu (Q := S) hs hμ hr, ← signing_eq]
    exact revealsTwin.signMu ξ pk sk μ rnd quick l k hμ g (complete_of c)
  sign ξ pk sk M a ctx b rnd quick l k hc hr g c := by
    have hs := @key_length ξ sk pk k
    rw [← seen_sign (Q := S) hs hr, ← signing_eq]
    exact revealsTwin.sign ξ pk sk M a ctx b rnd quick l k hc (by rw [Dsa.formatted, integerToBytes_eq, integerToBytes_eq]; exact g) (complete_of c)
end Bridge
