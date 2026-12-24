import MoulinHelped.Model.Bytes.ManyKeys
/-! # From r challenges under one ML-KEM key to one challenge

The term for ML-KEM in `OnBytes/Statement` is an advantage in IND-CCA2 with one key and at most r challenges. A hybrid bounds it by the sum of r
advantages in the game with one challenge. Each solver runs the distinguisher once and makes the other encapsulations itself. So the bound costs one
term for each place of a ciphertext. Both games have two phases, and give a challenge on request. `StandardKem` has the step to the usual game and its price. The claim holds for each distinguisher as a program, and counts no steps. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes
open Classical Finset Shared.Games Common
open Common (Layer Nothing)

/-- The solver for challenge number i. Earlier challenges hold a uniform secret and later ones their own. It refuses Decaps on each ciphertext that it
has given out, and passes all other calls of Decaps on. Its state is the public key and the list of these ciphertexts. -/
def toOne (K : Kem) (r i : ℕ) : Layer (Unit → Bytes) (ManyKeys.Ask.Reply (ι := Unit)) Bool Bytes CcaReply Bool where
  σ := Bytes × List Bytes
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure (fun _ => y, y, [])
  host
    | .enc _, s => if s.2.length < r then (fun x => (some x, s.1, s.2 ++ [x.1])) <$> if s.2.length = i then .ask (.inl none) .ret
        else (fun m : Coins × Coins => let e := K.enc s.1 m.1; (e.1, if i < s.2.length then e.2 else m.2)) <$> sample (unif _)
      else pure (none, s)
    | .dec _ ct, s => if ct ∈ s.2 then pure (none, s) else .ask (.inl (some ct)) fun x => .ret (x, s)
  last b _ := pure b
/-- The advantage with r challenges is at most the sum of the advantages of the r solvers with one challenge. -/
def OneChallenge : Prop := ∀ (K : Kem) (r : ℕ) (D : (Unit → Bytes) → Prog (ManyKeys.Ask Unit) ManyKeys.Ask.Reply Bool),
  ManyKeys.cca K Unit r D ≤ ∑ i ∈ range r, K.cca ((toOne K r i).run D)
end MoulinHelped.Adaptive.OnBytes
