import Ml87.Glaze.Common.KeyOnly.Statement
-- A copy of `Common.KeyOnly.Statement.Unguarded`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # The host of the real game

The host that answers the adversary in the game on attempts (`JointTest/Statement/Core`). It passes on calls of the hash, runs the signer's steps
and logs the message of each attempt that it opens. It opens each attempt up to the cap `Q`, however easy its commitment is to guess. The cap is the
design's own, or a bound on what the adversary asks for. -/
noncomputable section
namespace Common.KeyOnly
open Classical
variable (F : Signer) (C : Caps)
/-- The game opens every attempt up to the cap `Q`, at its first `m` candidates. -/
def answerAll {S : Type} (pk : PK) : (y : Ask S) → List Bytes → P (y.Ans × List Bytes)
  | .ball ct, l => (·, l) <$> call (List.ofFn ct)
  | .attempt msg p, l => if l.length < C.Q then do
      let mu ← digest call pk msg; let z ← sample p
      let o ← (z.1.take C.m).mapM fun w => (w, ·) <$> call (mu ++ w1Encode w)
      pure (some (o, z.2), msg :: l)
    else pure (none, l)
def hostAll (k : Key) : (x : Bytes ⊕ F.Call) → F.State × List Bytes →
    P (Two (fun _ => Out) F.Reply x × F.State × List Bytes)
  | .inl x, s => (·, s) <$> call x
  | .inr c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (F.step k c s.1).serve (answerAll C k.pub.pk) s.2
end Common.KeyOnly
