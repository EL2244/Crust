import Sylvanite.Proof.Defs.Tokens.IndClaims
import Sylvanite.Proof.Impl.Tokens.MachineView
import Sylvanite.Proof.Math.Tokens.Pub
import Sylvanite.Proof.Impl.ApiLenCode
import Sylvanite.Proof.Math.Final.TransferFamily
import Sylvanite.Proof.Math.Tokens.MacQrom
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Spec.Ind.Claims
import Sylvanite.Proof.Defs.Tokens.IndTop
import Sylvanite.Spec.Code.SchemeDefs
/-!
Two parts of the proof: `IsHosted`, that the game is `hosted` for `topped A`, and `IsSimulated`, that over `core`
ideal tokens are the simulator's until lists select two keys for tokens with one end.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Impl Impl.Tok Engine Gate Sylvanite.Ind
variable {Q : Type} {R : Q → Type}

/-- The game is `hosted` for `topped A`. -/
def IsHosted : Prop := ∀ {Q : Type} {R : Q → Type} {M : Model Q R} {Leak T K St Sk E}
  [sylvanite_core.Hasher] (I : sylvanite_core.scheme.Scheme T K St Sk E) l slack ok k code
  (A : Adv M Bool),
  played l slack ok k I code A = hosted (Leak := Leak) l slack I code (fun j => own l (j / 3)) k false (topped l slack ok code k A)

theorem keyOf_secret (l : Limits) (keys c j) :
    keyOf (fun j => own l (j / 3)) keys c j = @secret (secrets l keys) c (j / 3) := by
  unfold secret; split <;> rename_i e
  · simp only [keyOf, e, if_true]; rfl
  · exact Aeneas.Std.Array.ext _ _ (by simp [keyOf, e]; rfl)

/-- Over `core`, the game with ideal tokens and the simulator's differ by at most `split`, for a skew from `3000 + 2 slack` to
3600 and calls that weigh less than 2^63. -/
def IsSimulated {Leak} (S : Scheme Q R Leak) (X : S.ClientSim) (M : Model Q R) (k : Kind)
    (short : Bytes → Comp Q R (Option Bytes)) (mac : Bytes → Bytes → Comp Q R Bytes) : Prop :=
  ∀ (l : Limits) slack ok code (A : Adv M Bool) m,
    3000 + 2 * slack ≤ l.skew → l.skew ≤ 3600 → Calls A weight m → m < 2 ^ 63 →
    let r := l.stores * l.failures * l.windows
    gap (withCore X false r (overCore (idealTokens S k r (Whole.armed mac (fun j => own l (j / 3)) l
        (fronted slack code mac short k (topped l slack ok code k A))))) true)
      (simulated l slack ok k X code short mac A true) ≤ split l slack ok k X code short mac A

end Sylvanite.Tok.Ind
