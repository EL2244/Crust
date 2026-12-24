import Sylvanite.Spec.Tokens.DeskClaims
import Sylvanite.Proof.Defs.Tokens.DeskCoarse
import Sylvanite.Proof.Impl.Tokens.IndIdealRel
/-! The three parts of the proof for desk.rs, and the laws of stored keys that the second needs. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme Gate Tok.Ind

/-- For calls that cost less than 2^63 in all, desk.rs over the store is `coarse` over the clients of
Proof/Defs/Tokens/IndGame.lean. -/
def Plays : Prop := ∀ {Q : Type} {R : Q → Type} {M : Model Q R} {T K St Sk E α} {Λ} (F : Feed Λ) l D P k ok
  (I : sylvanite_core.scheme.Scheme T K St Sk E) code [sylvanite_core.Hasher] [Secrets] (A : Game M Λ α) m,
  Calls A cost m → m < 2 ^ 63 →
  play F l D P k ok I code A = (clients l 300 (fun _ => True) I code k M).play leak (coarse F l D P ok A)

variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak}

/-- A stored key loads again, and under no other reference. -/
structure Keeps (X : S.ClientSim) (mac : Bytes → Bytes → Comp Q R Bytes) (short : Bytes → Comp Q R (Option Bytes))
    (H : ∀ q, R q) : Prop where
  fine : Fine X mac short H
  validate : ∀ pk r, ∃ o, Gives H (S.validate pk (some r)) o
  stored : ∀ sh r, ∃ o, Gives H (S.stored sh r) o
  long : ∀ pk r l ck, Gives H (S.validate pk (some r)) (l, some ck) → num(digestBytes) ≤ pk.length
  tag : ∀ k m y, Gives H (mac k m) y → y.length = num(digestBytes)
  again : ∀ pk r l ck sh, Gives H (S.validate pk (some r)) (l, some ck) → Gives H (short pk) (some sh) →
    ∃ l' ck', Gives H (S.stored sh r) (l', some ck') ∧ S.cref ck' = r
  binds : ∀ pk r r' l l' ck ck', Gives H (S.validate pk (some r)) (l, some ck) → Gives H (S.validate pk (some r')) (l', some ck') →
    r = r'
  bindsShort : ∀ sh r r' l l' ck ck', Gives H (S.stored sh r) (l, some ck) → Gives H (S.stored sh r') (l', some ck') →
    S.cref ck = r → S.cref ck' = r' → r = r'

/-- In a model that is an average over functions that meet `Keeps`, with consistent lists, a skew of an hour and calls that
cost less than 2^63 in all, `coarse` over the simulator of IndGame.lean is the ideal client with its simulator, and `split`
is zero. -/
def Refines : Prop := ∀ {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Model Q R} {Leak}
  {S : Scheme Q R Leak} (X : S.ClientSim) {good} {Λ} (F : Feed Λ) l D P k ok code short mac w o (A : Game M Λ Bool) m,
  M.Pointwise good → (∀ H, good H → Keeps X mac short H) → Consistent F D P k ok w o → l.skew = 3600 → Calls A cost m → m < 2 ^ 63 →
  simulated l 300 (fun _ => True) k X code short mac (coarse F l D P ok A) = idealized F l D P k ok X code short A ∧
    split l 300 (fun _ => True) k X code short mac (coarse F l D P ok A) = 0

/-- For every simulator and every `P` of at least 86400, the games `exchanged` and `single` do not depend on their bit,
and `spread` always gives false. -/
def Facts : Prop := ∀ {Q : Type} {R : Q → Type} {M : Model Q R} {G RG} {Λ} (F : Feed Λ) l D P k (Y : Simulation M G RG), 86400 ≤ P →
  (∀ A : M.Adv _ _ Bool, Y.play F l D P k (exchanged Λ D P false A) = Y.play F l D P k (exchanged Λ D P true A)) ∧
  (∀ A : M.Adv _ _ Bool, Y.play F l D P k (single Λ D P false A) = Y.play F l D P k (single Λ D P true A)) ∧
  ∀ A, Y.play F l D P k (spread D P k A) = (fun _ => false) <$> Y.play F l D P k (spread D P k A)

end Sylvanite.Tok.Desk
