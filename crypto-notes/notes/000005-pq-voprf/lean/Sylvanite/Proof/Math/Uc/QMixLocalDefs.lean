import Sylvanite.Spec.Uc.QMix
import Sylvanite.Proof.Math.Final.Core
/-! What the localisation of foreign hash inputs asks of a scheme. -/
namespace Sylvanite.Final.Uc
variable {Q : Type} {R : Q → Type} {Leak α : Type}

/-- The result does not depend on the answers in `p`. -/
def Deaf (p : Q → Prop) (c : Comp Q R α) : Prop :=
  ∀ H H' : ∀ q, R q, (∀ q, ¬ p q → H q = H' q) → c.eval H = c.eval H'

/-- Parties whose keys have listed references do not read foreign inputs. `Ok l` holds of the sessions under such keys. -/
structure Avoid (S : Scheme Q R Leak) (fgn : List Bytes → Q → Bool)
    (Ok : List Bytes → S.St → Prop) : Prop where
  keyGen : ∀ s, Deaf (fun q => ∃ l, fgn l q) (S.keyGen s)
  upkeep : ∀ l sk, S.ref sk ∈ l → Deaf (fgn l ·) (S.upkeep sk)
  blindEval : ∀ l sk t r, S.ref sk ∈ l → Deaf (fgn l ·) (S.blindEval sk t r)
  evaluate : ∀ l sk t x, S.ref sk ∈ l → Deaf (fgn l ·) (S.evaluate sk t x)
  verify : ∀ l sk t x y, S.ref sk ∈ l → Deaf (fgn l ·) (S.verify sk t x y)
  validate : ∀ l pk r, Deaf (fgn l ·) (S.validate pk r)
  stored : ∀ l sh r, Deaf (fgn l ·) (S.stored sh r)
  blind : ∀ l ck t xs, S.cref ck ∈ l → Deaf (fgn l ·) (S.blind ck t xs) ∧
    ∀ H a o, May H (S.blind ck t xs) (a, some o) → Ok l o.2
  finalize : ∀ l st r, Ok l st → Deaf (fgn l ·) (S.finalize st r) ∧
    ∀ H o, May H (S.finalize st r) o → Ok l o.2
  pinned : ∀ H pk r a ck, May H (S.validate pk (some r)) (a, some ck) → S.cref ck = r
  pinnedShort : ∀ H sh r a ck, May H (S.stored sh r) (a, some ck) → S.cref ck = r

variable [DecidableEq Q] {S : Scheme Q R Leak} (I : Inside S)

/-- The same client with no table. -/
@[reducible] def Inside.plain : Inside S := { I with foreign := fun _ _ => false }

/-- The state without its table. -/
def Inside.drop (s : I.State) : I.plain.State :=
  ⟨s.live, s.labels, s.held, s.sessions, s.loads, s.starts, s.valid, s.rejected, s.patch, [], s.early,
    s.asked⟩

end Sylvanite.Final.Uc
