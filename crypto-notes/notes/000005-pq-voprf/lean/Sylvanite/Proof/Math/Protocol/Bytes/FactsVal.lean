import Sylvanite.Spec.Lemmas.Math.Protocol.Bytes.FactsVal
import Sylvanite.Spec.Seeded
import Sylvanite.Spec.Val
import Sylvanite.Proof.Math.Oracle.Basic
/-! Values of the protocol's programs under fixed hash functions. -/
namespace Sylvanite
open _root_.Sylvanite.Comp
namespace Suite
variable {Q : Type} {R : Q → Type} {α T : Type} {H : ∀ q, R q}

variable {S : Suite} (H : ∀ q, S.R q)
@[simp] theorem val_liftCl (c : Comp S.cl.Q S.cl.R α) :
    (liftCl c).val H = c.val fun q => H (.inr (.inl q)) := val_subst _ _ _ (fun _ => rfl) c
end Suite

namespace Seeding
open Suite
section
variable {Q : Type} {R : Q → Type} {α T : Type} {H : ∀ q, R q} {c : T → Comp Q R (Option α)}

/-- Dropping the count gives `firstSome`. -/
theorem val_firstSomeN_snd (ts) :
    ((firstSomeN c ts).val H).map Prod.snd = (firstSome c ts).val H := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases e : (c t).val H with _ | _ | b
    · simp [firstSome, firstSomeN, e]
    · simp [firstSome, firstSomeN, e, ← ih, Function.comp_def]
    · simp [firstSome, firstSomeN, e]
end

variable {S : Suite} {Z : Seeding S} (H : ∀ q, Z.R q)

/-- The tape of Blind attempt `a`. -/
def blindTapeOf (rnd : Z.Sd) (kid : S.H.Kid) (tag : S.H.Tag) (inputs : S.Inputs)
    (a : Fin S.P.blindTries) : Z.BT :=
  H (.inr (.btape (H (.inr (.bseed a (H (.inr (.hedge rnd kid tag inputs))))))))

theorem val_blindN (ck tag inputs) (rnd : Z.Sd) : (Z.blindN ck tag inputs rnd).val H =
    (Z.blindOn ck tag inputs (List.ofFn (blindTapeOf H rnd ck.kid tag inputs))).val (induced H) := by
  have : (Z.blindTapes rnd ck.kid tag inputs).val H = some (blindTapeOf H rnd ck.kid tag inputs) := by
    rw [blindTapes, val_bind, val_extra, Option.bind_some, val_bind,
      val_forFin fun a => val_extra H (.bseed a _), Option.bind_some]
    exact val_forFin fun _ => rfl
  rw [blindN, val_bind, this, Option.bind_some, val_lift]

end Seeding
end Sylvanite
