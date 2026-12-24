import Nunatak.Engine.Proof.Laws.Data
/-! # Names for the law at delivery

At delivery the view fixes the top parts of the fresh nonces and the values `η` of the plan's attempts, given the low parts
and the attempt pieces. The drawn values that the view does not read (the top parts of the other nonces and the `η` of the
other attempts) stay uniform. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local Slot Dealt)

variable {F : Field₂} {M : EtaMac}

/-- The coordinates of the nonce side past the plan's fresh nonces. -/
abbrev NonceRest (S : Setting F M) := {kc : Fin cap × Fin 1280 // ¬ kc.1.val < S.rq.plan.fresh}
/-- The coordinates of the commitment side past the plan's attempts. -/
abbrev CommitRest (S : Setting F M) := {ac : Fin cap × Fin 1536 // ¬ ac.1.val < S.rq.plan.attempts.length}

namespace Setting
variable (S : Setting F M)

/-- The drawn values that the view does not read: the top parts past the fresh nonces and the `η` past the attempts. -/
abbrev Unread := (NonceRest S → Fin 8) × (CommitRest S → ZMod 16)
/-- The drawn values that the view reads, with all halves: the top parts of the fresh nonces, the `η` of the attempts,
and the halves of every coordinate. -/
abbrev Read := (NonceCoord S → Fin 8) × (CommitCoord S → ZMod 16) ×
  (Fin cap × Fin 1280 → Nunatak.Adder.Seed 19) × (Fin cap × Fin 1536 → Nunatak.Adder.Seed 18)

/-- The unread part of the drawn values. -/
def unreadOf (r : Drawn) : S.Unread := (fun kc => (r.1 kc.1).1, fun ac => (r.2 ac.1).1)
/-- The read part of the drawn values. -/
def readOf (r : Drawn) : S.Read :=
  (fun kc => (r.1 kc.1).1, fun ac => (r.2 ac.1).1, fun kc => (r.1 kc).2, fun ac => (r.2 ac).2)

/-- What the corrupt signer sees of the adder, for a fixed part and drawn values. -/
def seen (e : ZMod (8 * q) ≃ Fin q × Fin 8) (f : Free) (t : List (Opening .commit)) (r : Drawn) :
    ((s : Side) → Halves s) × (Fin S.total → Opening .commit) :=
  (S.viewDealt (build e 0 f r : Hidden M), S.halves (build e 0 f r) t)

/-- The three pieces of fresh nonce `k` when the hidden nonce pieces are `x`. -/
def freshPieces (x : Fin cap → NoncePiece) (k : Fin cap) : Piece → NoncePiece :=
  fun L => (S.seeds (shell x 0 : Hidden M) L S.sid).nonce k

/-- The top part that gives a coordinate of a fresh nonce its rounding, from the low part `ξ` there: the unique one if it
exists (it always does). -/
def topFor (e : ZMod (8 * q) ≃ Fin q × Fin 8) (g : Fin cap → Vec 5 (ZMod 8)) (k : Fin cap) (c : Fin 1280) (ξ : Fin q) :
    Fin 8 :=
  if h : ∃ α : Fin 8, rnd 8 16 (S.freshPieces (fun _ _ => e.symm (ξ, α)) k 0 c) (S.freshPieces (fun _ _ => e.symm (ξ, α)) k 1 c)
      (S.freshPieces (fun _ _ => e.symm (ξ, α)) k 2 c) = g k c then h.choose else 0

/-- The hidden nonce pieces at delivery, from the low parts `ξ` and the unread top parts: the top part of each coordinate
of a fresh nonce is the one that gives its rounding. -/
def nonceAt (e : ZMod (8 * q) ≃ Fin q × Fin 8) (g : Fin cap → Vec 5 (ZMod 8)) (ξ : Fin cap → Fin 1280 → Fin q)
    (u : NonceRest S → Fin 8) : Fin cap → NoncePiece := fun k c =>
  e.symm (ξ k c, if h : k.val < S.rq.plan.fresh then S.topFor e g k c (ξ k c) else u ⟨(k, c), h⟩)
/-- **The signing fields fit a delivered view**: the fresh nonces have the roundings `g`, the tags under the fields' keys are
`U`, and each attempt of the plan has the masked high bits `w`. -/
def Fits (g : Fin cap → Vec 5 (ZMod 8)) (U : Tags M) (w : Fin cap → Eta) (f : Fields M) : Prop :=
  (∀ k : Fin cap, k.val < S.rq.plan.fresh → gOf (S.freshPieces f.nonce k) = g k) ∧ S.tags (f, 0) = U ∧
    ∀ a : Fin cap, a.val < S.rq.plan.attempts.length → S.w1At (shell f.nonce f.attempt) a + f.eta a + S.ownEta a = w a

/-- **The kernel is the conditional law** of uniform signing fields given that they fit the view. -/
def KernelGiven (F : Field₂) (M : EtaMac) : Prop := ∀ (S : Setting F M) (g : Fin cap → Vec 5 (ZMod 8)) (U : Tags M)
  (w : Fin cap → Eta), (∃ f, S.Fits g U w f) → S.kernel g U w = given (unif (Fields M)) (S.Fits g U w)
end Setting
end Nunatak.Engine.Laws
