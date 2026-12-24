import Refine.Frazil.Statement.Profile
/-! # The lengths and ranges of what a batch gives -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine
open frazil.profile (Profile)

/-- The list has n words, each under m. -/
def Sized {ty : UScalarTy} (n m : ℕ) (l : List (UScalar ty)) : Prop := l.length = n ∧ ∀ x ∈ l, x.val < m
/-- n in two rounds, and 0 in three. -/
def ifTwo (p : Profile) (n : ℕ) : ℕ := open Classical in if Three p then 0 else n

/-- What Commit reads of attempt a at holder j, under the turn τ. -/
structure FitNonce (p : Profile) (j τ a : ℕ) (x : items.Nonce) : Prop where
  slot : x.slot.val = a % p.slots.val
  points : ∀ i < 2, Sized (deg p * places i) (2 ^ ringBits p i) (x.x.val[i]!).val
  mask : Sized 1280 q x.mask.val
  own : Sized (if (garblers p τ a).testBit j then ifTwo p 52 else 0) (M₀ p) x.own.val
structure FitAttempt (p : Profile) (x : items.Attempt) : Prop where
  packed : Sized (bundles p) q x.packed.val
  u : Sized 256 (m₀ p) x.u.val
  gamma : Sized (ifTwo p 128) (M₀ p) x.gamma.val
  labels : Sized (ifTwo p (52 * (late p + 1))) (M₀ p) x.labels.val
/-- A kit with n verdict bits. -/
structure FitKit (p : Profile) (n : ℕ) (x : items.Kit) : Prop where
  slot : x.slot.val < p.slots.val
  mask : x.mask.val < m₀ p
  bits : Sized n (2 ^ deg p) x.bits.val
/-- What holder j holds at the pass of a batch. -/
structure FitMade (p : Profile) (j : ℕ) (m : items.Made) : Prop where
  order : Admits p m.order
  nonces : m.nonces.val.length = m.order.attempts.val ∧ ∀ a (h : a < m.nonces.val.length), FitNonce p j m.order.turn.val a m.nonces.val[a]
  attempts : m.attempts.val.length = m.order.attempts.val ∧ ∀ x ∈ m.attempts.val, FitAttempt p x
  kits : m.kits.val.length = madeKits p m.order ∧ ∀ y (h : y < m.kits.val.length),
    FitKit p (cells p) m.kits.val[y] ∧ m.kits.val[y].slot.val = y % p.slots.val
  steps : Sized (ifTwo p (52 * p.n.val)) (M₀ p) m.steps.val ∧ Sized (ifTwo p 52) (M₀ p) m.own_step.val

end Refine.Frazil
