import Adaptive.Statement.Masked
import Adaptive.Witness.Session

/-! A run of masked sessions, and a control past the bound on corruptions. -/

namespace Adaptive.Witness.Masked

open Adaptive.Masked Finset

abbrev Z := ZMod 5
/-- Two of two, with a nonce whose commitment shows its part of the response. -/
def two : Session.Setting 2 Unit Z Z Z Z where
  point i := (i.1 + 1 : ℕ)
  signers _ := Finset.univ
  core _ := 1
  commit x := x
  respond x := x
def msg : Option (ZeroSum.Out 2 Unit Z) → Z | some (.message x) => x | _ => 0
def o0 : Act 2 Unit Z Z := .opens () 0
def o1 : Act 2 Unit Z Z := .opens () 1
def ch : Act 2 Unit Z Z := .challenge () LinearMap.id
def a0 : Act 2 Unit Z Z := .answers () 0
def a1 : Act 2 Unit Z Z := .answers () 1

theorem w0 : Session.weight two () 0 = 2 := by
  have : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [Session.weight, two, Lagrange.basis, this, Lagrange.basisDivisor]
  decide
theorem w1 : Session.weight two () 1 = -1 := by
  have : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [Session.weight, two, Lagrange.basis, this, Lagrange.basisDivisor]

/-- A session can be played, and its masks cancel. With such a nonce the two sums give the secret, so secrecy is a
further step. -/
theorem played (s : Z) (t) :
    msg (real (d := 1) two s [ch, o1, o0] a0 t).response + msg (real (d := 1) two s [a0, ch, o1, o0] a1 t).response
      - msg (real (d := 1) two s [] o0 t).cover - msg (real (d := 1) two s [o0] o1 t).cover = s := by
  have h0 := w0
  have h1 := w1
  simp [real, step, steps, opening, answering, challenge, o0, o1, ch, a0, a1, ZeroSum.real, ZeroSum.book,
    ZeroSum.Book.step, ZeroSum.Book.MaySend, msg, commitment, response, nonce, h0, h1, ZeroSum.pad, Session.share,
    show two.signers () = Finset.univ from rfl, show ∀ x, two.commit x = x from fun _ => rfl,
    show ∀ x, two.respond x = x from fun _ => rfl, show two.point 0 = 1 from rfl, show two.point 1 = 2 from rfl]
  ring

theorem two_fits : Function.Injective two.point ∧ (∀ i, two.point i ≠ 0) ∧ 1 ≤ 1 ∧ 1 ≤ 2 ∧
    ∀ ℓ, (two.signers ℓ).card = 1 + two.core ℓ ∧ 1 < (two.signers ℓ).card := by
  refine ⟨by decide, by decide, by decide, by decide, fun _ => by simp [two]⟩

/-- With degree and bound both 1, a second corruption shows a share in the protocol, and the simulator has none. -/
theorem bound_needed (s : Z) :
    (∀ t, ∃ u x, (real (d := 1) two s [.corrupt 0] (.corrupt 1) t).state = some (.state (some u) x)) ∧
      ∀ t, ∃ x, (onTop two (Session.ideal (m := 1) (d := 1) two s) [.corrupt 0] (.corrupt 1) t).state =
        some (.state none x) := by
  refine ⟨fun t => ⟨_, _, rfl⟩, fun t => ?_⟩
  simp [onTop, shown, falls, Session.ideal, Session.simulator, Session.order, Session.nth]

end Adaptive.Witness.Masked
