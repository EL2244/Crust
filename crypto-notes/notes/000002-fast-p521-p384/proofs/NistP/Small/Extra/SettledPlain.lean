import NistP.Small.Extra.PlainClaims
import NistP.Small.Extra.Settled
/-! # verify_even and check_claim over the portable machine, with shorten (statement) -/
namespace NistP.Small.Extra
open Classical Isa NistP.Edge NistP.Edge.Sym Text
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p} {R : C.S} {P : Program} {a n : ℕ}

/-- The status is 0 exactly for valid signatures and true claims. -/
def JudgesPlain (C : Curve) (D : Dump) (X : Format C.p) (P : Program) (a n : ℕ) : Prop :=
  ∀ ι m h r s, Given C D.consts ι a n m h r s → AnswersPlain C X P (claimForm D a n) (plainGiven D (claimGiven D a n)) ι (· = [[if Accepts C a m h r s then 0 else 1]])

/-- STATUS: what holds if shorten does its part, and with the test in it, holds of the text as it is. -/
theorem DecidesPlain.judges (h : DecidesPlain C D R X (asserting P) a n) (ok : shortening C D P = true) : JudgesPlain C D X (helped P) a n := by
  intro ι m d r s I Y mem args w ld In pw giv
  obtain ⟨sh, _, e⟩ := shortens_of (R := R) (X := X) ok Y
  obtain ⟨o, c, q⟩ := h ι m d r s I Y _ sh mem args w ld In pw giv
  have zero : (claimForm D a n).bytes = 0 := by unfold claimForm; split <;> rfl
  exact (asserted e c).mono fun _ _ ⟨a, b, y, k, z⟩ => ⟨a, b, y, ⟨_, k ▸ zero ▸ q, rfl⟩, z⟩

end NistP.Small.Extra
