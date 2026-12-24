import NistP.Small.Extra.Claims
import NistP.Small.Extra.Shorten
/-! # verify_even (12) and check_claim (13), with shorten (statements) -/
namespace NistP.Small.Extra
open Classical Isa NistP.Edge NistP.Edge.Sym Text
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p} {R : C.S} {P : Program} {a n : ℕ}

/-- Over the assembly, the status is 0 exactly for valid signatures and true claims. -/
def Judges (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (a n : ℕ) : Prop :=
  ∀ ι m h r s, Given C D.consts ι a n m h r s → Answers C D R X P (claimForm D a n) (claimGiven D a n) ι (· = [[if Accepts C a m h r s then 0 else 1]])

def shortening (C : Curve) (D : Dump) (P : Program) : Bool := reads P && D.consts.bits == C.bits && C.bits ≤ 570

theorem shortens_of (ok : shortening C D P = true) (Y) : Shortens C R X (asserting P) Y (3 * D.consts.across) (onWords (3 * D.consts.across)) ∧ ∃ F, P.funcs.lookup "curve.c:shorten" = some F := by
  simp only [shortening, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  have := C.bits_large
  rw [Consts.across, ok.1.2]
  refine ⟨⟨shortens ok.1.1 (by omega) (by omega) rfl, short_means ((C.n_lt_p.trans C.p_upper).trans_le (Nat.pow_le_pow_right two_pos (by omega)))⟩, ?_⟩
  obtain ⟨g, -, k⟩ := List.any_eq_true.1 ok.1.1
  exact Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).1).1

/-- STATUS: what holds if shorten does its part, and with the test in it, holds of the text as it is. -/
theorem Decides.judges (h : Decides C D R X (asserting P) a n) (ok : shortening C D P = true) : Judges C D R X (helped P) a n := fun ι m d r s I Y f J control O mem args w ld In pw giv =>
  let ⟨sh, _, e⟩ := shortens_of ok Y; let ⟨o, out, c, q⟩ := h ι m d r s I Y f J control _ O sh mem args w ld In pw giv; ⟨o, out, asserted e c, q⟩

end NistP.Small.Extra
