import Common.Oracle
import Common.Dist

/-! # Pingo: values from seeds

A signer set has `T` signers. For each set `U` of `f` signers, the signers outside `U` hold a common seed. A *shared value* is
a sum of one *piece* for each such set, and each signer turns the pieces that it holds into a point of a polynomial of degree
at most `f` with the value at 0 (Cramer, Damgård and Ishai, TCC 2005). No message is sent. This file holds the definitions that
all other files of the folder share. The field is free: the check of scores works modulo `P = 2^255 - 19` (`Folding/Prime` shows
that it is prime), and the engine for the coins in the fields with `2^8` and `2^256` elements.

The definitions carry no bound, so each claim states its own. The design asks `2 f + 1 ≤ T ≤ 17`, at most `f` corrupt parties among
all `N`, `f + 1 ≤ T' ≤ T` active signers and `T - f ≤ N - T' + 1`. A coalition `C` is a set of places in the signer set, and nothing is
hidden from more than `f` places. Pieces are one free list for a signer set. That honest holders read one seed, that seeds of
honest groups are unseen, and that one seed under distinct inputs gives independent pieces, are taken as given here. `proofs/pingo-keys.md` proves the first two
(K1 and K3), and Game 2 of `proofs/pingo.md` brings the third (P3). The game in `Statement/Protocol` indexes its tapes by groups of parties. A value sums 24,310
pieces at `T = 17`, and
the count grows as a binomial. -/
noncomputable section
namespace Pingo
open Finset Function Classical

/-- The points of `T` signers in a field: distinct and not zero. -/
structure Places (T : ℕ) (F : Type) [Field F] where
  x : Fin T → F
  inj : Injective x
  ne : ∀ j, x j ≠ 0

/-- The sets of `f` signers among `T`. The seed of `U` is held by the signers outside `U`. -/
abbrev Sets (T f : ℕ) := {U : Finset (Fin T) // #U = f}

variable {T f : ℕ} {F : Type} [Field F]

/-- The value of a list of pieces: their sum. -/
def value {R : Type} [AddCommMonoid R] (p : Sets T f → R) : R := ∑ U, p U

/-- The pieces of a value that is *known to* `i`: it is drawn over the sets without `i` only. -/
def without {R : Type} [Zero R] (i : Fin T) (p : Sets T f → R) : Sets T f → R := fun U => if i ∈ U.1 then 0 else p U

/-- A set is *hidden* from the coalition `C` if it holds `C`, so that no member of `C` has its seed. -/
def Hidden (C : Finset (Fin T)) (U : Sets T f) : Prop := C ⊆ U.1

namespace Places
variable (π : Places T F)

/-- The value at `z` of `φ_U`, the polynomial of degree `#U` with the value 1 at 0 and zeros on `U`. -/
def phi (U : Finset (Fin T)) (z : F) : F := ∏ u ∈ U, (π.x u - z) / π.x u

/-- The point of signer `j`, which reads only the pieces of the sets without `j`. -/
def point (p : Sets T f → F) (j : Fin T) : F := ∑ U with j ∉ U.1, π.phi U.1 (π.x j) * p U

/-- `L_j`, the weight of point `j` in interpolation at 0 from all `T` points. -/
def weight (j : Fin T) : F := ∏ l ∈ univ.erase j, π.x l / (π.x l - π.x j)

/-- The points `y` of the signers in `S` lie on one polynomial of degree at most `d` with the value `v` at 0. This
fixes `v` only if `d < #S`, and it holds for all `y` and `v` if `#S ≤ d`. -/
def Shares (S : Finset (Fin T)) (d : ℕ) (y : Fin T → F) (v : F) : Prop :=
  ∃ g : Polynomial F, g.degree ≤ d ∧ g.eval 0 = v ∧ ∀ j ∈ S, g.eval (π.x j) = y j
end Places

/-- `P`, the prime of the check. -/
abbrev prime : ℕ := 2 ^ 255 - 19

end Pingo
