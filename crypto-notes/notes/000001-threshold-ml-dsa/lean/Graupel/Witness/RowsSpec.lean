import Graupel.Proof.WeightsSpec
import Graupel.Statement.Problems
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Commitments
import Shared.Circuit.Base1Graupel
/-! # Graupel: what the two problems on the table hold, and controls -/
noncomputable section
namespace Graupel.RowWitness
open Classical Function Common

/-- A key-switching row under sk encrypts a multiple of sk ^ 2 or of an image of sk. -/
def switching (r : Row) : Bool := match r.kind with | .square | .moved _ => true | _ => false
def seeded (r : Row) : Bool := match r.kind with | .seed _ => true | _ => false
/-- Of the 42 rows, 33 are key-switching rows, whose payloads depend on sk. The other nine encrypt 0. Errors have width
3.2 on three rows and 4.53 on the others. -/
def Payloads : Prop := rowsUnderSk.length = 42 ∧ rowsUnderSk.countP switching = 33 ∧ rowsUnderSk.countP seeded = 3 ∧
  (∀ r, Row.width r = if seeded r then 3.2 else 4.53) ∧ ∀ i : Fin rowsUnderSk.length,
    if switching rowsUnderSk[i] then ∃ sk sk', payloadSk (sk, 0) 0 0 i ≠ payloadSk (sk', 0) 0 0 i
    else ∀ sk, payloadSk (sk, 0) 0 0 i = 0
/-- The rows with the seed rows struck out. -/
def offSeeds (y : rowsSk.R) : rowsSk.R := fun i => if seeded rowsUnderSk[i] then 0 else y i
/-- Off the seed rows, the real rows of the circular problem are the dealer's rows for the signing key 0 and Γ = 0,
whatever the seed values w are. -/
def Dealt : Prop := ∀ sk w, (circularRows.samples true sk (payloadSk (sk, 0) 0 0)).map (Prod.map offSeeds offSeeds) =
  (rowsSk.samples true (sk, w) (payloadSk (sk, w) 0 0)).map (Prod.map offSeeds offSeeds)

/-- The same rows with no errors. -/
abbrev noiseless (T : Rows) : Rows := { T with noise := pure 0 }
/-- The test b₁ a₂ = b₂ a₁ on two rows (a₁, b₁) and (a₂, b₂), which first and second read. -/
def crossTest {A S : Type} [CommRing S] (first second : A → S) : Prog Unit (fun _ => A × A) Bool :=
  (fun y : A × A => decide (first y.2 * second y.1 = second y.2 * first y.1)) <$> call ()
/-- With no errors, the test on the first two samples breaks the problem under the opening key. -/
def OpeningControl : Prop := 1 / 4 ≤ advantage
  (fun real => oracleGame 1 openingRows.secret fun ok _ => (noiseless openingRows).samples real ok 0) (crossTest (· 0) (· 1))
/-- Row i, read modulo M. -/
def readRow (M : ℕ) (i : Fin rowsUnderSk.length) (y : rowsSk.R) := RingSk.reduce M (y i).out
/-- With no errors, the test on two rows breaks the circular problem. Two rows with one modulus that encrypt 0 serve. -/
def CircularControl : Prop := ∃ M i j, 1 / 4 ≤ advantage
  (fun real => oracleGame 1 circularRows.secret fun sk _ => (noiseless circularRows).samples real sk (payloadSk (sk, 0) 0 0))
  (crossTest (readRow M i) (readRow M j))
end Graupel.RowWitness
