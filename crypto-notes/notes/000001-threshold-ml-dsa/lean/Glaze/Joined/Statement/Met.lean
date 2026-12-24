import Glaze.Joined.Statement.Wired
import Glaze.Joined.Statement.DriverWire
/-! # The joined form: the premises hold together on each row

`TestsMet` of `Statement/List` leaves out the test of the specification on the length of the key, and its proof deals the key zero. `KeyTestsMet` adds this test, which acts on the recentred rows 212 to 214.
`Together` meets the premises of the closed bounds on one setting for each row, and has an honest network sign in their games. No size of `R` and no rate of signing is shown. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Finset hiding image
open MoulinUnaided.EngineWire (Suite)

/-- The test on the key of a recentred class: on each part the squared length is at least half its mean. -/
def LongKey {ρ : Row} (d : Deal ρ) : Prop := ρ.α₀ ≠ none →
  256 * 5 * ⌊1000 * ρ.width.1⌋ ^ 2 / 20000 ≤ ∑ i, d.secret.1 i ^ 2 ∧ 256 * 6 * ⌊1000 * ρ.width.2⌋ ^ 2 / 20000 ≤ ∑ i, d.secret.2 i ^ 2
/-- The further tests of `Statement/List` with this one. -/
def Listing.allTests {ρ : Row} (L : Listing ρ) (d : Deal ρ) : Prop := L.tests ρ.cut d ∧ LongKey d
/-- **The tests can be met with the test on the key**, which the key zero fails on the rows 212 to 214. -/
def KeyTestsMet : Prop := (∀ ρ ∈ rows, ∀ L : Listing ρ, L.Checks → ∀ heavy, ∃ R, (L.setting ρ.cut L.allTests heavy).Sound R) ∧
  ∀ L ∈ lines, L.number ≠ 211 → ∀ d : Deal L.toRow, LongKey d → d.secret ≠ 0
/-- **The premises hold together.** Each line has a list, a rate, starting values, tables, a set of `T - 1` parties and primitives with tags of 256 bits, at the caps on attempts and answers. In this setting
a pool of one block on the line signs with a positive chance, on ideal channels and on real messages. -/
def Together : Prop := ∀ L ∈ lines, ∃ ρ ∈ rows, ∃ l : Listing ρ, l.Checks ∧ lineAt ρ L.number = L ∧ ∃ R reciprocal root, Starts reciprocal root ∧
  let Γ := l.written ρ.cut l.allTests
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 ∧ (∀ q qM, Γ.Specified (.proved R (2 ^ 72) (2 ^ 64) q qM)) ∧
  (∃ P, Γ.Tabled P .printed (2 ^ (-44.4 : ℝ)) (2⁻¹ ^ 94) ∧ sampling P .printed = coded Γ.line reciprocal root) ∧ Nonempty (PieceSet ρ) ∧
  (∀ [OnEngine.Cap] C, ∃ Φ : Suite (OnEngine.setup Γ C), Fintype.card Φ.Tag = 2 ^ 256) ∧
  ∃ (J : Job Γ) (last : Party ρ), J.B.row = L.number ∧ J.B.blocks = 1 ∧ ∀ oneKey d kept, 0 < d →
    0 < drivenSigns (OnEngine.driver Γ ∅ ρ.N) J oneKey d (2 ^ 72) (2 ^ 64) kept last ∧
    ∀ [OnEngine.Cap] (Φ : Suite (OnEngine.setup Γ ∅)), 0 < drivenSigns (OnEngine.Wire.driver Φ ρ.N) J oneKey d (2 ^ 72) (2 ^ 64) kept last

end Glaze.Game.Joined
