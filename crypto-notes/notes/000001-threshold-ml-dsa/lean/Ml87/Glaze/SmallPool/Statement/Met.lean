import Ml87.Glaze.Joined.Statement.Met
import Ml87.Glaze.SmallPool.Statement.Wired
-- At the constants of ML-DSA-87.
/-! # Glaze on a pool of squares: signing under a named key, and the premises together

The events of `Signs` in `Statement/Secure` and `Wired` name no key. `SignsKeyed` names it, and `Together` meets the premises of the closed bounds on the setting, not those on the counts of an adversary, for each row, and has an honest network sign on squares
with the dealer on seeds. The other limits of the honest run hold: one pool, nobody corrupt, exact draws. No size of `R` and no rate of signing is shown. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Finset hiding image
open MoulinUnaided.EngineWire (Suite)

/-- **The protocol signs under the key of each deal that passes**, with each matrix that has even cosets, on each served task, on the engine and on its real messages, with both dealers. -/
def SignsKeyed : Prop := ∀ (Γ : Setting) a r oneKey d Qa Qs kept (J : Job Γ) last R, 0 < d → Γ.OnLines → Γ.R = .spec → Γ.Sound R → J.B.file.length = 619072 →
  J.Fits Qa Qs → 0 < J.B.blocks → last ∈ J.S → Γ.ρ.N ≤ r → J.B.row < 256 →
  let Both {S : Session Γ} (D : S.Driver) := SignsDirect D J Qa Qs kept last ∧ SignsUnderEach D J oneKey d Qa Qs kept last
  (Served (task (C := ∅) a J.S J.B) → Both (driver Γ ∅ a r)) ∧ ∀ [Cap] (Φ : Suite (setup Γ ∅)), Served (task (C := ∅) a J.S J.B) → Both (Wire.Squares.driver Φ a r)
/-- **The premises hold together.** Each line has a list, a rate, starting values, tables, a set of `T - 1` parties and primitives with tags of 256 bits, at the caps on attempts and answers. In this setting
a pool of one block on the line, with a shape that is accepted, signs with a positive chance under the key of each such matrix and deal, on ideal channels and on real messages. -/
def Together : Prop := ∀ L ∈ lines, ∃ ρ ∈ keys, ∃ l : Listing ρ, l.Checks ∧ L.number ∈ l.numbers ∧ lineAt ρ L.number = L ∧ ∃ R reciprocal root, Starts reciprocal root ∧
  let Γ := l.written (madeCut ρ) l.allTests
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 ∧ (∀ q qM, Γ.Specified (.proved R (2 ^ 72) (2 ^ 64) q qM)) ∧
  (∃ P, Γ.Tabled P .printed (2 ^ (-44.4 : ℝ)) (2⁻¹ ^ 94) ∧ sampling P .printed = Joined.coded Γ.line reciprocal root) ∧ Nonempty (PieceSet ρ) ∧
  (∀ [Cap] C, ∃ Φ : Suite (setup Γ C), Fintype.card Φ.Tag = 2 ^ 256) ∧
  ∃ (J : Job Γ) (last : Party ρ) (x : Shape), J.B.row = L.number ∧ J.B.blocks = 1 ∧ x.Accepted (request J.B) ∧ ∀ oneKey d kept, 0 < d →
    SignsUnderEach (driver Γ ∅ x.number ρ.N) J oneKey d (2 ^ 72) (2 ^ 64) kept last ∧
    ∀ [Cap] (Φ : Suite (setup Γ ∅)), SignsUnderEach (Wire.Squares.driver Φ x.number ρ.N) J oneKey d (2 ^ 72) (2 ^ 64) kept last

end Glaze.Game.Joined.OnEngine.Squares
