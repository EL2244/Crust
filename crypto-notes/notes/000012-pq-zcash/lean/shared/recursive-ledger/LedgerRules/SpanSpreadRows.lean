import LedgerRules.SpanRowTable
import LedgerRules.SpanMaskedSealSpread
/-! The test of the spread table: release tests of spread-S images, and the branch records with au = spread. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits TowerProofs.ByteImages.FTwoLanes
variable {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l : List (Ln3 σ τ ρ)} {g : TowerProofs.Rows.D → Option Crt} {ex : TowerProofs.Rows.D → Ex} {m : PS W4} {cap cbLn : ℕ} {L : Lim}
variable (b l g ex m cap cbLn L) in
def mixRows : Bool := mixOkS b l g && (rowsOk b l ex m cap .spread cbLn L.body && (tableOf b l ex m cap).live)
/-- the premises of span_mixS, rows_at and rows_strand -/
theorem mixRows_ok (o : mixRows b l g ex m cap cbLn L = true) : mixOkS b l g = true ∧ rowsOk b l ex m cap .spread cbLn L.body = true ∧ (tableOf b l ex m cap).live = true := by simpa only [mixRows, Bool.and_eq_true, decide_eq_true_eq] using o
end CompiledCircuits.Cfg
