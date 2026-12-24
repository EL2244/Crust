import Refine.Serac.Statement.Attempts
import Refine.Serac.Statement.Party
/-! # What a batch of attempts leaves -/
noncomputable section
namespace Refine.Serac.Attempts
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine
open Refine.NunatakCores (lists)
variable [X : serac.Ext]

/-- The blocks and attempts of a pass have the form that the claims on the party ask for. -/
def Leaves : Prop := Words64 → ∀ sh b y (reply : Slice U8) (o : order.Order) τ names a, FitShare sh → Prepares sh b y →
  o.task = .Attempts τ names → o.signers = b.layout.signers → Sized sh.group.profile names.deref → y.carried = carries (lists names.val) →
  pass (made sh b.layout y) b.run reply = .ok (some a) →
  attempts.Batch.finish b sh reply ⦃ r => ∀ x, r = .Ok x → FitMade sh.group.profile sh.me.val o x ⦄

end Refine.Serac.Attempts
