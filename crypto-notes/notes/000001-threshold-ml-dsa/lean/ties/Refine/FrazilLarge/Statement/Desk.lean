import Refine.FrazilLarge.Statement.Coordinator
/-! # Two rules of the coordinator

They speak of the specification, which Statement.Coordinator ties to the code call by call. -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open Fips204 (ml65 real verifyMu)
open Refine.Mldsa (used)

/-- The free coins are those of the free attempts, and a list has one position and the coin of its attempt. -/
def Paired (b : Board) : Prop := b.schedule.1 = 1 ∧ b.coins = b.attempts.map (·.1) ∧ ∀ f ∈ b.run, f.positions.map (·.1) = [f.coin]
/-- **With no chain a list is named by its attempt,** from new on. -/
def Pairs : Prop := ∀ g : key.Group, g.profile.chain = false → Paired (fresh g.profile) ∧ ∀ b, Paired b →
  Paired (b.resume g).2 ∧ (∀ S ctx M, Paired (b.begin g S ctx M).2) ∧ (∀ m, ∀ x ∈ b.round g m, Paired x.2) ∧ (∀ m, Paired (b.committed g m).2) ∧
  Paired (b.abandon g) ∧ Paired b.fail ∧ (∀ γ, Paired (b.unload g γ)) ∧ (∀ l, Paired (b.prune g l)) ∧ (∀ l, Paired (b.pay l).2) ∧
  (∀ w, Paired { b with schedule := (1, w) }) ∧ (∀ p, Paired { b with next := p }) ∧ (∀ x, Paired { b with work := x }) ∧
  Paired { fresh g.profile with counts := b.counts, schedule := b.schedule, taken := b.taken, next := b.next }
/-- **A signature that is given passes Verify,** on the public key and on μ of the message in work. -/
def Verifies : Prop := ∀ g (b : Board) m sig b', b.round g m = some (.ok (.signed sig), b') →
  ∃ S μ, b.task = some (S, μ) ∧ verifyMu ml65 real used (bytes g.pk.val) μ sig = some true

end Refine.FrazilLarge.Desk
