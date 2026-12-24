import Refine.Serac.Statement.Release
import Refine.Serac.Statement.Seal
/-! # The lengths of a holder's messages

Each message has the length that the coordinator tests (sections 4 and 6 of specs/serac.md). -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine
open Refine.NunatakCores (block)

/-- **Lengths.** Stage, Mask and the tags add up to the bytes of the last stage. A seal adds the bytes of its tags. -/
def Lengths : Prop := ∀ (sh : key.Share) layer S d, let p := sh.group.profile; let j := sh.me.val
  FitShare sh → Signs p j S →
  (∀ i b, (sealMessage sh layer S d i b).length = sealBytes p i + b.length) ∧
  (∀ a, sealBytes p 0 + (topMessage sh layer S d a).length = sentBytes p (blocks p S) 0 j) ∧
  (∀ s rest, rest.length = block p.cores → ∀ b ∈ stageMessage sh layer S d s rest, b.length = (opened (blocks p S) j * 23 + 7) / 8) ∧
  (∀ point, ∀ b ∈ maskMessage sh layer S d point, b.length = 7) ∧
  (∀ c a, ∀ x ∈ tagsMessage sh layer S d c a, x.1.length = 64 * (T p - 1)) ∧
  (∀ s a rest point κ σ, FitAttempt p a → ∀ b ∈ releaseMessage sh layer S d s a rest point κ σ,
    b.length = sentBytes p (blocks p S) (stages p + 1) j) ∧
  ∀ (κ : items.Kit) kit, κ.signers.val = S → (∀ nonce c D β u, ∀ b ∈ openMessage sh layer κ kit d nonce c D β u, b.length = 69) ∧
    ∀ reply e z, z.length = 1280 → ∀ b ∈ answerMessage sh layer κ kit d reply e z, b.length = answerBytes (T p)

end Refine.Serac
