import Refine.SeedEngine.Statement.Runs
import Refine.SeedEngine.Statement.Spread
/-! # The cap on rounds, and a string from dealer to holder -/
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Rust seed_engine Batch

/-- **Each plan of finish has under 65,535 rounds,** so that rounds and Verdict have distinct numbers of two bytes. The rules on plans do not hold
this cap, and on built programs the early tests of finish on it change no result. -/
def Capped : Prop := ∀ c, (∀ P ∈ Build.finish c, rounds P < 65535) ∧ (∀ P ∈ Spread.finish c, rounds P < 65535) ∧ ∀ P ∈ Full.finish c, rounds P < 65535
/-- **take passes on what sent gives** for dealt keys on all sets with no seal. On sealed keys sent gives nothing (Seal.Forms). -/
def Delivered : Prop := Words64 → ∀ k d, Fit k → k.origin = .Dealt d → ∃ z, keys.Keys.sent k = .ok (some z) ∧
  ∃ k', keys.take k.terms k.me d (.from [] (by simp)) z.val.deref = .ok (.Ok k') ∧ k'.«seal» = none ∧ sentForm k' = sentForm k

end Refine.SeedEngine
