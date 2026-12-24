import Sylvanite.Proof.Impl.ReduceChain
import Sylvanite.Proof.Impl.ReduceGuessPriced
import Sylvanite.Proof.Impl.ReduceCacheSuites
import Sylvanite.Proof.Impl.ReduceForgerSteps
import Sylvanite.Proof.Impl.ReduceVictimSteps
/-!
The prices of the chain, from the proved step counts and fixed constants. Also a bound of 2 ^ 11 on the per-byte price
of the guess, and the context of a suite.
-/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Impl.Chain
open Cost Final

def prices : Prices := ⟨Cache.nums, Guess.steps, Guess.hashes, Guess.hashed, Guess.perByte, 2 ^ 11, Forger.nums,
  Victim.nums, 2 ^ 58, 2 ^ 13, 2 ^ 17, 2 ^ 39, 2 ^ 33⟩

theorem each_le (k) : Guess.perByte k ≤ 2 ^ 11 := by unfold Guess.perByte; split <;> norm_num

theorem context_of {s : params.Suite} {cx} (h : suites.suite s.id = .ok (some s))
    (e : params_ctx.Ctx.new s = .ok cx) : api.context s.id = .ok (some cx) := by simp [api.context, h, e]

end Sylvanite.Impl.Chain
