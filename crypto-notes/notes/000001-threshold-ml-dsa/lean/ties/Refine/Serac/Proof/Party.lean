import Refine.Serac.Proof.Party.Sign
import Refine.Serac.Proof.Party.Batches
import Refine.Serac.Proof.Lengths
import Refine.Serac.Proof.Pool
import Refine.Serac.Proof.Pool.Counts
import Refine.Serac.Proof.Sign
import Refine.Serac.Proof.Answer
import Refine.Serac.Proof.Deposits
import Refine.Serac.Proof.Release
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
variable [X : serac.Ext]
instance givenClaims : Given := ⟨pools_holds, whole_holds, digests_holds, sends_holds, checks_holds, statistics_holds, deposits_holds,
  answers_holds, releases_holds, lengths_holds, fun W _ _ pl m w => pool_bytes_spec W pl m w⟩
theorem starts_holds : Starts := starts_of
theorem joins_holds : Joins := joins_of
theorem saltCounts_holds : SaltCounts := fun W P fresh b out P' f e s hs => by
  obtain ⟨⟨x, k⟩, ex, g⟩ := spec_imp_exists (SeedEngine.Proof.Sealed.salts_holds P.keys P.share.group.kid P.share.keys fresh)
  obtain ⟨⟨r, Q⟩, e1, g1⟩ := spec_imp_exists ((joins_holds W P f).1 fresh b x k (by rw [salted, if_pos (by simp [Option.mem_def.1 hs]), ex]))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (e1.symm.trans e))
  simp only [uncurry'_pair, Option.mem_def.1 hs] at g g1
  split at g1
  · simp at g1
  split at g1
  · simp at g1
  cases x with
  | Err _ => simp at g1
  | Ok y =>
    obtain ⟨⟨v, ⟨⟩, ev⟩, w, -⟩ := g1
    by_cases c : s.drawn.val % 2 ^ 32 = 2 ^ 32 - 1
    · rw [Option.filter_some_neg (by simpa using c)] at g; simp at g
    · rw [Option.filter_some_pos (by simpa using c)] at g
      obtain ⟨x, z, ⟨⟩, rfl, hz, -, -, -, -, hb⟩ := g
      exact ⟨⟨_, by rw [w]; rfl, hz⟩, by rw [ev, hb]⟩
theorem rounds_holds : Rounds := rounds_of
theorem signsAll_holds : SignsAll := signsAll_of

end Refine.Serac.Proof
