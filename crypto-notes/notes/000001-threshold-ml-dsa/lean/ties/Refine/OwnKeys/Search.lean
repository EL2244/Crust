import Refine.OwnKeys.Secrecy
/-! # The search for a failed decapsulation, at the crate's types

Two deciding readers can differ only where decapsulation misses the sender's key at a slot (CodeDecides), and a miss is a
failure of decapsulation on coins that expand gave, under the key of a release that meets its digest (misses_here). The
search for such a failure is the game of Seed.OwnKeys.Search, in which the parties fix their digests before a uniform
salt opens. Both theorems speak of the model at the crate's types, and no claim joins the search game to a run of the
code. -/
noncomputable section
namespace Refine.OwnKeys
open Common Seed Seed.OwnKeys
variable {N : ℕ}

/-- A miss at the crate's table is a failure of decapsulation of the kind that the search looks for. -/
theorem misses_here (k : MlKem) (H : Oracles N) (tb : own_key_timelock.table.Table) (label : Aeneas.Std.Slice Aeneas.Std.U8) :
    MissFails point k H (model N tb) (tb.d, label) :=
  miss_fails point k H (model N tb) (tb.d, label)

/-- With q calls of the oracles, parties that fix their digests before a uniform salt opens find a release and an input
of expand whose coins fail under the salted key with chance at most N (q + 1) times the failure rate, plus
(q + 1)^2 / 2^256. At N = 100, q = 2^64 and the failure rate 2^-174.8 of FIPS 203 (not proved here) this is 2^-104.1. -/
theorem search_here (k : MlKem) (𝒜 : Prog (Search.Call N Value Word) (Search.Call.Reply Long) (Fin N × Word × Value))
    (q : ℕ) (hq : 𝒜.Calls (fun u => !(u matches .commit _)) q) :
    Search.win k 𝒜 ≤ N * (q + 1) * k.fails + (q + 1) ^ 2 / 2 ^ 256 := by
  have h := salted_search (N := N) (V := Value) k 𝒜 q (by convert hq using 2 with u; cases u <;> rfl)
  rw [card_array] at h
  have e : ((256 ^ (32#usize).val : ℕ) : ℝ) = 2 ^ 256 := by norm_num
  rwa [e] at h
end Refine.OwnKeys
