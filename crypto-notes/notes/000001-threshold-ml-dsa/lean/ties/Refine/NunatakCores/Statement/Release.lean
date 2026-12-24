import Refine.NunatakCores.Statement.Party
import Rust.NunatakCoresRelease.Funs
/-! # The call that tells releases

A holder's word on a release in section 6 of specs/nunatak-cores.md reads the commitment hash under which it has released. sign_and_tell
signs as sign does, and gives these hashes beside the answer. No claim says that such a hash begins a signature, or what the caller does with it. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open Common (Bytes)

namespace Signer
variable (P : Party) (A : Approval)
/-- The first entry of b leads from m to m' and sends more. It tells the commitment hash of its attempt if it is Next and more is the release. -/
def told (m m' : Memory Flying) (b more : Bytes) : Option Bytes :=
  (target m b).bind fun a => if (b.getD 0 0).val = 2 ∧ Advances P A m m' a more none then a.flight.map (·.view.ct.take 48) else none
/-- The hashes that at most n entries tell, in order. -/
def released : ℕ → Memory Flying → Bytes → List Bytes
  | _, _, [] => []
  | 0, _, _ => []
  | n + 1, m, b => match entry P A m b with
    | some (.ok (len, more), m') => (told P A m m' b more).toList ++ released n m' (b.drop (10 + len))
    | _ => []
end Signer

namespace Release
/-- The answer without what is told. -/
def answer {α β ε : Type} : core.result.Result (α × β) ε → core.result.Result α ε
  | .Ok x => .Ok x.1
  | .Err e => .Err e
/-- **On each state and all bytes on which sign returns, sign_and_tell gives the same answer or refusal and the same state.** On a party that fits,
it tells beside an answer the hashes of the releases in it, and a refusal tells nothing. -/
def Claim : Prop := Words64 → ∀ [nunatak_cores.Ext] (P : Party) (A : Approval) (b : Slice U8),
  (∀ r P', Party.sign P A b = .ok (r, P') → party.release.Party.sign_and_tell P A b ⦃ r' P'' => answer r' = r ∧ P'' = P' ⦄) ∧
  (FitParty P → ∀ sent m, Signer.signs P A (bytes b.val) = some (.ok sent, m) → party.release.Party.sign_and_tell P A b ⦃ r _ =>
    ∃ v l, r = .Ok (v, l) ∧ l.val.map (bytes ·.val) = Signer.released P A 256 (memory flying P.pool) (bytes b.val) ⦄)
end Release

end Refine.NunatakCores
