import Aggregate.Flat.Statement.Pure
import Refine.Flat.Statement.OnDemand

/-! # The bound on the code, on the standard's outer interface

Signers run Algorithm 2 of FIPS 204 on a context and a text, hedged or deterministic. The caller of the code takes strings of the pure form alone,
which are those that formatted gives (Formats), and holds their contexts and texts as signed. -/

noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Result Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate
open Aggregate.Flat (pureForm outer65 Request error)

/-- The code with no digest, under a caller that refuses strings of other forms. -/
def caller (h : Sha) (y : Play) : Result (Option (List (Bytes × Bytes))) :=
  Std.bind (code false h y) fun r => ok (r.bind fun pairs =>
    if ∀ e ∈ pairs, ∃ q, Request q ∧ e.2 = 0 :: q then some (pairs.map fun e => (e.1, e.2.tail)) else none)
/-- The model's adversary, with draws on demand and the parser. -/
def purely [Fintype Block] {ν} {b : Fips204.Bound} {U : ℕ} (A : OnBytes (pureForm ν b) U Play) : (pureForm ν b).Adversary U :=
  fun pk _ _ => onDemand Play.plain cells parse (fun c => call (Sum.inl c)) (fun c => padded <$> call (Sum.inr c)) A pk
/-- **The bound,** for classical adversaries that call SHA-512, as a random oracle on byte strings, n times. -/
def PureBound : Prop := ∀ ν b U n [Fintype (Slice U8)] [Fintype Block] (A : OnBytes (pureForm ν b) U Play),
  (∀ pk, (A pk).Calls (·.isRight) n) → onBytes caller id A ≤
    error n + ∑ u, (outer65 ν b).euf .closed (forger (purely A).machine (fun _ => ()) (· = u) u)

end Refine.Flat
