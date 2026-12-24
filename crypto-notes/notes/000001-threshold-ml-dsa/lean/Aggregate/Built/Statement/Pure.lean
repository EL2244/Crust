import Aggregate.Built.Statement.OnCalls
import Aggregate.Flat.Statement.Pure
/-! # Two layers on the standard's outer interface

As in `Aggregate.Flat.Statement.Pure`, signers run Algorithm 2 of FIPS 204 on a context and a text, hedged or deterministic, and the
caller of the check takes strings `M'` of the pure form alone. -/
noncomputable section
namespace Aggregate
open Classical Common Form
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} (G : Form Γ D) (Γ' : Scheme) (key : Γ'.PK ≃ Γ.PK) (sig : Γ.Sig → Γ'.Sig)
  (ok : Bytes → Prop)

/-- The check of `G`, for a caller whose strings are a zero byte and a request that meets `ok`. It holds the requests as signed in
the scheme `Γ'`. -/
def Form.outer : Form Γ' D where
  Stmt := G.Stmt
  Sub := G.Sub
  List' := G.List'
  Salt := G.Salt
  proof := G.proof
  hashed := G.hashed
  admitted T l o := G.admitted T l o ∧ ∀ e ∈ G.asserts o, ∃ r, ok r ∧ e.2 = 0 :: r
  stmt := G.stmt
  asserts o := (G.asserts o).map fun e => (key.symm e.1, e.2.tail)
  place o e := G.place o (key e.1, 0 :: e.2)
  cover o e := G.cover o (key e.1, 0 :: e.2)
  digest o w e := G.digest o w (key e.1, 0 :: e.2)
  unpack pk r X := sig (G.unpack (key pk) (0 :: r) X)
variable [Fintype Place]
variable {G Γ' key sig ok} in
/-- The player that puts the zero byte back. -/
def Form.Player.inward (Z : (G.outer Γ' key sig ok).Player (Option (G.outer Γ' key sig ok).Candidate)) : G.Player (Option G.Candidate) :=
  ⟨Z.State, Z.names, fun z K T s => Option.map (fun y => ⟨y.sub, y.wit, key y.pair.1, 0 :: y.pair.2⟩) <$> Z.plays z K T s⟩
/-- **The inner game is no easier on the outer interface,** if a valid signature on the string is one on the request. -/
def Inward : Prop := (∀ pk r s, ok r → Valid Γ (key pk) (0 :: r) s → Valid Γ' pk r (sig s)) →
  ∀ Z : (G.outer Γ' key sig ok).Player _, Form.inner Z ≤ Form.inner Z.inward

namespace Built
open Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Iop.Mod.Fidelity.End
open Aggregate.Iop.KeyLists (Addr addr)
open Aggregate.Lazy (Reader lwe mix overStreams streams)
open Aggregate.Flat (outer65 Request)
/-- The built scheme on requests. -/
abbrev pureForm (F ν b S) := (form F b S).outer (outer65 ν b) (.refl Bytes) (id : Bytes → Bytes) Request
/-- **The bound of `OnCalls` on the outer interface.** It ends at EUF-CMA of Algorithms 1 to 3, for pairs of context and text. -/
def PureBound : Prop := ∀ F₀ file P sol ν b S U n (B : Reader (pureForm (fixed F₀ file P sol) ν b S) U),
  Premises F₀ file P → SolverOk sol → Hashes B.whole n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage B.whole.machine ≤ Outer.error n + ∑ u, (∑ r, lwe Digest.Family.module (mix Digest.Family.module r (overStreams
      (Lazy.tester (streams Addr) named B (aim u) (· = u) (Outer.Relation (fixed F₀ file P sol))))) +
    (outer65 ν b).euf .closed (Lazy.forger (streams Addr) named B (aim u) (· = u) u) +
    (Lazy.player named B (aim u) (· = u)).inward.wins (Struck F₀ file P sol b S))
end Built
end Aggregate
