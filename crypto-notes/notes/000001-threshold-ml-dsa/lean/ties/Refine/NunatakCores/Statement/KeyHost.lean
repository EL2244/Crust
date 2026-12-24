import Refine.SeedEngine.Statement.Relay
import Refine.NunatakCores.Statement.KeyProgram
import Rust.NunatakCores.Funs.Keygen
/-! # Key generation: the plan in the code, and the coordinator

The coordinator is a machine over the engine's coordinator. -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort)
open seed_engine.program (Plan)
open seed_engine.keys (Terms)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (ml65 real expandA)
open Refine.Mldsa (used)

def names (L : keygen.Layout) : Names :=
  ⟨L.trits.1, L.trits.2.1, L.trits.2.2, L.tags.val.map fun x => (x.1, x.2.val), L.scaled, L.sigmas.val, L.rho, L.t.1, L.t.2⟩
/-- P is the plan of a key generation under a row and terms that serve it, and L names its parts. -/
def Planned (p : Profile) (t : Terms) (P : Plan) (L : keygen.Layout) : Prop :=
  Row p ∧ Serves t p ∧ Build.finish (built p t).2 = some P ∧ names L = (built p t).1

/-- The request for all holders, from their salts. -/
def asked (h : keygen.Host) (salts : List Bytes) : Bytes :=
  standIn h.profile h.terms ++ bytes h.setup.val ++ le 4 (2 ^ h.terms.n.val - 1) ++ le 4 0 ++ le 4 0 ++ salts.flatten
/-- Whether the request is still to be made, and the engine's coordinator after it. -/
abbrev Host := Bool × Option Coordinator
def hosts (h : keygen.Host) (P : Plan) (x : Host) (m : List Bytes) : Except Abort (List Bytes) × Host :=
  match x.2 with
  | some c => let a := coordinate P c m
    (a.1, x.1, match a.1 with | .ok _ => some a.2 | .error _ => none)
  | none =>
    if x.1 = false ∨ m.length ≠ h.terms.n.val then (.error .Order, false, none)
    else if ∃ b ∈ m, b.length ≠ 64 then (.error .Malformed, false, none)
    else (.ok (List.replicate h.terms.n.val (asked h m)), false,
      some ⟨digest "seed-engine/name" (le 4 (asked h m).length ++ asked h m), some 0, fun _ => .none⟩)
/-- The code h holds x. ρ opens in round 3 and t in round 4. -/
structure Hosts (h : keygen.Host) (P : Plan) (x : Host) : Prop where
  plan : Planned h.profile h.terms P h.layout ∧ h.plan = if x.1 then some P else none
  relay : Option.Rel (Coordinates P) h.relay x.2
  opened : ∀ c ∈ x.2, ∀ r ∈ c.next, (3 < r → (c.publics h.layout.rho.val).There) ∧ (4 < r → (c.publics h.layout.t.2.val).There)

/-- **The coordinator** returns on all messages. It names a group once the replies to Verdict are out. -/
def Hosting [nunatak_cores.Ext] : Prop := Words64 →
  (∀ p t setup, keygen.Host.new p t setup ⦃ r => match r with
    | .Ok h => h.profile = p ∧ h.terms = t ∧ h.setup = setup ∧ ∃ P, Hosts h P (true, none)
    | .Err e => e = .Order ∧ ¬ (Row p ∧ Serves t p) ⦄) ∧
  ∀ h P x, Hosts h P x →
    (∀ m : Slice (alloc.vec.Vec U8), keygen.Host.round h m ⦃ r h' =>
      Matches (fun a b => owned a.val = b) r (hosts h P x (owned m.val)).1 ∧ Hosts h' P (hosts h P x (owned m.val)).2 ∧
      h'.profile = h.profile ∧ h'.terms = h.terms ∧ h'.setup = h.setup ∧ h'.layout = h.layout ⦄) ∧
    keygen.Host.group h ⦃ r => match r with
      | some g => ∃ c ∈ x.2, c.next = some (rounds P + 2) ∧
          IsGroup h.profile h.terms c.g (c.publics h.layout.rho.val) (c.publics h.layout.t.2.val) g
      | none => ∀ c ∈ x.2, c.next = some (rounds P + 2) → expandA ml65 real used (seed (c.publics h.layout.rho.val)) = none ⦄

end Refine.NunatakCores.Keygen
