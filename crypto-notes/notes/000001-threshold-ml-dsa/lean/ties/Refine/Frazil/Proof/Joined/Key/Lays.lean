import Refine.Frazil.Proof.Joined.Lays
/-! # What the plan of key generation holds -/
noncomputable section
namespace Refine.Frazil.Joined.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open frazil.profile (Profile)
open frazil.keygen (Layout)
open seed_engine.program (Plan Program Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)

section
variable (G : Plan)
/-- A source or a kept wire modulo P, which stands after round d. -/
def Readable (w : Wire) (count d : ℕ) : Prop := IsWire G w.val .Large count ∧ w.val < G.own_wires.val ∧ StandsBy G w.val d ∧
  ((∃ a b, (node G w.val).op = .Drawn a b) ∨ (node G w.val).op = .Shown)
/-- A wire that the caller may give after round d. -/
def Givable (ring : Ring) (w : Wire) (count d : ℕ) : Prop :=
  IsWire G w.val ring count ∧ (node G w.val).op = .Given ∧ d ≤ (node G w.val).ready.val
/-- The reply of an open place of round r at most. -/
def Opened (u : Public) (ring : Ring) (count r : ℕ) : Prop := IsShown G u.val ring count ∧ ∃ p < G.steps.val.length,
  (step G p).public = some u ∧ (step G p).round.val ≤ r ∧ (step G p).mask = none
end
structure Lays (p : Profile) (l : Layout) (G : Plan) : Prop where
  parties : preparers G = everyone p ∧ G.parties.outsiders.val = 0 ∧ Serves G.terms p
  reads : ∀ d, ∀ x ∈ Keygen.reads p l d, Readable G x.1 x.2 d
  sees : ∀ d, ∀ x ∈ Keygen.sees p l d, Opened G x.1 .Large x.2 d
  gives : ∀ d, ∀ x ∈ Keygen.gives p l d, Givable G (if d = 14 then .Residue else .Large) x.1 x.2 d
  rho : Opened G l.rho .Bit 256 14
  t : l.t.val.length = p.n.val ∧ ∀ k (h : k < l.t.val.length), Opened G l.t.val[k].2 .Residue (Keygen.size p 1536 k) 15
  rounds : 15 ≤ rounds G
  closed : Build.Binds G ∧ G.link = none
  named : KeyNamed p l G
  seals : G.seals.map (fun S => (S.guards.val, S.lean)) = if Guarded p then some (everyone p, false) else none
variable [X : Ext]
/-- What the proof on the script gives. -/
def Planned : Prop := Words64 → ∀ p t, Keygen.planned p t ⦃ x => ∀ G l, x = .Ok (G, l) →
  Listed p ∧ G.terms = t ∧ RunOk G ∧ FlowOk G ∧ Lays p l G ⦄
def PlannedOn : Prop := Words64 → ∀ p t, Covered p → Keygen.plannedOn p t ⦃ x => ∀ G l, x = .Ok (G, l) →
  OnAllSets p ∧ G.terms = t ∧ RunOk G ∧ FlowOk G ∧ Lays p l G ⦄

end Refine.Frazil.Joined.Key
