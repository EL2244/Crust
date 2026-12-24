import MoulinHelped.Proof.KeyConsistency.AboveFam
import MoulinHelped.Proof.Simulation.Plan
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (z : Upst G)

def keyShare (o : OutputShares) (r : Vals) : Vals :=
  cut (2944, 1280) fun k => ((o .key k).1, (o .tieMask k).2 + (r k).1.valMinAbs + (r k).2)
def KeyTots (r : Row) (x : OutputShares) : Prop := ∃ s ∈ keyLaw.support, ∃ qm : Moulin.Proof.Quotient,
  x .key = cut (2944, 0) (keyAndGram r s) ∧ x .quotient = ofP (nth fun c => ((qm c).val : Moulin.Fp)) ∧
    x .testBits = ofP (nth ![(bits r s).1.toNat, (bits r s).2.toNat])
def Upst.MakeRec (j : Party G) (key : KeyInfo) (y : Vals) : Prop :=
  ∃ no I v d, z.1.committed[no]? = some (I, v) ∧ I.1 = .keygen key.committee ∧ key.runNo = no ∧ key.keyNo = z.keyNo no ∧
    z.2.1.firstTag I = some d ∧ d.sid = some I ∧
    let x := z.1.tots d; let r := (d.past.headD {}).sum; let ω : Omega := fun c => (x .seedCoin c).1; let A := g (.a (rhoOf ω))
    key.rho = rhoOf ω ∧ (x .testBits 0).1 = 1 ∧ (x .testBits 1).1 = 1 ∧ (∀ c < 1536, (publicVectorShares A x c).1.val < 2 ^ 20 * q) ∧
    key.t = reduced (fun c => (publicVectorShares A x c).1) ∧
    Test26 (g (.tie I.2.2 ω)) r
      (movedOf (fun k => (x .key k).1.valMinAbs) (fun l => (x .tieMask l).1) (fun k => (x .tieMask k).2) fun l => (x .tieMask (1280 + l)).2) ∧
    y = keyTagged r (z.1.keepAt d j)
def Upst.HandRec (key : KeyInfo) : Prop := (∃ I v, z.1.committed[key.runNo]? = some (I, v) ∧ I.1 matches .reshare ..) ∧ ∃ j0 key0 y0, (j0, key0, y0) ∈ z.2.1.stored ∧ z.MakeRec g j0 key0 y0 ∧
  key0.keyNo = key.keyNo ∧ key0.rho = key.rho ∧ key0.t = key.t ∧ G.params key0.committee = G.params key.committee

structure Upst.Clauses : Prop where
  tots : ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares), z.1.committed[no]? = some (I, v) → ∀ ρ, I.1 = .keygen ρ → ∀ d : Transcript G, d.sid = some I →
    KeyTots (G.params ρ).row (z.1.tots d)
  fit : ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares), z.1.committed[no]? = some (I, v) → I.1 matches .keygen _ → ∀ d : Transcript G, d.sid = some I →
    ∀ x ∈ [Output.key, .tieMask], ∃ c : ℕ → Vals, c 0 = z.1.tots d x ∧ ∀ j ∈ I.1.parties \ G.corrupt, z.1.keepAt d j x = curve I.1.f c (G.point j)
  zero : ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares), z.1.committed[no]? = some (I, v) → I.1 matches .keygen _ → z.Pending no →
    ∀ d : Transcript G, d.sid = some I → z.1.tots d .seedCoin = 0
  well : ∃ ds, Well z.1 g z.2.1 ds
  first : ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares), z.1.committed[no]? = some (I, v) → I.1 matches .keygen _ →
    ∀ d, z.2.1.firstTag I = some d → ∃ b ∈ z.1.runs, b.transcript.sid = some I ∧ b.result.isSome ∧ d.past.length = b.transcript.past.length + 1

structure Upst.LateFacts : Prop where
  pending : ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares), z.1.committed[no]? = some (I, v) → I.1 matches .keygen _ →
    (z.Pending no ↔ z.2.1.firstTag I = none)
  ready : ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares), z.1.committed[no]? = some (I, v) → I.1 matches .keygen _ → z.Pending no →
    ∀ a ∈ z.2.1.runs, a.own.1 = no → a.transcript.sid = some I ∧ (∀ p, a.result ≠ some (some p)) ∧
      ∀ k ∈ a.wait, ∀ r l, ∃ s k', k r l = .send s k' ∧ a.party ∈ s.echo
  waits : ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares), z.1.committed[no]? = some (I, v) → I.1 matches .keygen _ → z.Pending no →
    ∀ c, ∀ a ∈ z.2.1.runs[c]?, a.own.1 = no → z.2.1.fast.waits.lookup c = none
structure Upst.RecsFacts : Prop where
  recs : ∀ x ∈ z.2.1.stored, x.1 ∉ G.corrupt ∧ (z.MakeRec g x.1 x.2.1 x.2.2 ∨ z.HandRec g x.2.1)
  reports : ∀ x ∈ z.2.1.reports, x.1 ∈ G.members x.2.committee \ G.corrupt ∧ ∀ j ∈ G.members x.2.committee \ G.corrupt, ∃ y, (j, x.2, y) ∈ z.2.1.stored
  runs : ∀ x ∈ z.2.1.stored, ∀ no I v d, z.1.committed[no]? = some (I, v) → I.1 = .keygen x.2.1.committee → x.2.1.runNo = no →
    z.2.1.firstTag I = some d → x.1 ∈ G.members x.2.1.committee ∧ ∀ j ∈ G.members x.2.1.committee \ G.corrupt, ∃ b ∈ z.2.1.runs, b.party = j ∧
      b.own.1 = no ∧ b.transcript.task = .keygen x.2.1.committee ∧ keyWithMasks b.own.2 = keyWithMasks (z.1.keepAt d j)
def WellLate : Prop := ∀ (G : Setup) g (z : Upst G), G.Ok → z.Clauses g → z.LateFacts
def WellRecs : Prop := ∀ (G : Setup) g (z : Upst G), G.Ok → z.Clauses g → z.RecsFacts g

def Upst.Inv : Prop := z.1.Sane Task.plan ∧ z.makes ≤ G.maxKeys ∧ (z.2.2 = true ∨ z.Clauses g)

theorem empty_sane : (World.empty : World G).Sane Task.plan where
  runs _ _ h := by simp [World.empty] at h
  count := by simp [World.empty]
  tables := by simp [World.empty]
  tags _ := by simp [World.empty]
  passed := by simp [World.empty]
  seen _ h := by simp [World.empty] at h
theorem famInit (kept : Kept') (ok : G.Ok) : FamInit (G := G) (Upst.Inv g) :=
  ⟨empty_sane, by simp [Upst.makes, World.empty], .inr {
  tots _ _ _ h := by simp [World.empty] at h
  fit _ _ _ h := by simp [World.empty] at h
  zero _ _ _ h := by simp [World.empty] at h
  well := ⟨[], (kept G g ok).1⟩
  first _ _ _ h := by simp [World.empty] at h }⟩
theorem famBelow : FamBelow G (Upst.Inv (G := G) g) := fun _ h => h.2.1

end MoulinHelped
