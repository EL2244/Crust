import ExactSeeds.Robust.Proof.InvDefs
import ExactSeeds.Robust.Proof.RulesParts
import ExactSeeds.SlotRuns.Proof.LuckDefs
/-! A potential for lucky calls. Names may hold the digest of an offer before its batch goes on, so the potential averages over the
values that each such offer would give. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Luck
open Classical Finset Function Common Engine
open Protocol (partsOf)
open SlotRuns.Proof (Lot lotOf)
open scoped ENNReal

variable (X : Setup)
/-- The values after a batch has gone on. -/
def goLaw (b : ℕ) (r : BatchReq X.Γ.N) (z : X.ρ.Z) (named : ℕ → Vec 6 ℤ) (h : Held X.ρ) : PMF (Held X.ρ) :=
  (lawWith X.leftHost ((trueValues X.Γ.N X.ρ X.Γ.σ X.A X.s).go b r z named h) X.leftStart.2).map Prod.fst
variable {X}
/-- What the offer under the digest `g` would draw. -/
def lots (m : X.Mem) (h : Held X.ρ) (g : X.G.Dg) : PMF Lot :=
  ((m.offers g).bind fun y => (m.reqs[y.b]?).map fun r => (goLaw X y.b r y.z y.named h).map (lotOf y.b)).getD (.pure (lotOf 0 h))
/-- The digest `g` is that of an offer for the batch `b`, which all honest preparers have joined and which has not gone on. -/
def Ripe (m : X.Mem) (st : X.St) (g : X.G.Dg) (b : ℕ) : Prop :=
  m.digest b = none ∧ Joined X.C st b ∧ ∃ y, m.offers g = some y ∧ y.b = b
/-- A choice of digests: those of batches that went on, and some under which batches may go on. -/
def Picks (m : X.Mem) (st : X.St) (σ : ℕ → Option X.G.Dg) : Prop := ∀ b, σ b = m.digest b ∨ ∃ g, σ b = some g ∧ Ripe m st g b
/-- The memory with the digests `σ`. -/
abbrev picked (m : X.Mem) (σ : ℕ → Option X.G.Dg) : X.Mem := { m with digest := σ }
/-- The draw that fills a batch which has not gone on. -/
def source (m : X.Mem) (σ : ℕ → Option X.G.Dg) (D : X.G.Dg → Lot) (b : ℕ) : Option Lot :=
  if m.digest b = none then (σ b).map D else none
/-- The parts that the request of its batch names for an attempt. -/
def partsAt (m : X.Mem) (x : Name) : Name × Name := ((m.reqs[x.1]?).bind (·.attempts[x.2]?)).getD default
/-- The values if the chosen batches go on with the draws `D`. -/
def merge (m : X.Mem) (h : Held X.ρ) (σ : ℕ → Option X.G.Dg) (D : X.G.Dg → Lot) : Held X.ρ where
  kept x := ((source m σ D x.1).map (·.kept x.2)).getD (h.kept x)
  fresh x := ((source m σ D x.1).map (·.fresh x.2)).getD (h.fresh x)
  gate x := ((source m σ D x.1).map (·.gate x.2)).getD (h.gate x)
  parts x := ((source m σ D x.1).map fun _ => partsAt m x).getD (h.parts x)
  slot x := ((source m σ D x.1).map (·.slot x.2)).getD (h.slot x)
  spoils _ := none
variable (μ : X.G.Streams)
def guess (m : X.Mem) (h : Held X.ρ) (σ : ℕ → Option X.G.Dg) (D : X.G.Dg → Lot) : X.Vals :=
  ⟨Shares.Wire.value X.A X.s (merge m h σ D), μ.mix m.streams⟩
/-- Under some choice of digests a path holds a lucky call. -/
def Lucky (m : X.Mem) (st : X.St) (T : X.Tb) (D : X.G.Dg → Lot) : Prop :=
  ∃ σ, Picks m st σ ∧ ¬ X.Safe (picked m σ) T (guess μ m st.values σ D)
/-- The potential. -/
def Phi (m : X.Mem) (st : X.St) (T : X.Tb) : ℝ≥0∞ :=
  mean (Subgaussian.pi (lots m st.values)) fun D => ind (Lucky μ m st T D)

/-- What the potential needs of the invariant. -/
structure Ground (m : X.Mem) (st : X.St) (T : X.Tb) : Prop where
  tidy : X.Tidy m T
  reqs : ∀ b, m.reqs[b]? = reqOf st b
  going : ∀ b, m.digest b ≠ none ↔ Going st b
  joined : ∀ b, m.digest b ≠ none → Joined X.C st b
  known : m.known = none → (∀ g, m.offers g = none) ∧ ∀ b, m.digest b = none
  carried : ∀ b r k, Joined X.C st b → m.reqs[b]? = some r → ∀ x ∈ partsOf r k, x.1 ≠ b → m.digest x.1 ≠ none
  parts : ∀ x, m.digest x.1 ≠ none → st.values.parts x = partsAt m x
  named : ∀ j b, (st.party j).joined b ≠ none → reqOf st b ≠ none
  shown : ∀ g, (m.offers g ≠ none ∨ ∃ b, m.digest b = some g) → m.shown g
/-- A step that draws no values and no digest. -/
structure Calm (m : X.Mem) (st : X.St) (m' : X.Mem) (st' : X.St) : Prop where
  digest : m'.digest = m.digest
  values : st'.values = st.values
  reqs : ∀ (b : ℕ) r, m.reqs[b]? = some r → m'.reqs[b]? = some r
  offers : ∀ g y, m'.offers g = some y → m.offers g = some y ∧ (Joined X.C st' y.b → Joined X.C st y.b)
  known : m'.known = m.known ∨ m.known = none
  shown : m'.shown = m.shown
/-- The digests that offers have shown. -/
def used (m : X.Mem) : Set X.G.Dg := {g | m.shown g}
/-- The asks that draw a digest. -/
def offering : X.In → Bool | .inr (.offer _) => true | _ => false
/-- The calls on names and chains. -/
def giving : X.G.Hash → Bool | .name _ | .audit _ | .chain .. => true | _ => false
/-- The asks after which the order of acts may make such a call. -/
def hashing : X.In → Bool
  | .inl (.inr z) => giving z
  | .inr (.start ..) | .inr (.audit ..) | .inr (.reply ..) => true
  | _ => false
/-- These calls among the calls of the parties. -/
def marked : X.Left → Bool | .inr z => giving z | _ => false
/-- The table with these calls only. -/
def core (T : X.Tb) : X.Tb
  | .name x => T (.name x)
  | .audit x => T (.audit x)
  | .chain r g e => T (.chain r g e)
  | _ => none
end ExactSeeds.Robust.Proof.Setup.Luck
