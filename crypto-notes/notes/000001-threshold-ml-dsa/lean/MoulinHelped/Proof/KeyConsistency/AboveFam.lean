import MoulinHelped.Proof.KeyConsistency.AboveSpec
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

abbrev Upst (G : Setup) := World G × (State G × Bool)
variable (z : Upst G)

def Upst.keyNo (no : ℕ) : ℕ := (z.1.committed.take no).countP (·.1.1 matches .keygen _)
def State.firstTag (s : State G) (I : SessionId G) : Option (Transcript G) := (s.tags.reverse.find? (·.2.1.sid = some I)).map (·.2.1)
def Upst.Pending (no : ℕ) : Prop := ∀ I v, z.1.committed[no]? = some (I, v) → z.2.1.firstTag I = none
def Upst.shift (n : ℕ → Omega) (no : ℕ) (j : Party G) : OutputShares :=
  match z.1.committed[no]? with
  | some (I, _) => match I.1 with
    | .keygen ρ => if z.Pending no then Pi.single .seedCoin (vanishing ρ j • MoulinMajority.ofP (nth (n (z.keyNo no)))) else 0
    | _ => 0
  | none => 0
def Upst.plant (n : ℕ → Omega) : Upst G :=
  ({ z.1 with committed := z.1.committed.zipIdx.map fun y => (y.1.1, y.1.2 + z.shift n y.2) },
   { z.2.1 with runs := z.2.1.runs.map fun a => { a with own := (a.own.1, a.own.2 + z.shift n a.own.1 a.party) } }, z.2.2)

def World.keepAt (w : World G) (d : Transcript G) (j : Party G) : OutputShares :=
  ((w.runs.find? fun b => b.transcript.sid = d.sid ∧ b.result.isSome).bind (·.result)).elim 0 fun κ =>
    κ.out j (w.holds d j) + (d.sid.bind (w.committed.lookup ·)).getD 0 j
def World.tots (w : World G) (d : Transcript G) : OutputShares := secretOf d.task.parties d.task.f (w.keepAt d)
def Upst.Fooled (g : Oracles) (m : ℕ) : Prop := ∃ no I v d, z.1.committed[no]? = some (I, v) ∧ z.keyNo no = m ∧
  I.1 matches .keygen _ ∧ z.2.1.firstTag I = some d ∧ let r := (d.past.headD {}).sum; let x := z.1.tots d
    (∃ k : Fin 1280, (x .tieMask k).2 + ((r k).1.valMinAbs : Fq) + (r k).2 ≠ (((x .key k).1.valMinAbs : ℤ) : Fq)) ∧
    Test26 (g (.tie I.2.2 fun c => (x .seedCoin c).1)) r
      (movedOf (fun k => (x .key k).1.valMinAbs) (fun l => (x .tieMask l).1) (fun k => (x .tieMask k).2) fun l => (x .tieMask (1280 + l)).2)

def Upst.fam (R : ℕ) (n : Fin R → Omega) : Upst G := z.plant fun m => if h : m < R then n ⟨m, h⟩ else 0
def Upst.Listed (m : ℕ) : Prop := ∃ no I v, z.1.committed[no]? = some (I, v) ∧ z.keyNo no = m ∧ I.1 matches .keygen _ ∧
  (z.2.1.firstTag I).isSome
def Upst.pot (g : Oracles) (R : ℕ) : ℝ≥0∞ :=
  (if ∃ m, z.Fooled g m then 1 else 0) + ((range R).filter fun m => ¬ z.Listed m).card * (3 / 2 ^ 148)
def upStep (g : Oracles) (x : Move G) (z : Upst G) : PMF (x.Reply × Upst G) :=
  step Task.plan (mode' Task.plan (later G g) true World.ideal G.maxRuns) x z
def famEnd (g : Oracles) (z : Upst G) : Prop := ¬ z.2.2 ∧ z.2.1.BrokenAt g ∧ ¬ z.2.1.Split
def World.ideal0 (w : World G) (a : PrepRun G) (κ : PrepResult G) : PMF OutputShares := (w.ideal a κ).map fun v => update v .seedCoin 0
def upStep0 (g : Oracles) (x : Move G) (z : Upst G) : PMF (x.Reply × Upst G) :=
  step Task.plan (mode' Task.plan (later G g) true World.ideal0 G.maxRuns) x z
def Upst.makes : ℕ := (z.1.committed.map (·.1)).countP (·.1 matches .keygen _)
def Reveals (g : Oracles) (x : Move G) (z : Upst G) : Prop := ∃ m, ¬ z.Listed m ∧ ∃ r ∈ (upStep0 g x z).support, r.2.Listed m
def FamStep (G : Setup) (g : Oracles) (Inv : Upst G → Prop) (P : Move G → Upst G → Prop) : Prop :=
  ∀ (x : Move G) z (F : x.Reply × Upst G → ℝ≥0∞), Inv z → P x z → (∀ a y, y.2.2 = true → F (a, y) = 0) →
    (∀ a z', Inv z' → avg (unif (Fin G.maxKeys → Omega)) (fun n => F (a, z'.fam G.maxKeys n)) ≤ z'.pot g G.maxKeys) →
    avg (unif (Fin G.maxKeys → Omega)) (fun n => avg (upStep g x (z.fam G.maxKeys n)) F) ≤ z.pot g G.maxKeys

def FamInit (Inv : Upst G → Prop) : Prop := Inv (World.empty, GameState.init.2, false)
def FamLast (g : Oracles) (Inv : Upst G → Prop) : Prop := ∀ z, Inv z → famEnd g z → ∃ m, z.Fooled g m
def FamKeeps (G : Setup) (g : Oracles) (Inv : Upst G → Prop) : Prop := ∀ (x : Move G) z, Inv z → ¬ Reveals g x z →
  (∀ (n : ℕ → Omega) (F : x.Reply × Upst G → ℝ≥0∞), (∀ a y, y.2.2 = true → F (a, y) = 0) →
    avg (upStep g x (z.plant n)) F =
      avg (upStep0 g x z) fun r => avg (unif Omega) fun ω => F (r.1, r.2.plant (update n z.makes ω))) ∧
    ∀ r ∈ (upStep0 g x z).support, Inv r.2 ∧ r.2.pot g G.maxKeys ≤ z.pot g G.maxKeys
def FamReveal (G : Setup) (g : Oracles) (Inv : Upst G → Prop) : Prop := FamStep G g Inv (Reveals g)
def UpLost (G : Setup) (g : Oracles) : Prop := ∀ (x : Move G) (z : Upst G), z.2.2 = true → ∀ r ∈ (upStep g x z).support, r.2.2.2 = true
def FamBelow (G : Setup) (Inv : Upst G → Prop) : Prop := ∀ z, Inv z → z.makes ≤ G.maxKeys
def FamPlan : Prop := ∀ (G : Setup) g, G.Ok → (G.maxKeys = 0 ∨ Up.Good g) → UpLost G g ∧ ∃ Inv : Upst G → Prop,
  FamInit Inv ∧ FamBelow G Inv ∧ FamLast g Inv ∧ FamKeeps G g Inv ∧ FamReveal G g Inv
def FamJoin : Prop := FamPlan → KeyFamily
end MoulinHelped
