import ExactSeeds.SlotBatch.Statement.KeyProgram
import SeedEngine.Statement.Sampler
import SeedEngine.Statement.Figures
/-! # Key generation on slots: the claims on the engine

These are the claims of `Prep.Statement.KeyEngine` but `Met`, and one on sharings, for the programs of `Statement.KeyProgram`. The header of that
file gives the model and its limits. They are the part on key generation of Proposition 3 of proofs/exact-on-slots.md. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Design
open Classical Finset Common
open SeedEngine (Setting residues)
open SeedEngine.Setting (Counts real func frontBy sampler bound)

/-- The two ways to write a stream: new pieces at the masks in use, on a stream or on a rest. -/
def tools (D : Design) (P : D.setting.Program) : D.setting.Tools :=
  ⟨fun a m => (a.1, fun p => if P.Masked p then m p else a.2 p), fun r => (r.1.1, fun p => if P.Masked p then r.2 p else r.1.2 p)⟩
variable {D : Design} (π : D.Picker) (X : D.setting.Profile)
/-- The premises on a profile. Each request names the program of a picked order, with the sizes and layouts that the engine asks for
and rows that separate. -/
structure Picker.Serves : Prop where
  two : 2 ≤ X.width
  used : X.used.Nonempty
  rowed : X.rowed ⊆ X.used
  each : ∀ x z, X.parse x = some z → #z.fields ≤ X.width ∧ π.get z.prog ≠ none ∧ z.prog.Shape X ∧ z.prog.Separates
/-- The ideal step under both simulators, with the written link, reading, matching and sampler. -/
def Picker.world : Env D.setting.Call (Setting.Call.Ans _) :=
  (simulated π.link D.reading D.expandA π.matching X).served (frontBy X π.matching (sampler D.tools))
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩

/-- **The functionality of the engine on these programs is the ideal step exactly,** at the written link and reading. -/
def Exact : Prop := ∀ (D : Design) (π : D.Picker) (X : D.setting.Profile), D.Ok → π.Serves X →
  ∀ (α : Type) (E : Prog D.setting.Both (Setting.Both.Ans _) α),
    (func X π.matching).law E = (simulated π.link D.reading D.expandA π.matching X).law E
/-- **The engine on these programs realizes the ideal step,** within the bound of the engine. -/
def Realized : Prop := ∀ (D : Design) (π : D.Picker) (X : D.setting.Profile), D.Ok → π.Serves X →
  ∀ k, 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (D.setting.ring c).Λ) →
  ∀ (α : Type) (E : Prog D.setting.Call (Setting.Call.Ans _) α) (c : Counts), c.Bound E →
    statDist ((real X).law E) ((π.world X).law E) ≤ bound X c k 1
/-- **The figure.** At the sizes with two moduli and the capped counts, the distance is under `2^-120`. -/
def AtSize : Prop := ∀ (D : Design) (π : D.Picker) (X : D.setting.Profile), D.Ok → π.Serves X →
  ∀ l, D.setting.Paired l → D.setting.Rings l X.used →
  ∀ (α : Type) (E : Prog D.setting.Call (Setting.Call.Ans _) α) (c : Counts), c.Bound E → c.Capped X →
    statDist ((real X).law E) ((π.world X).law E) < 1 / 2 ^ 120
/-- **Sharings.** A coefficient goes out in the slots that the order names, and all its sharings in one ring hold one value. -/
def Sharings : Prop := ∀ (D : Design) (y : D.Order) s x t, let P := program y
  (P.out s (x, t) ≠ none ↔ y.slots.holds s x t ∧ s ≠ .bit) ∧
  ∀ u ∈ P.out s (x, t), u.tag = some x ∧ u.wire.slot = t ∧ ∀ t', ∀ u' ∈ P.out s (x, t'), SameWire P u.wire u'.wire
end ExactSeeds.SlotBatch.Prep.Key.Design
