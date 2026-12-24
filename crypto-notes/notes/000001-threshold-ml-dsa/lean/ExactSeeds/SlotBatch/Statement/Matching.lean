import ExactSeeds.SlotBatch.Statement.Dealers
import ExactSeeds.Prep.Statement.Passes
/-! # Batches on slots: the rules of the engine, and the claims on the engine

These are the claims of `Prep.Statement.Matching` and `Prep.Statement.Passes` for programs under any layout and with any bundles that the
engine admits. They are the part on batches of Proposition 3 of proofs/exact-on-slots.md. The model and its limits are those of the two
files. Verdict sends whole elements of the check fields in batches, so short verdicts are covered for runs only. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Design
open Classical Finset
open Common hiding shown
open SeedEngine.Setting (Plan Counts real bound conditioned sampler)
open ExactSeeds.Prep.Design (counted)
open scoped BigOperators

variable {N : ℕ} {D : Design N} (y : D.Order)
/-- The sources in a stream, with the positions of places that have no mask. -/
def layout : D.setting.Layout :=
  ⟨D.Src × D.Masks, fun a => (a.1, fun p => if (program y).Masked p then 0 else a.2 p), .refl _⟩
/-- The gap of a column is 0 if its dealer is outside `C⁺`, and else its number less its side. The gap of a gate is the shown sum
less the reply, plus the numbers of corrupt leaders. -/
def gap (t : D.setting.Sets → Option D.setting.Stream) (_ : D.setting.Vals) (e s : D.setting.Replies) : D.setting.PerTie
  | ⟨_, .inl c, rfl⟩ => if D.Used y.r c ∧ y.dealer c.2.2 ∈ D.base.plus.1 then
      ((bits c.1.width fun i => named y t e c.1.family (c, i) : ℕ) : D.base.Res (D.mod c.1)) -
        (sign c.1 * part t (y.dealer c.2.2) (·.1.1 c) + shift y.r (seen y e) c) else 0
  | ⟨_, .inr l, rfl⟩ => if l < 1536 * y.r.gates then (s (.sum l) - e (.sum l) : D.base.Res D.large) +
      ∑ d with y.leader l d ∈ D.base.corrupt,
        ((bits 10 fun i => part t (y.leader l d) (·.1.2.2.1 l d i) : ℕ) : D.base.Res D.large) else 0
def Order.matching : D.setting.Matching := (program y).natural (layout y) (gap y)
/-- The matching of a program is that of its order. A program with no order is never run. -/
def Picker.matching (π : D.Picker) (P : D.setting.Program) : D.setting.Matching :=
  (π.get P).elim ⟨0, fun t => (t D.base.plus, 0), 0, 0⟩ (·.matching)

/-- **The program meets the rules of the engine under this matching,** under each layout, once it has the sizes, slots and bundles that
the engine asks for and its joined products, if any, keep the weighted sum of the rows, and once its rows separate. -/
def Matched : Prop := ∀ (N : ℕ) (D : Design N), D.Ok → ∀ (X : D.setting.Profile) (y : D.Order),
  (program y).Shape X → (program y).Separates → (program y).Good y.matching X
/-- **The engine on these programs realizes the preparation,** within the bound of the engine. The simulator of the engine runs
over the simulator of the preparation. -/
def Realized : Prop := ∀ (N : ℕ) (D : Design N) (h : D.Sound) (π : D.Picker), D.Ok →
  ∀ X : D.setting.Profile, 2 ≤ X.width → X.used.Nonempty → X.rowed ⊆ X.used →
  (∀ x z, X.parse x = some z → #z.fields ≤ X.width ∧ π.get z.prog ≠ none ∧ z.prog.Shape X ∧ z.prog.Separates) →
  ∀ k, 1 ≤ k → (∀ c ∈ X.used, k ≤ SeedEngine.residues (D.setting.ring c).Λ) →
  ∀ (α : Type) (E : Prog D.setting.Call (SeedEngine.Setting.Call.Ans _) α) (c : SeedEngine.Setting.Counts), c.Bound E →
    statDist ((SeedEngine.Setting.real X).law E) (((simulated (π.link h) π.reading D.A π.matching X).served
      (SeedEngine.Setting.front X π.matching)
      ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩).law E) ≤
      SeedEngine.Setting.bound X c k 1

/-- The premises of `Realized` on the profile. -/
def Picker.Serves (π : D.Picker) (X : D.setting.Profile) : Prop := 2 ≤ X.width ∧ X.used.Nonempty ∧ X.rowed ⊆ X.used ∧
  ∀ x z, X.parse x = some z → #z.fields ≤ X.width ∧ π.get z.prog ≠ none ∧ z.prog.Shape X ∧ z.prog.Separates
/-- The ways to set the pieces of masks in a stream, and to read a stream from a rest. -/
def tools (P : D.setting.Program) : D.setting.Tools :=
  ⟨fun a m => (a.1, fun p => if P.Masked p then m p else a.2 p), fun z => (z.1.1, fun p => if P.Masked p then z.2 p else z.1.2 p)⟩
/-- The ideal world of `Realized`, where the simulator of the engine takes the draw `d` after a spoil. -/
def Picker.world (π : D.Picker) (h : D.Sound) (X : D.setting.Profile) (d : D.setting.Draw) :
    Env D.setting.Call (SeedEngine.Setting.Call.Ans _) :=
  (simulated (π.link h) π.reading D.A π.matching X).served (SeedEngine.Setting.frontBy X π.matching d)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩
/-- **The same bound with the written sampler,** so that neither simulator makes a conditional draw. The coins of the preparation stay one. -/
def Sampled : Prop := ∀ (N : ℕ) (D : Design N) (h : D.Sound) (π : D.Picker), D.Ok → ∀ X : D.setting.Profile, π.Serves X →
  ∀ k, 1 ≤ k → (∀ c ∈ X.used, k ≤ SeedEngine.residues (D.setting.ring c).Λ) →
  ∀ (α : Type) (E : Prog D.setting.Call (SeedEngine.Setting.Call.Ans _) α) (c : SeedEngine.Setting.Counts), c.Bound E →
    statDist ((SeedEngine.Setting.real X).law E) ((π.world h X (SeedEngine.Setting.sampler tools)).law E) ≤
      SeedEngine.Setting.bound X c k 1
/-- **The figure.** At the sizes with two moduli and within the caps of the engine (`2¹²⁸` calls of the hash, `2⁶⁴` names, `2⁸⁰` tests,
`2¹²⁸` salts, `2³²` digests in a request), the distance is under `2⁻¹²⁰`, with the conditional draw and with the written sampler. -/
def AtSize : Prop := ∀ (N : ℕ) (D : Design N) (h : D.Sound) (π : D.Picker), D.Ok → ∀ X : D.setting.Profile, π.Serves X →
  ∀ l, D.setting.Paired l → D.setting.Rings l X.used →
  ∀ (α : Type) (E : Prog D.setting.Call (SeedEngine.Setting.Call.Ans _) α) (c : SeedEngine.Setting.Counts), c.Bound E → c.Capped X →
  ∀ d, d = SeedEngine.Setting.conditioned π.matching ∨ d = SeedEngine.Setting.sampler tools →
    statDist ((SeedEngine.Setting.real X).law E) ((π.world h X d).law E) < 1 / 2 ^ 120

/-- **An honest batch passes.** Let the coordinator reply at sum places with the sum of the messages. On the engine all honest
holders get a result, but for the chance that the coin of a level meets a node. Over the preparation they do so but for this
chance and the bound of the engine at these counts, with either draw after a spoil. -/
def Passes : Prop := ∀ (N : ℕ) (D : Design N) (h : D.Sound) (π : D.Picker), D.Ok → ∀ X : D.setting.Profile, π.Serves X →
  ∀ k, 1 ≤ k → (∀ c ∈ X.used, k ≤ SeedEngine.residues (D.setting.ring c).Λ) →
  ∀ p : D.setting.Plan, p.Fits X → (p.rule = fun _ _ m => ∑ j, m j) →
    (counted p).Bound (p.run X) ∧
    mean ((real X).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤ p.prog.nodeChance ∧
    ∀ d, d = conditioned π.matching ∨ d = sampler tools →
      mean ((π.world h X d).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤
        p.prog.nodeChance + .ofReal (bound X (counted p) k 1)
/-- **It gives output as often as the openings allow.** Take any wish `want` on the set of parts and attempts that give output. All honest
holders get a result whose public values meet the wish, but for the chances above and the chance that the openings of uniform residues miss it. -/
def Outputs : Prop := ∀ (N : ℕ) (D : Design N) (h : D.Sound) (π : D.Picker), D.Ok → ∀ X : D.setting.Profile, π.Serves X →
  ∀ k, 1 ≤ k → (∀ c ∈ X.used, k ≤ SeedEngine.residues (D.setting.ring c).Λ) →
  ∀ p : D.setting.Plan, p.Fits X → (p.rule = fun _ _ m => ∑ j, m j) → ∀ want : (Part → ℕ → Prop) → Prop,
    let r := π.reading.req p.prog
    let short := mean (Batch.openings D.batch r) fun o => ind (¬ want (o.Gives D.batch 0 r))
    let fails (x : D.setting.Dg × D.setting.Replies × (D.setting.H → Option D.setting.Result)) :=
      ind (¬ ∀ j, p.Honest j → ∃ out ∈ x.2.2 j, want (π.reading.gives p.prog out.shown))
    mean ((real X).law (p.run X)) fails ≤ p.prog.nodeChance + short ∧
    ∀ d, d = conditioned π.matching ∨ d = sampler tools →
      mean ((π.world h X d).law (p.run X)) fails ≤ p.prog.nodeChance + short + .ofReal (bound X (counted p) k 1)
end ExactSeeds.SlotBatch.Prep.Design
