import ExactSeeds.Prep.Statement.KeyProgram
import SeedEngine.Statement.Sampler
import SeedEngine.Statement.Figures
/-! # The engine on programs of key generation, against the ideal step

**Model.** There is one set-up. At most `f` holders are corrupt, from the start, and each program has `2 f + 1` preparers or more. Streams,
pads and MACs are uniform, so streams from AES add terms of their own. The hash is a random oracle with classical calls.

**Cost.** Calls are counted, and work is not. Both simulators are written out, and neither draws from a conditional distribution.
They use a right inverse of the code, which is chosen among public matrices, and the picker, which must compare programs.

**Not covered.** All programs of a profile generate keys, so no batch or run shares seeds or oracle with them. The games of signing
in `Joined.Statement.Keys` give each key oracles and streams of its own. The circuits on bits are the premise `Computes`. The limits of `Statement.KeyIdeal` and
`Statement.KeyProgram` hold here too. -/
noncomputable section
namespace ExactSeeds.Prep.Key.Design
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
/-- **The premises can be met,** for each function in place of ExpandA, at the counts of `KeyBatch.Enough`, among nine holders with four
corrupt, at the sizes of `AtSize` and with `k = q^11`. A run has under `2^19` rounds, and the caps leave `2^100` steps, so they allow all
nine holders whole runs on `2^64` names. The claim does not fix the form of ties modulo 1021. Its proof takes quotients of 43 bits. -/
def Met : Prop := ∀ expandA, ∃ (D : Design) (π : D.Picker) (X : D.setting.Profile), D.Ok ∧ π.Serves X ∧ D.expandA = expandA ∧
  D.c = 6308 ∧ D.g = 630 ∧ Fintype.card D.base.H = 9 ∧ D.base.f = 4 ∧ #D.base.corrupt = 4 ∧
  D.setting.Paired 256 ∧ D.setting.Rings 256 X.used ∧ (∀ c ∈ X.used, q ^ 11 ≤ residues (D.setting.ring c).Λ) ∧
  (∃ x, X.parse x ≠ none) ∧ (∀ x z, X.parse x = some z → z.prog.last < 2 ^ 19) ∧
  Counts.Capped ⟨2 ^ 127, 2 ^ 100, 2 ^ 128, 2 ^ 80, 2 ^ 64⟩ X
end ExactSeeds.Prep.Key.Design
