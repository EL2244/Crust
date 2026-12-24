import Sylvanite.Spec.Uc.Forger
import Sylvanite.Spec.Encode
import Sylvanite.Spec.Final.RedAll
/-! The form of the simulation theorem in the classical random-oracle model. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
variable {Q O Leak Leak' : Type} {R : Q → Type} {free : Q → Prop}

def Call.srvCalls : Call free → List Srv
  | .key src => [.key src] | .corrupt i => [.corrupt i] | .upkeep i => [.upkeep i]
  | .eval i t r => [.eval i t r] | .value i t x => [.value i t x] | .check i t x y => [.check i t x y]
  | _ => []
def Call.cliCalls : Call free → List (Cli Unit) | .cli q => [q.shape] | _ => []
def Call.wHash : Call free → ℕ | .hash .. => 1 | _ => 0

/-- `f` applied to the leakage in an answer of the parties, and of the simulator. -/
def Call.relabel (f : Leak → Leak') : ∀ q : Call free, q.Ans R Leak → q.Ans R Leak'
  | .hash .., r | .corrupt _, r => r
  | .key _, r | .upkeep _, r | .eval .., r | .value .., r | .check .., r => (r.1.map f, r.2)
  | .cli q, r => q.relabel f r

def SimQ.relabel (f : Leak → Leak') : ∀ q : SimQ, q.Ans Leak → q.Ans Leak'
  | .corrupt _, r | .respond .., r => r
  | .verdict .., r => r.map f
  | .key _, r | .upkeep _, r | .accept .., r | .permit .., r | .load _, r | .start .., r
  | .finish .., r => (r.1.map f, r.2)

/-- The simulator that shows `f l` where `X` shows `l`. -/
@[reducible] def Simulator.mapLeak {M : Model Q R} {W : World Q R O} (f : Leak → Leak')
    (X : Simulator M W Leak) : Simulator M W Leak' :=
  { X with
    step := fun
      | .inl q, s => X.step (.inl q) s
      | .inr q, s => Prod.map (q.relabel f) id <$> X.step (.inr q) s }

/-- The ideal world on strings, with outputs of `digestBytes` bytes. -/
noncomputable abbrev World.strings := World.rom Bytes (Bridge.RB Bytes Block) Sylvanite.encD

/-- The hash calls that the bound charges, for `g` hashes of other protocols and up to `m` altered
responses. -/
def ucWork (n : Count) (g m : ℕ) : ℕ :=
  2 ^ 9 * (m + 1) * (n.hash + g) + 2 ^ 44 * (n.key + n.upkeep) + 2 ^ 31 * (n.eval + n.load) +
    2 ^ 9 * (n.value + n.check) + 2 ^ 40 * n.start + 2 ^ 24 * n.finish + 2 ^ 10

variable {Z : Suite} [Nonempty (Fin Z.P.m)] {free : Bytes → Prop}
  (real : ℕ∞ → Env Rom free Leak Bool → ℝ≥0∞) (S : Scheme Bytes (Bridge.RB Bytes Block) Leak)
  (X : Simulator Rom World.strings Leak) (C : Z.Setup)
  (red : (lim : ℕ∞) → (u qH m : ℕ) → Env Rom free Leak Bool → Z.OmuAdv) (k : Numbers)

/-- The error apart from verifiability. -/
noncomputable def bound (F : Z.OmuAdv) (n : Count) (T : ℕ) : ℝ≥0∞ :=
  k.server (against C F) n.key T + 2 * k.client n.start T + n.start / 2 ^ 126

/-- The parties, whose probability of making `E` output `true` is `real`, realise the functionality
without verifiability. Each hash call is tested against each response that may have been altered. -/
def Simulates : Prop :=
  ∀ lim E n g T, Within E Call.srvCalls Call.cliCalls n → Calls E Call.wHash g → 0 < n.key →
    ucWork n g n.finish ≤ T →
    let F := red lim n.key (n.hash + g) n.finish E
    gap (real lim E) (ideal S X false lim E true) ≤ bound C k F n T ∧
      Uses C F T (n.eval + n.finish) ((n.hash + g) * (2 * n.finish + 1) + n.finish)

/-- They realise the verifiable functionality, when clients stop after `R` errors. -/
def SimulatesVerifiable : Prop :=
  ∀ (R : ℕ) E n g T, Within E Call.srvCalls Call.cliCalls n → Calls E Call.wHash g → 0 < n.key →
    ucWork n g 0 + R ≤ T →
    let F := red R n.key (n.hash + g) 0 E
    gap (real R E) (ideal S X true R E true) ≤ bound C k F n T + R / 2 ^ k.e ∧
      Uses C F T (n.eval + n.finish) (n.hash + g + n.finish * S.nOut)

end Sylvanite.Final.Uc
