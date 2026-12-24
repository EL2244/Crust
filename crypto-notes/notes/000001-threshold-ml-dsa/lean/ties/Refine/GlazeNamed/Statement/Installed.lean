import Refine.GlazeNamed.Statement.Own
/-! # Install and Rate of the game beside the code

The game's Install calls typed oracles. On a table that holds the values of cSHAKE256 and SHAKE256 on the code's byte forms, it gives the verdict and the name
of the text that the crate computes (Refine.Glaze.installing). Such a table is one point among those that the game draws, so the claim carries no bound. -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes Dig Mat Rho fixed)
open Common.KeyOnly (Public)
open Fips204 (real sampleInBall)
open Mldsa (read par used)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

/-- Two words at a time, until the first is at least 2^28. -/
def words : Flow → ℕ → Option (Spec.Words × ℕ) := firstKept 16 fun b =>
  if 2 ^ 28 ≤ number (b.take 8) then some (.ofNat _ (number (b.take 8)), .ofNat _ (number (b.drop 8))) else none
/-- What a trial reads of its stream: mu, the cells, the values for t0, and the words of seven noises. -/
def trialOf (f : Flow) : Option Named.Trial := (draws (words f) (7 * 128) 6208).map fun w =>
  (string 64 f 0, fun i => (number (read f (64 + 2 * i) 2) : ℕ), fun i => .ofNat _ (number (read f (64 + 2 * (1536 + i)) 2)),
    fun a j => w.1.getD (128 * a + j) 0)
variable {Y : Setup} (g : Y.Tables) (r : params.Row) (d : params.Derived) (σ : Row)
/-- The table holds the crate's hash, its digests of files and of picks, and its names at the row r. A void trial counts as 48 zero bytes. -/
structure Filed : Prop where
  hash : ∀ x, str (hashed g x) = real.h x 256
  basis : ∀ rho file, str (g (.inr (.basis rho file))) = Centred.basis (str rho) file
  picks : ∀ l, str (g (.inr (.picks l))) = digest cshake "glaze/rate-picks" [(List.ofFn l).flatMap (·.getD (.replicate 48 0))]
  names : ∀ bd pd, nameBytes (σ.number, g (.inr (.name σ bd pd))) = Centred.steeringName r d (str bd) (str pd)
/-- The table holds what each trial under the digest bd reads of its stream, so these draws end. -/
def Tried (bd : Dig) : Prop := ∀ t : Fin 4096, trialOf (stream cshake "glaze/rate" [str bd, Centred.rowName r, two t]) =
  some (g (.inr (.trial bd [65, σ.bits, σ.T', σ.dev₁, σ.dev₂, σ.dev₀] t)))
/-- SampleInBall ends within 256 bytes on each commitment hash of each trial. -/
def Balls (R : JointTest.Rules) (a : Rho × Mat) (bd : Dig) : Prop := ∀ t j,
  let x : Named.Trial := g (.inr (.trial bd [65, σ.bits, σ.T', σ.dev₁, σ.dev₂, σ.dev₀] t))
  let k : Public := (a, Common.modq ((fun i => ((x.2.2.1 i).val : ℤ) - 4095 : Common.Vec 6 ℤ) + 8192))
  (sampleInBall (par .MlDsa65) real used (real.h (str x.1 ++ Common.w1Encode (R.high k x.2.1 j)) 48)).isSome

/-- **Install of the game gives the verdict and the name of the code**, on each string, at a numbered row for ML-DSA-65 and under the game's matrix and list.
The game takes a kept pass just if the code does. With no kept pass, the draws of Rate and SampleInBall must end. -/
def SameInstall : Prop := ∀ (Y : Setup) (g : Y.Tables) r d n (p : fips.Public) A A' (a : Rho × Mat) (list : List ℕ) (file : Bytes) kept (pass : Option Dig),
  let σ := Y.Δ.row n; let bd : Dig := g (.inr (.basis a.1 file))
  σ ∈ rows → Prints r σ → n = σ.number → p.format = .MlDsa65 → HEq A A' → SameMatrix A' (a, 0) → bytes p.rho.val = str a.1 →
  (n ∈ list ↔ ∃ S, Y.Δ.listed S n) → Y.rules n file = Y.Δ.steering n file → Filed g r d σ →
  (kept.filter fun x : ℕ × Bytes × Bytes => x.1 = n ∧ x.2.1 = str bd).map (·.2.2) = pass.map str →
  (pass = none → Tried g r σ bd ∧ Balls g σ (Y.rules n file) a bd) →
  ∃ y sn, Centred.install p A list (some r) file kept = some y ∧ fixed (publicly g) (Named.install Y.G a n file pass) = .pure sn ∧
    sn.map nameBytes = y.toOption.map fun x => Centred.steeringName r d x.1 x.2
/-- Witness: at each printed row some table of values that the oracles can give holds the crate's values, and it holds the trials under a digest if their draws
end. No claim shows that the draws or SampleInBall end at the crate's hashes, so only a call with a kept pass is shown to meet all premises on the table.
The premises on public part, matrix and list are not tried. -/
def FiledMet : Prop := ∀ (Y : Setup) r d σ (bd : Dig), Prints r σ → ∃ g : Y.Tables, Y.Drawn g ∧ Filed g r d σ ∧
  ((∀ t : Fin 4096, (trialOf (stream cshake "glaze/rate" [str bd, Centred.rowName r, two t])).isSome) → Tried g r σ bd)

end Refine.Glaze.Play
