import ExactSeeds.Joined.Statement.WholeClaims
import Fips204.ReadsOn.Statement
/-! # Yedoma as a whole, where the last verifier reads on

The parties read SampleInBall on 256 bytes of X and go on with a lighter challenge if these run out.
The verifier of the forgery reads on (`whole` in `Fips204/ReadsOn`). The bounds then hold up to the chance that the run
ends with a commitment hash whose answer is short. -/
noncomputable section
namespace ExactSeeds.Joined.ReadsOn
open Classical Finset Function Common Common.Regularity Suite
open Fips204 (Xof)
open Shares (Engine)
open SeedEngine.Setup.Setting (Serves Joint Wire above wired)
open scoped BigOperators
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P)
  (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (H H' : Bytes → Out) (X : Xof) (C : Finset G.H) (cap : ℕ) (strong : Bool) (B : S.Attacker W)

/-- `Suite.whole` up to its last test: the key, message and signature of the output, and the clauses of `Wins` other than the verifier's. -/
def run : Joint Y.keying P (Wire W) Wire.Ans ((PK × Bytes × Sig) × Prop) := do
  let ((kid, msg, σ), m, w) ← B.serve (parties Y W call C fun kid => onStore Y H C kid (streamed Y W kid))
    (⟨0, fun _ => [], fun _ _ => none⟩, Stores.start)
  let st := (w kid).1
  pure ((.of kid.pk.1 kid.pk.2, msg, σ), (∃ i ∉ C, m.keys i kid ≠ none) ∧ st.attempts C ≤ cap ∧
    if strong then ¬ st.GivenOn H C kid.pk (fun i => (m.keys i kid).getD 0) msg σ else ¬ st.Signed C msg)
/-- The chance of a win with the parties at H and the last verifier at H'. -/
def winsAt : ℝ := wired <| above T S.X F do
  let ((pk, msg, σ), rest) ← run Y W H C cap strong B
  pure ((← accepts (fun x => pure (H' x)) 55 pk msg σ) ∧ rest)
/-- The chance that key, message and signature at the end of the run meet D. -/
def ends (D : PK × Bytes × Sig → Prop) : ℝ := wired (above T S.X F ((fun o => D o.1) <$> run Y W H C cap strong B))
/-- The chance that the run ends with a commitment hash whose answer is short. -/
def finds : ℝ := ends Y T F W X.out C cap strong B fun o => _root_.ReadsOn.RunsOut X.out o.2.2.ct
/-- With one hash this is the design's game, and reading on costs `finds`. -/
def Step : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P)
    (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (C : Finset G.H) (cap : ℕ) (strong : Bool) (B : S.Attacker W),
  (∀ H, winsAt Y T F W H H C cap strong B = wholeGame Y T F W H C cap strong B) ∧
  ∀ X : Xof, winsAt Y T F W X.out (_root_.ReadsOn.whole X) C cap strong B ≤ wholeGame Y T F W X.out C cap strong B + finds Y T F W X C cap strong B
/-- The bounds of `Joined.WholeUnforgeable`. -/
def Lead : Prop := ∀ (X : Xof) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G)
    (h : ∀ A, (S.J A).D.Sound) (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn)
    (W : P.Wiring) (C : Finset G.H) (Q L k r q apart : ℕ) (δ η ε : ℝ)
    (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts), P.Ok → S.Fits expandA C k → (∀ A, (S.J A).Fits A C k) →
    G.Fits C k → Y.Reads δ apart → B.Keeps m n q → m.names ≤ r + 1 → (∀ A, reading (S.J A) n δ apart ≤ η) →
    (∀ A, (S.J A).term n k ≤ ε) → Γ.σ.delta < 1 →
  let H := X.out
  let V : World := .plain H expandA
  let U := Γ.setting
  let B' := Online.toStock V U L (toOnline S.J h V C Q (toOne Y T F W H C r B))
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + G.bound n.runs k
  winsAt Y T F W H (_root_.ReadsOn.whole X) C Q false B ≤ once Y T F W H C Q false B m q k δ apart + (r + 1) * (each + U.theta ^ Q *
    (V.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * U.term (expandA rho))) + Q / 2 ^ 299)) + finds Y T F W X C Q false B ∧
  winsAt Y T F W H (_root_.ReadsOn.whole X) C Q true B ≤ once Y T F W H C Q true B m q k δ apart + (r + 1) * (each + U.theta ^ Q *
    (V.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm U L (expandA rho))) + Q / 2 ^ 299)) + finds Y T F W X C Q true B
/-- The last test reads H' alone: a run is won only if its output passes the games' verifier at H'. The term is 0 if no string of 48 bytes has a short answer. -/
def Pins : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P)
    (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (X : Xof) (C : Finset G.H) (cap : ℕ) (strong : Bool) (B : S.Attacker W),
  (∀ H', winsAt Y T F W X.out H' C cap strong B ≤ ends Y T F W X.out C cap strong B fun o => fixed H' (accepts call 55 o.1 o.2.1 o.2.2) = PMF.pure True) ∧
  ((∀ x, ¬ _root_.ReadsOn.RunsOut X.out x) → finds Y T F W X C cap strong B = 0)
end ExactSeeds.Joined.ReadsOn
