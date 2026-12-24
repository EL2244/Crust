import MoulinHelped.Model.CleanBound
/-! Forgery from key-only forgery of stock ML-DSA-65. The key is drawn as in FIPS 204, before the two tests that refuse
about 4% of keys, and the simulator reads the public vector t alone. So a forger that the stock verifier accepts never
had help from the key. The forger below runs the adversary once. It takes rho, A and t from the problem, draws the
coins that give rho, writes its own values over H at the points where it signs, and passes every other call to the
problem's H. -/
open Common MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinHelped.Clean
noncomputable section
namespace MoulinHelped.KeyOnly
open Classical Finset Shared.Games Moulin.Proof Common
open Shared.Gauss (Key)
open Common (Layer Nothing Sends)
open Moulin.Proof.Box (X Caps Finds)

/-- The number of hints that are set. -/
def weight (h : Vec 6 Bool) : ℕ := #{i | h i}
/-- Verify_internal with a limit on the number of hints. The stock verifier has the limit 55. -/
def accepts {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (ω : ℕ) (k : PK) (msg : Bytes) (s : Sig) : M Prop := do
  pure ((← verify hash k msg s) ∧ weight s.h ≤ ω)
/-- Key-only forgery of ML-DSA-65 with t given: the forger gets rho, A and t, and no signature. -/
def nma (B : (Key × Mat) × Vec 6 Fq → P (Bytes × Sig)) : ℝ := Pr do
  let a ← sample (unif (Key × Mat)); let s ← sample keyLaw; let f ← B (a, Common.image a.2 s)
  accepts call 55 ⟨a.1, a.2, high (Common.image a.2 s)⟩ f.1 f.2
/-- Key recovery: from A and t, find a secret with coefficients in the key's range and the image t. -/
def recover (B : Mat × Vec 6 Fq → P Pair) : ℝ := Pr do
  let A ← sample (unif Mat); let s ← sample keyLaw; let x ← B (A, Common.image A s)
  pure (Finds A (Common.image A s) x)

variable (C : Caps)
/-- Simulated attempts from t alone. A call at a point that the simulator has not written goes to the problem's hash. -/
def solver {β : Type} (out : Chain.Claim → Chain.State → β) :
    Layer Mat Ask.Reply Chain.Claim (Mat × Vec 6 Fq) (fun _ : Bytes => Out) β where
  σ := Chain.State
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i.1, .start i.1 i.2)
  host x s := Chain.upper (reply (simulate C) x s)
  last o s := pure (out o s)
/-- The layer that simulates key generation, with the coins of the seed given. -/
def toCoreAt (ω : Omega) := { keyFree C with first := fun A => pure ((), A, ω, none) }
/-- The forger draws the coins uniformly among those that give the problem's rho, and hands on the adversary's forgery.
The draw is easy: rho is the low 32 bytes of the number whose digits in base P are the first ten of the twelve coins, so one draws the last two freely, draws the high
part and splits the number into digits. -/
def forger (B : Caller) (i : (Key × Mat) × Vec 6 Fq) : P (Bytes × Sig) := do
  let ω ← sample (given (unif Omega) (rhoOf · = i.1.1))
  (solver C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩)).run ((toCoreAt C ω).run B) (i.1.2, i.2)
/-- The finder hands on the first valid key among the adversary's guesses. -/
def finder (B : Caller) : Mat × Vec 6 Fq → P Pair :=
  (solver C fun o s => (o.2.find? (Finds s.A s.T ·)).getD 0).run ((keyFree C).run B)

variable {G : Setup}
/-- A forgery counts with at most 55 hints. A key or a share counts if the flag is set. -/
def Counts (all : Bool) : Win → Prop | .forged _ _ σ => weight σ.h ≤ 55 | _ => all
/-- The adversary wins, and its output counts. -/
def stock (all onMu : Bool) (o : Win) (s : State G) : X Bool := (· && decide (Counts all o)) <$> adversaryWins onMu o s
/-- An output that does not count becomes a guess out of range. -/
def trim (all : Bool) (o : Win) : Win := if Counts all o then o else .key 0 (fun _ => 16, 0)
/-- The adversary with the simulator, seen from one key. -/
def inner (G : Setup) (all : Bool) (κ : ℕ) (A : Adversary G Win) : Caller :=
  (oneKey G.caps κ).run ((simulator G).run fun i => trim all <$> A i)
/-- The advantage of the forger for one key, and that of the finder if keys and shares count. -/
def advantage (G : Setup) (all : Bool) (κ : ℕ) (A : Adversary G Win) : ℝ :=
  nma (forger G.caps (inner G all κ A)) + if all then recover (finder G.caps (inner G all κ A)) else 0
/-- The bound. The value e pays for an input of H that begins with the first 64 bytes of its own value. -/
def bound (G : Setup) (all : Bool) (A : Adversary G Win) (e : ℝ) : ℝ :=
  G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 + ∑ κ ∈ range G.maxKeys, (1.07 * (advantage G all κ A + e) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133)
/-- The bound on a win on mu, and on a win on the message, which adds the chance of two messages with one mu. -/
def Wins (G : Setup) (A : Adversary G Win) (e e' : ℝ) : Prop := ∀ all,
  (game (stock all true)).chance A ≤ bound G all A e ∧ (game (stock all false)).chance A ≤ bound G all A e + e'
/-- The bound holds for classical adversaries with n oracle calls. -/
def AgainstClassical : Prop := ∀ (G : Setup) (M n : ℕ) (A : Adversary G Win), G.Ok → Sizes G M → n ≤ 2 ^ 258 →
  (∀ i, Law.Calls Move.isOra (A i) n) → Sends Move.isOra A M →
  Wins G A ((n + 4096 * (M + 2)) / 2 ^ 512) ((n + 1024 * (M + 2)) ^ 2 / 2 ^ 513)
/-- The bound holds for adversaries with n queries in superposition in depth d and h classical queries. -/
def AgainstQuantum : Prop := ∀ (G : Setup) (M n d h : ℕ) (A : Quantum.Attacker Unit (Move G) Move.Reply Win), G.Ok → Sizes G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M →
  Wins G A.shadow ((Gains.quantum n d h).search 1 (4096 * (M + 2)) (1 / 2 ^ 512))
    ((Gains.quantum n d h).collide 1 (1024 * (M + 2)) (1 / 2 ^ 512))
end MoulinHelped.KeyOnly
