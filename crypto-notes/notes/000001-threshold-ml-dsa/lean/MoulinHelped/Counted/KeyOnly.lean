import MoulinHelped.Counted.ForgeryNumbers
import MoulinHelped.Model.Bytes.CleanBound
/-! # Helped Moulin on bytes: the bound over key-only forgery, with a counted forger

The game, the machine, its premises and the costs are those of `Counted/Forgery`. The bound is that of
`Model/Bytes/CleanBound`,
where a program of the machine takes the place of the named forger. The program draws streams only for the parties of
each run.
Its own steps are those of the solver of SelfTargetMSIS (`Counted/ForgeryNumbers`): a fixed part of 2^96.4, and a part
in
proportion to the number of parties and of messages. The key-only game shows t, one uncounted step from the published
game. The adversary outputs a forgery with at most 55 hints, as the stock decoder gives. -/
open Cost MoulinHelped.Counted.Forgery
noncomputable section
namespace MoulinHelped.Counted.KeyOnly
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.Counted (Prices Caps Given)
open MoulinHelped.CleanOnBytes (own)
variable {G : Setup} (k : Kit G) (x : Caps) (y : Prices) (E : Library) (c : ℕ → ℕ → ℕ)

instance : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
/-- One program against ML-KEM for each of the two wins (on the digest and on the message), and one forger for each key. -/
structure Family where (kem : Bool → Reduction) (forger : ℕ → Reduction)
variable (F : Family)
/-- The forger's chance of key-only forgery of ML-DSA-65 with t given, plus 4 ε T for the sampler, where T is its own
steps. -/
def advantage (A : Forgery.Adversary G Win) (κ : ℕ) : ℝ := KeyOnly.nma (runs E A (F.forger κ) _ _ _) + 4 * x.ε * spent x y (c 2) G
/-- The bound over ideal channels at these chances, with the term e for an input of H that begins with its own value, and
the terms of ML-KEM. -/
def loss (A : Forgery.Adversary G Win) (b : Bool) (e : ℝ) : ℝ := G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 +
  ∑ κ ∈ range G.maxKeys, (1.07 * (advantage x y E c F A κ + e) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) + Counted.kemTerms k (cca k E A (F.kem b))
/-- The programs are fast, and the bound holds against classical adversaries with n oracle calls and against quantum
adversaries with n calls in depth d. -/
def Forging (A : Forgery.Adversary G Win) : Prop := (∀ b, KemFast k x y E c A (F.kem b)) ∧
  (∀ κ < G.maxKeys, Fast x y E (c 2) A (F.forger κ) ((Shared.Gauss.Key × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) true) ∧
  (Clean.Sizes G x.M → ∀ b,
    (∀ n ≤ 2 ^ 258, (∀ i, Law.Calls Call.isOra (A i) n) → let m : ℝ := 2 * n + own x.M
      Forgery.win k (adversaryWins b) A ≤ loss k x y E c F A b (m / 2 ^ 512) + 5 * m / 2 ^ 256 + 7 * m ^ 2 / 2 ^ 512) ∧
    ∀ (Q : Quantum.Attacker _ _ _ Win) n d h, n + d + h ≤ 2 ^ 258 → Q.Caps Call.isOra 1 n d h → A = Q.shadow →
      let m : ℝ := 2 * h + own x.M; let u := 4 * √(d * n / 2 ^ 256) + 6 * √(2 * d * n * own x.M / 2 ^ 512)
      Forgery.win k (adversaryWins b) A ≤ (u + √(loss k x y E c F A b ((√(m / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2) + 5 * m / 2 ^ 256 +
        6 * m ^ 2 / 2 ^ 512 + 2 * MoulinMajority.Mix.price (3 * n) (3 * d) m (1 / 2 ^ 512))) ^ 2)
/-- Each output of the adversary is a forgery with at most 55 hints. -/
def Decoded (A : Forgery.Adversary G Win) : Prop := ∀ i, Leaves (KeyOnly.Counts false) (A i)
/-- One family of programs serves all prices and adversaries. -/
def Claims : Prop := Given fun _ k x E => ∃ F : Family, ∀ y, let E := { E y with toll := toll y }
  ∀ A, Forgery.Brief x A → Decoded A → Forging k x y E Numbers.c F A
/-- The premises on the adversary can be met together. -/
def Met : Prop := ∀ (G : Setup) (x : Caps), 2 ^ 17 ≤ x.B → ∃ A : Forgery.Adversary G Win, Forgery.Brief x A ∧ Decoded A
end MoulinHelped.Counted.KeyOnly
