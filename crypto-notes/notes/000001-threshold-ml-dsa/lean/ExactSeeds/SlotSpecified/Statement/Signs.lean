import ExactSeeds.SlotSpecified.Statement.Met
import ExactSeeds.SlotBatch.Statement.Played
/-! # The whole protocol on slots, on the engine as specified: a key, a batch and a signature

A coordinator has keys dealt, or relays a set-up on a KEM, and all holders admit their runs. It makes a key with them, prepares a batch under the stored key, and
runs the signer on it. The data meet `Instance` of `Statement.Met` with no corrupt holder and no pages under keys, and `F` is not built from the cipher.

**Limits.** A signature is shown unless the stored key is *odd* for the message, as in `SlotBatch.Statement.Played`. `Issues` rules this out for one matrix and hashes
with one challenge, which has weight one in the proof, where SampleInBall runs out of bytes and a party of the specification closes the run.
The functions under seeds and under pair keys are chosen, so they are no PRF, and in the proof they ignore their keys. Their answers in key generation give one seed
and one key in the proof. The claim lets them differ by the name of the run, which the coordinator can search. The key may be odd for each message at an ordinary hash, or its
matrix may miss the premise. Then key generation alone meets `Signs`, so a signature is forced only at hashes such as those of `Issues`. The other answers are chosen for the hash and the message. So the chance 1/8 is no rate over keys. It is the rate of one pass, and in the proof the run is on all 36 attempts, over the cap of 16 in the
specification. The counts leave out the calls of the set-up, admissions and the asks that name streams, approve, fail, close, drop and restart. The coordinator
is some program, and its work is not bounded. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Specified (Sizes Joint Dealing above dealtFresh)
open SeedEngine.Setup.Setting (Serves Wire Hedging Derive reorder hedged)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  (H : Bytes → Out) (C : Finset G.H) (φ : S.Test (S.Kid × Bytes × Sig))
/-- The run of `whole`, with a test of the result, of what the parties have stored, and of their state under each key. -/
def tested (A : Attacker Z P RB) : Joint Z.top P B RB Prop := do
  let (a, m, w) ← A.serve (parties call C fun kid key x (w : (kid : S.Kid) → Store Z kid) =>
      (fun y => (y.1, update w kid y.2)) <$> onStore Z H C kid (streamed kid) key x (w kid))
    (⟨0, fun _ => [], fun _ _ => none⟩, Store.start Z)
  pure (φ a m fun kid => (w kid).1.1)
variable (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn)
/-- The chance of the test in the game from a dealer. -/
def dealtChance (D : Dealing P) (A : Attacker Z P (Dealing.Post.Ans (D := D))) : ℝ :=
  dealtFresh D (above T S.X (filling Z.fill₀) F (tested H C φ A))
/-- The chance of the test in the game from the set-up on a KEM. -/
def kemChance {W : P.Wiring} (D : Hedging W) (A : Attacker Z P (Two (Wire.Ans (W := W)) (Derive.Ans D))) : ℝ :=
  hedged D ((above T S.X (filling Z.fill₀) F (tested H C φ A)).via (reorder D))

/-- There are functions under seeds and under pair keys, with the answers `v` in key generation, on which a coordinator within the small counts passes the test at the rate of one pass, among honest
holders, from each dealer and from each run on a KEM. -/
def Gets (v : Z.top.short.Streams) : Prop := ∃ (F : P.Dg → Z.top.short.Fn) (F' : P.K → P.Known),
  (∀ n k u, F n k (.inl u) = v (.inl u)) ∧
  (∀ D : Dealing P, (∀ k y, D.F k y = F' k (y.1.1, y.1.2, .inr y.2)) → ∃ A : Attacker Z P (Dealing.Post.Ans (D := D)),
    Keeps A (small 1) smallUnder 0 ∧ 1 / 8 ≤ dealtChance H ∅ φ T F D A) ∧
  ∀ (W : P.Wiring) (D : Hedging W), W.F = F' → ∃ A : Attacker Z P (Two (Wire.Ans (W := W)) (Derive.Ans D)),
    Keeps A (small 1) smallUnder 0 ∧ 1 / 8 - Γ.N * Γ.N * W.κ.failure - Γ.N * Γ.N / Fintype.card D.Fresh ≤ kemChance H ∅ φ T F D A
/-- The answers under seeds in key generation are fixed first. Then for each hash and message the run ends with a signature on the
message, or with a stored key that is odd for it. -/
def Paging.Signed (Z : Paging S) (P : SeedEngine.Setup.Setting) : Prop :=
  ∃ (T : Serves S.E Z.top.short P) (v : Z.top.short.Streams), ∀ (H : Bytes → Out) (msg : Bytes), Gets H (Answered H ∅ msg) T v

/-- **A key is stored, and either it is odd or a signature comes out under it,** which needs a batch that has passed, with and without lever (b), with whole and with short
verdicts, and in both ways to give out the key. -/
def Signs : Prop := ∀ lever brief again : Bool, ∃ Γ : Profile, Wide Γ ∧ ∀ expandA : Rho → Mat,
  ∃ (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (z : Sizes) (β : ℕ) (P : SeedEngine.Setup.Setting),
    Z.Instance expandA ∅ z β true lever brief again P ∧ ∀ h₁ h₂ h₃, Z.Signed { P with hashName := h₁, hashKey := h₂, hashList := h₃ }
/-- **A signature comes out** where no key is odd. There are a matrix and an answer such that, if ExpandA gives this matrix and the hash gives this answer on strings
of 48 bytes, no key is odd and the run ends with a signature on the message. ML-DSA is easy to forge there. -/
def Issues : Prop := ∃ (A : Mat) (o : Out), Further.Regular (9 * 1023) A ∧ sampleInBall o ≠ 0 ∧
  ∀ lever brief again : Bool, ∃ Γ : Profile, Wide Γ ∧
  ∃ (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (z : Sizes) (β : ℕ) (P : SeedEngine.Setup.Setting),
    Z.Instance (fun _ => A) ∅ z β true lever brief again P ∧ ∀ h₁ h₂ h₃,
    ∃ (T : Serves S.E Z.top.short { P with hashName := h₁, hashKey := h₂, hashList := h₃ }) (v : Z.top.short.Streams), ∀ H : Bytes → Out,
      (∀ x : Bytes, x.length = 48 → H x = o) → ∀ msg, (∀ kid : S.Kid, ¬ Odd H kid msg) ∧
      Gets H (fun a m st => a.2.1 = msg ∧ Issued H ∅ a m st) T v
end ExactSeeds.SlotBatch.Joined.Specified
