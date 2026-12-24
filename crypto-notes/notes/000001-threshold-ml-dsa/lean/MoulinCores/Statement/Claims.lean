import MoulinCores.Statement.Simulator
import MoulinCores.Statement.Test
import Common.KeyOnly.Statement.Stages
import Common.Smoothing.Statement

/-! # Serac: the theorem

**Model.** `H` is a classical random oracle, and the seed and the matrix are uniform and apart from it. Corruption is static. Key generation,
the batches, Top, the low part, Check, Mask and Release are ideal, and the signers' noise is drawn exactly. No state is copied. The win
is on a new message. The messages that realize the ideal steps (Lemmas 1 and 2 of proofs/serac.md, and the engine) are no part of these claims.

**Against proofs/serac.md.** The terms for collisions and for fresh inputs of the hash stand under the power `1 - 1/α` here, and are paid for each
key. The far end is paid for each test. `Q` counts the attempts that start, and `Q_t` the verdicts that are asked for.

**The end term** is key-only forgery with all of `t` given. General steps lead on from it.
`Common.Ladder.Main.keyOnlyForgery` bounds it by ML-DSA-65's MLWE and SelfTargetMSIS. `Common/LowBits` bounds it by forgery against the stock
signer on ideal draws, with about `2^38` signing queries and a linear program, where Corollary 3 of proofs/key-only.md asks for `10^7`. That step adds `2^-199`,
and the time of its solver is not counted. Keys and nonces from seeds (`Fips204/Statement/Derived`) and a matrix from ExpandA
(`Ladder.EmbedMatrix`) are two further steps. No theorem here joins these steps to the bound. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical

/-- `e_s`. -/
def smoothFactor : ℝ := (1 + bits 110) / (1 - bits 110)
/-- The matrix is good: its cosets are even from the widths `√32 · 1183` and 1183 on. -/
def Good (A : Mat) : Prop := Smoothing.Even (1 / 2 ^ 111) (√32 * 1183) 1183 A
/-- **All but `2^-217` of the matrices are good.** -/
def GoodMatrices : Prop := Smoothing.Mostly (√32 * 1183) 1183 217 111

/-- **What the steps show** (hops 3, 5, 6 and 7). Fix a good matrix and a short key that passes its test. For each caller that is held to
the rules, an event beside the true vault is bounded by its chance beside the blind one, where the terms, `w₁`, the low parts, `e_u` and `D`
are uniform. No oracle appears. -/
def Shows : Prop := ∀ (p : Profile) (N : Counts) (key : Key) (α : ℝ), p.Ok → N.tries ≤ 2 ^ 67 → 2 ≤ α → α ≤ 1024 →
  Good key.1.2 → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2.1 →
  Bounded (α := Prop) ⟨_, ruled (p := p) N key, ({}, {}), (·.1)⟩ ⟨_, blind N key.pub, ({}, 0), (·.1)⟩ fun y =>
    2 * N.tests * bits 167 + smoothFactor ^ (2 * N.tries) * Real.exp (N.tests * loss p.k α) * y ^ (1 - 1 / α)

variable {p : Profile}
/-- The adversary makes at most `h` calls of the hash and `m` other calls. -/
def Adversary.Calls {α : Type} (A : Adversary p α) (h m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧ Law.Calls Sum.isRight A m
/-- Key-only forgery of stock ML-DSA-65 with `t` given, with the terms for collisions and for fresh inputs. Here `n` stands for `Q_h`:
the adversary's calls of the hash, 64 for each other call, and 64 more. -/
def endTerm (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) (h m : ℕ) : ℝ :=
  let n : ℝ := h + 64 * (m + 1)
  World.rom.nma65 true (forger N C A) + n ^ 2 * bits 512 + n * N.tries * bits 3072

/-- **The theorem, for one key.** -/
def Unforgeable : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (α : ℝ),
  p.Ok → #C ≤ p.f → N.tries ≤ 2 ^ 67 → 2 ≤ α → α ≤ 1024 → A.Calls h m →
  Pr (game C N A) ≤ bits 217 + 2 * N.tests * bits 167 +
    smoothFactor ^ (3 * N.tries) * Real.exp (N.tests * loss p.k α) * endTerm C N A h m ^ (1 - 1 / α)

/-- **The bound in numbers.** The far end adds `2^-166` for each test. This is the floor of the bound, `2^-101` at `2^65` tests. Beside it, at up to `2^67`
attempts and `2^65` tests, the end term is raised by at most `0.185 + a/1024` bits from `2^-a` on, which is 0.31 bit at `a = 128`. The value
`2^-128` lies under the floor from `2^38` tests on, and `2^-192` from one test on. -/
def InNumbers : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ),
  p.Ok → #C ≤ p.f → N.tries ≤ 2 ^ 67 → N.tests ≤ 2 ^ 65 → A.Calls h m →
  Pr (game C N A) ≤ bits 217 + N.tests * bits 166 + 2 ^ (0.185 + a / 1024) * max (endTerm C N A h m) (bits a)

/-- The forger calls the hash for the adversary, and at most four times for each other call. -/
def ForgerCalls : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) (h m : ℕ), A.Calls h m →
  ∀ k, Law.Calls (fun _ => true) (forger N C A k) (h + 4 * m)

/-! ## Many keys -/
variable (p) in
/-- The adversary names one of `G` keys in each call, and the key of its forgery. -/
abbrev AnyAdversary (G : ℕ) := Prog (Bytes ⊕ Fin G × Call p) (Two (fun _ => Out) fun x => x.2.Reply) (Fin G × Bytes × Sig)
variable (C : Finset p.Party) (N : Counts) {G : ℕ}
/-- One call under one key, with its book and its vault. -/
def whole (key : Key) (x : Call p) (s : Book p × Vault p) : P (x.Reply × Book p × Vault p) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Book.step C N x s.1).serve (keeper key) s.2
/-- The game with `G` runs of key generation under one profile. The counts hold for each key. `Profiles` gives each key a profile of its own. -/
def gameMany (A : AnyAdversary p G) : P Prop := do
  let key ← sample (each G fun _ => ideal Stock.key)
  let ((g, msg, s), st) ← A.serve (σ := Fin G → Book p × Vault p) (fun
    | .inl x, st => (·, st) <$> call x
    | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> whole C N (key x.1) x.2 (st x.1)) fun _ => ({}, {})
  pure ((← accepts call 55 (key g).pub.pk msg s) ∧ (st g).1.key ≠ none ∧ msg ∉ (st g).1.signed)
/-- The adversary against one key. It guesses a place for this key, and runs the other keys itself. -/
def anyKey [NeZero G] (A : AnyAdversary p G) : Adversary p (Bytes × Sig) := do
  let g ← sample (unif (Fin G)); let key ← sample (each G fun _ => ideal Stock.key)
  let ask := call (R := Two (fun _ => Out) (Call.Reply (p := p)))
  (·.1.2) <$> A.serve (σ := Fin G → Book p × Vault p) (fun
    | .inl x, st => (·, st) <$> ask (.inl x)
    | .inr x, st => if x.1 = g then (·, st) <$> ask (.inr x.2) else
      (fun r => (r.1, update st x.1 r.2)) <$> (whole C N (key x.1) x.2 (st x.1)).via fun y => ask (.inl y)) fun _ => ({}, {})
/-- **`G` keys cost the factor `G`.** -/
def ManyKeys : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (G : ℕ) [NeZero G] (A : AnyAdversary p G),
  Pr (gameMany C N A) ≤ G * Pr (game C N (anyKey C N A)) ∧
  ∀ h m, Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → (anyKey C N A).Calls (h + 4 * m) m

end MoulinCores
