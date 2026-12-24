import ExactSeeds.Joined.Statement.WholeLong
import ExactSeeds.Joined.Statement.LongForm
import ExactSeeds.Joined.Statement.Played
/-! # The whole protocol: long streams from a cipher, with an instance

`WholeCipher` has one count of parts for all seeds and a figure at three parts, which `ThreeParts` meets. Here batches
and runs have counts of their own, and figures hold on one set-up among nine holders, in the form of `Statement.LongForm`.

**The figures, at the set-up shown.** The model gives a stream the full length of its type. A seed of a batch of 32 attempts takes more than
`2²²` and at most `9 · 2¹⁹` blocks of 128 bits. At `2⁶⁶` starts three equal parts have a price under `2⁻²⁰`, and no three parts have a price under `2⁻²¹`.
**A smaller price is bought by more keys.** The price `2⁻²⁵` needs more than 64 parts, and 128 parts reach it. One block in a part has a
gap of 0. The cost then moves into the terms for `F₀` and for the cipher, which carry no figure. At 128 parts the terms for the cipher
number `192 · 2⁶⁶`, and keys of the cipher may have any length.

**Limits.** All counts in this list are by hand.
* Each solver runs the forger and all honest parties, which expand 70 seeds at a start. The terms for the cipher are read at this work,
  and no figure is given for them.
* The lengths measure padding. One bound serves all indices of a batch, and a batch reads about 5% of its stream, where three equal parts would cost
  about `2⁻²⁹`. The lower limits belong to this set-up. Each set-up with 32 attempts and `f ≥ 1` takes over 1.83 million blocks, or at least 13 parts for `2⁻²⁵`.
  They limit the bound of `CipherByUse`, and no attack is shown that reaches them.
* The file `specs/seed-engine.md` splits the stream of a batch by use into three, keeps spare blocks and reads only the blocks in use. No clause has this
  layout, and no figure here is the estimate of `2⁻³⁶` to `2⁻³³` in `proofs/yedoma.md`. Split by use at these lengths, the masks fill one part, and the price is about `2⁻¹⁸`.
* The file `specs/yedoma.md` admits batches of 64 attempts, where 128 parts would cost `2⁻²⁴` and three parts `2⁻¹⁸·⁶`. No instance has this size.
* The count holds each ask to start by each party. Honest runs for `2⁶⁴` signatures take about `2⁶⁴·⁵` starts, but the caps of the other figures
  admit `2⁶⁷·²`. No claim joins the price to `Suite.once`.
* The claim does not fix how values are read from a stream, so the solvers are cheap for a cheap reading only. Its proof reads a stream as one number.
* The term under pair keys is not split, the set-up fits one corrupt set, and no run on these streams is shown. The limits in the headers of
  `Statement.Whole` and `Statement.WholeLong` stand. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common
open Shares (Engine)
open SeedEngine.Keyed (Counter expanded expanding toLabel prp)
open SeedEngine.Setup.Setting (Serves Joint Wire wiredSimulator setSolver setTerms)
open scoped BigOperators

namespace Suite
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {P : SeedEngine.Setup.Setting}
namespace Keyring.Long
variable {c : ℕ} (L : Y.Long P c) {Blk κ : Type} [Fintype Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk) (z : Cut)
  (C₁ : Counter {b // L.batch b} (fun b => L.Y₁ b) Blk) (C₂ : Counter {b // L.run b} (fun b => L.π.Z b) Blk)
/-- All parts of all labels of seeds are long. -/
def Whole : Prop := ∀ l i, (Y.OfBatch l → L.batch (L.π.part l i)) ∧ (Y.OfRun l → L.run (L.π.part l i))
/-- Both generators are counter mode of the cipher `enc`, within the cut `z`. -/
structure Ciphered : Prop where
  parts : ∀ l i, (L.batch (L.π.part l i) → L.π.count l ≤ z.c₁) ∧ (L.run (L.π.part l i) → L.π.count l ≤ z.c₂)
  blocks : (∀ b, C₁.len b ≤ z.b₁) ∧ ∀ b, C₂.len b ≤ z.b₂
  first : ∀ b : {b // L.batch b}, expanded L.first b = (unif κ).map (C₁.gen enc b)
  second : ∀ b : {b // L.run b}, expanded L.second b = (unif κ).map (C₂.gen enc b)
variable (T : Serves S.E Y.keying P) (W : P.Wiring) (A : Joint Y.keying P (Wire W) Wire.Ans Prop)
/-- The solvers against the cipher, for the long part of number `m` in batches and in runs, under the key `a`. -/
def atBatch (a : S.E.KeyName) (m : ℕ) := (toLabel L.first L.batch m (L.inner T W A a)).via C₁.atLong
def atRun (a : S.E.KeyName) (m : ℕ) := (toLabel L.second L.run m (L.outer T W A a)).via C₂.atLong
/-- The distance of the term for `F` from the terms for `F₀` and for the cipher, for `n₁` labels of batches and `n₂` labels of runs. The terms for
the cipher number `c₁ n₁ + c₂ n₂`. -/
def gap (n₁ n₂ : ℕ) : ℝ :=
  |setTerms T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A - (L.terms T W A +
    ∑ m ∈ range (z.c₁ * n₁), prp S.E.oracle enc (L.atBatch C₁ T W A (.inl S.E.plus) m) +
    ∑ m ∈ range (z.c₂ * n₂), prp S.E.oracle enc (L.atRun C₂ T W A (.inl S.E.plus) m))|
end Keyring.Long

variable (Y P) in
/-- The role of a label. -/
def Keyring.role (l : P.Dg × Y.keying.Label) : Role := if Y.OfBatch l then .batch else if Y.OfRun l then .run else .other
/-- The form of `Statement.LongForm`, for keys whose streams of seeds are tables of blocks. -/
@[reducible] def Keyring.inRows {Blk κ : Type} [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] {z : Cut}
    (same : ∀ l, Y.keying.Ans l.2 = (Y.role P l).Table z Blk (Y.keying.Ans l.2)) (enc : κ → Equiv.Perm Blk) (ctr₁ : Fin z.b₁ ↪ Blk)
    (ctr₂ : Fin z.b₂ ↪ Blk) (F₀ : Y.keying.Key → (b : (Role.rows _ same).B) → (Y.role P b.1).Key κ (Y.keying.Ans b.1.2)) :
    Y.Long P (z.c₁ + z.c₂ + 1) where
  π := Role.rows _ same
  Y₀ b := (Y.role P b.1).Key κ (Y.keying.Ans b.1.2)
  Y₁ b := (Y.role P b.1).Half z Blk κ (Y.keying.Ans b.1.2)
  F₀ := F₀
  first b := (Y.role P b.1).first enc ctr₁
  second b := (Y.role P b.1).second enc ctr₂
  batch b := Y.role P b.1 = .batch
  run b := Y.role P b.1 = .run
  parts l _ := by constructor <;> intro e <;> simp only [Keyring.role] at e <;> split_ifs at e <;> assumption
  count l _ := show (Y.role P l).count z ≤ _ by cases Y.role P l <;> simp only [Role.count] <;> omega
  plain b := (Y.role P b.1).plain enc ctr₁ ctr₂
/-- The premises of `WholeMet` on keys, reading and the set-up. -/
def Keyring.Served (Y : S.Keyring) : Prop := Fintype.card Y.Key = 2 ^ 256 ∧ Y.Reads (1 / 2 ^ 300) 0 ∧
  (∀ A (n : Counts), n.batch.steps + n.batch.tests ≤ 2 ^ 128 → n.steps + n.approvals ≤ 2 ^ 128 →
    reading (S.J A) n (1 / 2 ^ 300) 0 < 1 / 2 ^ 120) ∧
  ∃ P : SeedEngine.Setup.Setting, (Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧ Γ.N ≤ Fintype.card P.Id ∧
      Fintype.card P.Id ≤ 2 ^ 64 ∧ Fintype.card P.H ≤ 32) ∧
    ∀ h₁ h₂ h₃, let P' : SeedEngine.Setup.Setting := { P with hashName := h₁, hashKey := h₂, hashList := h₃ }
      P'.Ok ∧ (∃ T : Serves S.E Y.keying P', ∀ τ, T.fits τ) ∧ ∃ W : P'.Wiring, W.κ.failure = 0
variable (S)
/-- The premises of `WholeMet` on runs, key generation and batches, and each batch has `size` attempts. -/
def Ready (expandA : Rho → Mat) (C : Finset G.H) (size : ℕ) : Prop := G.Fits C (q ^ 11) ∧ G.Sized ∧
  (S.Fits expandA C (q ^ 11) ∧ S.E.Paired 256 ∧ S.E.Rings 256 S.X.used ∧ S.X.width ≤ 2 ^ 32 ∧ S.K.c = 6308 ∧ S.K.g = 630 ∧
    Fintype.card S.E.Place ≤ 2 ^ 20 ∧ (∀ ν, ∃ x z, S.X.parse x = some z ∧ z.salt = ν) ∧
    ∀ x z, S.X.parse x = some z → z.prog.last ≤ 78 ∧ z.prog.nodeChance < 1 / 2 ^ 200) ∧
  ∀ A, (S.J A).D.Sound ∧ (S.J A).Fits A C (q ^ 11) ∧ (S.J A).E.Paired 256 ∧ (S.J A).E.Rings 256 (S.J A).X.used ∧
    (S.J A).X.width ≤ 2 ^ 32 ∧ Fintype.card (S.J A).E.Place ≤ 2 ^ 28 ∧ (∃ x, (S.J A).order x ≠ none) ∧
    (∀ x z, (S.J A).X.parse x = some z → z.prog.last ≤ 151) ∧ ∀ x y, (S.J A).order x = some y → y.r.attempts.length = size
/-- The suite runs on streams from a cipher at the cut `z` and the price `ε`. For blocks of 128 bits there are keys and a set-up that serve, and the
streams of seeds are tables of blocks. For each cipher, all counters, each `F₀` and each forger with at most `2⁶⁶` starts, the gap of the written form
is at most `ε`. -/
def FromCipher (size : ℕ) (z : Cut) (ε : ℝ) : Prop := ∀ (Blk : Type) [Fintype Blk] [Nonempty Blk], Fintype.card Blk = 2 ^ 128 →
  ∃ Y : S.Keyring, Y.Served ∧ ∀ P : SeedEngine.Setup.Setting, ∃ same, ∀ (κ : Type) [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk)
    ctr₁ ctr₂ F₀, let L : Y.Long P _ := Keyring.inRows (z := z) same enc ctr₁ ctr₂ F₀
    let C₁ := Role.counter₁ κ ctr₁ _ same; let C₂ := Role.counter₂ ctr₂ _ same
    L.Whole ∧ L.Ciphered enc z C₁ C₂ ∧ ∀ (T : Serves S.E Y.keying P) (W : P.Wiring) H C cap strong (B : S.Attacker W) s₀ s₁,
      B.Starts s₀ s₁ size → s₀ + s₁ ≤ 2 ^ 66 → L.gap enc z C₁ C₂ T W (whole Y W H C cap strong B) (s₀ + s₁) (size * s₁) ≤ ε
/-- Let all streams of seeds come from a cipher on blocks of 128 bits, in any form, and be read within 1/2 of uniform. Then the most parts times the
longest part pass `n` blocks, at most three parts have a price above `ε`, and a price of `2⁻²⁵` needs more than `parts` parts. -/
def Longer (size n : ℕ) (ε : ℝ) (parts : ℕ) : Prop := ∀ (Y : S.Keyring) (δ : ℝ) (apart : ℕ), Y.Reads δ apart → δ ≤ 1 / 2 →
  ∀ (P : SeedEngine.Setup.Setting) (c : ℕ) (L : Y.Long P c) (Blk κ : Type) [Fintype Blk] [Fintype κ] [Nonempty κ]
    (enc : κ → Equiv.Perm Blk) (z : Cut) C₁ C₂, Fintype.card Blk = 2 ^ 128 → L.Whole → L.Ciphered enc z C₁ C₂ →
    n < z.c₁ * z.b₁ ∧ (z.c₁ ≤ 3 → ε < z.price size) ∧ (z.price size ≤ 1 / 2 ^ 25 → parts < z.c₁)
end Suite
open Suite

/-- **A cipher in counter mode, with counts by use.** The gap is at most the square of the blocks over twice the number of values of a block, for
each part of each counted label. At `2⁶⁶` starts and blocks of 128 bits this is at most the price of the cut. -/
def CipherByUse : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (W : P.Wiring) (C : Finset G.H) (cap s₀ s₁ size c : ℕ)
    (strong : Bool) (B : S.Attacker W) (L : Y.Long P c) (Blk κ : Type) [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ]
    (enc : κ → Equiv.Perm Blk) (z : Cut) C₁ C₂, L.Ciphered enc z C₁ C₂ → B.Starts s₀ s₁ size →
  let gap := L.gap enc z C₁ C₂ T W (whole Y W H C cap strong B) (s₀ + s₁) (size * s₁)
  gap ≤ z.c₁ * (s₀ + s₁) * (z.b₁ * (z.b₁ - 1) / 2 / Fintype.card Blk) +
    z.c₂ * (size * s₁) * (z.b₂ * (z.b₂ - 1) / 2 / Fintype.card Blk) ∧
  (Fintype.card Blk = 2 ^ 128 → s₀ + s₁ ≤ 2 ^ 66 → gap ≤ z.price size)
/-- **The calls of these solvers.** With at most `c'` parts to a label, a solver against `F₀` asks at most `c'` times as often as the solver against `F`
(`SolverCalls`). A solver against the cipher asks for at most the blocks of one part. All call the hash of the engine no more often. Work is not counted. -/
def CipherCalls : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (P : SeedEngine.Setup.Setting)
    (T : Serves S.E Y.keying P) (W : P.Wiring) (A : Joint Y.keying P (Wire W) Wire.Ans Prop) (c : ℕ) (L : Y.Long P c) (Blk κ : Type)
    [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk) (z : Cut) C₁ C₂, L.Ciphered enc z C₁ C₂ → ∀ a m n,
  let D := setSolver T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} a A
  let D₀ := (L.inner T W A a).via (expanding L.first)
  (∀ c', (∀ l, L.π.count l ≤ c') → D.Calls Sum.isRight n → D₀.Calls Sum.isRight (c' * n)) ∧
  (L.atBatch C₁ T W A a m).Calls Sum.isRight z.b₁ ∧ (L.atRun C₂ T W A a m).Calls Sum.isRight z.b₂ ∧
  (D.Calls Sum.isLeft n → D₀.Calls Sum.isLeft n ∧ (L.atBatch C₁ T W A a m).Calls Sum.isLeft n ∧ (L.atRun C₂ T W A a m).Calls Sum.isLeft n)
/-- **A stream is as long as its type.** If all streams of seeds come from the cipher and are read within `δ` of uniform, the blocks of a seed hold
the share `1 - δ` of its values, in each batch that parses under a key and in each run. -/
def LongEnough : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (c apart : ℕ)
    (δ : ℝ) (L : Y.Long P c) (Blk κ : Type) [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk) (z : Cut)
    C₁ C₂, Y.Reads δ apart → L.Whole → L.Ciphered enc z C₁ C₂ → ∀ kid : S.Kid,
  (∀ rid V, (∃ x, kid.J.X.parse x ≠ none) → (1 - δ) * Fintype.card (SeedEngine.Setting.Use.Ans kid.J.E (.seed rid V)) ≤
    (Fintype.card Blk : ℝ) ^ (z.c₁ * z.b₁)) ∧
  ∀ x V, (1 - δ) * Fintype.card (Use.seed (G := G) x V).Ans ≤ (Fintype.card Blk : ℝ) ^ (z.c₂ * z.b₂)
/-- **Figures with an instance** among nine holders, for each ExpandA and corrupt set, with batches of 32 attempts. Each cut with `9 · 2¹⁹` blocks for a
batch and `2¹¹` for a run serves at its price. This is `2⁻²⁰` at three parts and `2⁻²⁵` at 128. At this set-up no form has `2²²` blocks or fewer. -/
def CipherMet : Prop := ∃ Γ, Nine Γ ∧ Γ.σ.delta < 1 ∧ ∀ (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G), S.Ready expandA C 32 ∧
    (∀ z : Cut, 9 * 2 ^ 19 ≤ z.c₁ * z.b₁ → 2 ^ 11 ≤ z.c₂ * z.b₂ → S.FromCipher 32 z (z.price 32)) ∧
    S.FromCipher 32 ⟨3, 3 * 2 ^ 19, 2, 2 ^ 10⟩ (1 / 2 ^ 20) ∧ S.FromCipher 32 ⟨128, 9 * 2 ^ 12, 2, 2 ^ 10⟩ (1 / 2 ^ 25) ∧
    S.Longer 32 (2 ^ 22) (1 / 2 ^ 21) 64
/-- **The figure of `WholeCipher` has an instance** at the same set-up. All parts of all seeds come from the cipher, three to a label, with `3 · 2¹⁹`
blocks in a batch and `2¹³` in a run. The gap at this cut is the gap of that claim. -/
def ThreeParts : Prop := ∃ Γ, Nine Γ ∧ Γ.σ.delta < 1 ∧ ∀ (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G), S.Ready expandA C 32 ∧ ∀ (Blk : Type) [Fintype Blk] [Nonempty Blk], Fintype.card Blk = 2 ^ 128 →
    let z : Cut := ⟨3, 3 * 2 ^ 19, 3, 2 ^ 13⟩
    ∃ Y : S.Keyring, Y.Served ∧ ∀ P : SeedEngine.Setup.Setting, ∃ same, ∀ (κ : Type) [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk)
      ctr₁ ctr₂ F₀, ∃ three, let L : Y.Long P 3 := { Keyring.inRows (z := z) same enc ctr₁ ctr₂ F₀ with count := three }
      let C₁ := Role.counter₁ κ ctr₁ _ same; let C₂ := Role.counter₂ ctr₂ _ same
      L.Whole ∧ L.Ciphered enc z C₁ C₂ ∧ ∀ (T : Serves S.E Y.keying P) (W : P.Wiring) H C cap strong (B : S.Attacker W) s₀ s₁,
        B.Starts s₀ s₁ 32 → s₀ + s₁ ≤ 2 ^ 66 → L.gap enc z C₁ C₂ T W (whole Y W H C cap strong B) (s₀ + s₁) (32 * s₁) < 1 / 2 ^ 20
end ExactSeeds.Joined
