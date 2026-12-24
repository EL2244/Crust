import ExactSeeds.SlotBatch.Statement.WholeLong
import ExactSeeds.SlotBatch.Statement.WholeMet
import ExactSeeds.Joined.Statement.LongForm
/-! # The whole protocol on slots: long streams from a cipher, with an instance

These are the claims of `Joined.Statement.LongMet` on slots. `WholeCipher` has one count of parts and a figure at three parts, which
`ThreeParts` meets. Here batches, runs and covers have counts of their own, and figures hold on the set-up among 25 holders of
`Statement.Met`, in the form of `Joined.Statement.LongForm`.

**The figures, at the set-up shown.** The model gives a stream the full length of its type. A seed of a batch of 36 attempts takes more than
`10⁷` and at most `5 · 2²¹` blocks of 128 bits. At `2⁶⁶` starts three equal parts have a price under `4 · 10⁻⁶`, and no three parts have a price under
`3.6 · 10⁻⁶`, so it is about `2⁻¹⁸`. **A smaller price is bought by more keys.** The price `2⁻²⁵` needs more than 363 parts, and 512 parts reach it. One block
in a part has a gap of 0. The cost then moves into the terms for `F₀` and for the cipher, which carry no figure. At 512 parts the
terms for the cipher number `584 · 2⁶⁶`, and keys of the cipher may have any length.

**Limits.** All counts in this list are by hand.
* Each solver runs the forger and all honest parties, which expand 735,471 seeds at a start. The terms for the cipher are read at this work,
  and no figure is given for them.
* In the figures covers come from `F₀` and have no long part. The file proofs/seed-engine-packed.md takes them so, but at this set-up one label of covers in a batch has
  over `2⁴⁰` bits, thousands of times the seed that is split, and `F₀` gives all of them.
* The lengths measure padding. One bound serves all indices of a batch, and a batch reads about 3% of its stream, where three equal parts would cost
  about `2⁻²⁸`. The lower limits belong to this set-up. They limit the bound of `CipherByUse`, and no attack is shown that reaches them.
* The file specs/seed-engine.md splits the stream of a batch by use into three, keeps spare blocks and reads only the blocks in use. No clause has this
  layout, and no figure here is the estimate of proofs/exact-on-slots.md. Split by use at these lengths, the masks fill one part, and the price is about `2⁻¹⁶`.
* The file specs/yedoma.md admits batches of 64 attempts, where 512 parts would cost `2⁻²³·⁸` and three parts `2⁻¹⁶·⁴`. No instance has this size.
* The count holds each ask to start by each party. Honest runs for `2⁶⁴` signatures take about `2⁶⁵·⁸` starts, but the caps of the other figures
  admit `2⁶⁸·⁶`. No claim joins the price to `Suite.once`.
* The claim does not fix how values are read from a stream, so the solvers are cheap for a cheap reading only. Its proof reads a stream as one number.
* The term under pair keys is not split, the set-up fits one corrupt set, and no run on these streams is shown. The limits of the model in the headers of
  `Statement.Whole`, `Statement.WholeLong` and `Statement.Met` stand. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Engine)
open ExactSeeds.Joined (Cut Role)
open SeedEngine.Keyed (Counter expanded expanding toLabel prp)
open SeedEngine.Setup.Setting (Serves Joint Wire wiredSimulator setSolver setTerms)
open scoped BigOperators

namespace Suite
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {P : SeedEngine.Setup.Setting}
namespace Keyring.Long
variable {c : ℕ} (L : Y.Long P c) {Blk κ : Type} [Fintype Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk) (z : Cut) (c₃ b₃ : ℕ)
  (C₁ : Counter {b // L.batch b} (fun b => L.Y₁ b) Blk) (C₂ : Counter {b // L.run b} (fun b => L.Y₂ b) Blk)
  (C₃ : Counter {b // L.cover b} (fun b => L.π.Z b) Blk)
/-- All parts of all labels of seeds are long. -/
def Whole : Prop := ∀ l i, (Y.OfBatch l → L.batch (L.π.part l i)) ∧ (Y.OfRun l → L.run (L.π.part l i))
/-- All three generators are counter mode of the cipher `enc`. Seeds lie within the cut `z`, and a label of covers with a long part has at most `c₃`
parts, with at most `b₃` blocks in a long one. -/
structure Ciphered : Prop where
  parts : ∀ l i, (L.batch (L.π.part l i) → L.π.count l ≤ z.c₁) ∧ (L.run (L.π.part l i) → L.π.count l ≤ z.c₂) ∧
    (L.cover (L.π.part l i) → L.π.count l ≤ c₃)
  blocks : (∀ b, C₁.len b ≤ z.b₁) ∧ (∀ b, C₂.len b ≤ z.b₂) ∧ ∀ b, C₃.len b ≤ b₃
  first : ∀ b : {b // L.batch b}, expanded L.first b = (unif κ).map (C₁.gen enc b)
  second : ∀ b : {b // L.run b}, expanded L.second b = (unif κ).map (C₂.gen enc b)
  third : ∀ b : {b // L.cover b}, expanded L.third b = (unif κ).map (C₃.gen enc b)
variable (T : Serves S.E Y.keying P) (W : P.Wiring) (A : Joint Y.keying P (Wire W) Wire.Ans Prop)
/-- The solvers against the cipher, for the long part of number `m` in batches, in runs and in covers, under the key `a`. -/
def atBatch (a : S.E.KeyName) (m : ℕ) := (toLabel L.first L.batch m (L.inner T W A a)).via C₁.atLong
def atRun (a : S.E.KeyName) (m : ℕ) := (toLabel L.second L.run m (L.middle T W A a)).via C₂.atLong
def atCover (a : S.E.KeyName) (m : ℕ) := (toLabel L.third L.cover m (L.outer T W A a)).via C₃.atLong
/-- The distance of the term for `F` from the terms for `F₀` and for the cipher, for `n₁` labels of batches, `n₂` labels of runs and `n₃` reads under
each hidden key for covers. -/
def gap (n₁ n₂ n₃ : ℕ) : ℝ :=
  |setTerms T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A - (L.terms T W A +
    ∑ m ∈ range (z.c₁ * n₁), prp S.E.oracle enc (L.atBatch C₁ T W A (.inl S.E.plus) m) +
    ∑ m ∈ range (z.c₂ * n₂), prp S.E.oracle enc (L.atRun C₂ T W A (.inl S.E.plus) m) +
    ∑ a ∈ coverKeys S, ∑ m ∈ range (c₃ * n₃), prp S.E.oracle enc (L.atCover C₃ T W A a m))|
end Keyring.Long

variable (Y P) in
/-- The role of a label. -/
def Keyring.role (l : P.Dg × Y.keying.Label) : Role := if Y.OfBatch l then .batch else if Y.OfRun l then .run else .other
/-- The form of `Joined.Statement.LongForm`, for keys whose streams of seeds are tables of blocks. No part of a cover is long. -/
@[reducible] def Keyring.inRows {Blk κ : Type} [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] {z : Cut}
    (same : ∀ l, Y.keying.Ans l.2 = (Y.role P l).Table z Blk (Y.keying.Ans l.2)) (enc : κ → Equiv.Perm Blk) (ctr₁ : Fin z.b₁ ↪ Blk)
    (ctr₂ : Fin z.b₂ ↪ Blk) (F₀ : Y.keying.Key → (b : (Role.rows _ same).B) → (Y.role P b.1).Key κ (Y.keying.Ans b.1.2)) :
    Y.Long P (z.c₁ + z.c₂ + 1) where
  π := Role.rows _ same
  Y₀ b := (Y.role P b.1).Key κ (Y.keying.Ans b.1.2)
  Y₁ b := (Y.role P b.1).Half z Blk κ (Y.keying.Ans b.1.2)
  Y₂ b := (Y.role P b.1).Row z Blk (Y.keying.Ans b.1.2)
  F₀ := F₀
  first b := (Y.role P b.1).first enc ctr₁
  second b := (Y.role P b.1).second enc ctr₂
  third _ := id
  batch b := Y.role P b.1 = .batch
  run b := Y.role P b.1 = .run
  cover _ := False
  parts l _ := by refine ⟨?_, ?_, False.elim⟩ <;> intro e <;> simp only [Keyring.role] at e <;> split_ifs at e <;> assumption
  count l _ := show (Y.role P l).count z ≤ _ by cases Y.role P l <;> simp only [Role.count] <;> omega
  plain b := ⟨((Y.role P b.1).plain enc ctr₁ ctr₂).1, ((Y.role P b.1).plain enc ctr₁ ctr₂).2, fun _ => PMF.map_id _⟩
/-- The premises of `Suite.Served` on given keys. -/
def Keyring.Served (Y : S.Keyring) : Prop := Fintype.card Y.Key = 2 ^ 256 ∧ Y.Reads (1 / 2 ^ 300) 0 ∧
  (∀ A (n : Counts), n.batch.steps + n.batch.tests ≤ 2 ^ 128 → n.steps + n.approvals ≤ 2 ^ 128 →
    reading (S.J A) n (1 / 2 ^ 300) 0 < 1 / 2 ^ 120) ∧
  ∃ P : SeedEngine.Setup.Setting, (Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧ Γ.N ≤ Fintype.card P.Id ∧
      Fintype.card P.Id ≤ 2 ^ 64 ∧ Fintype.card P.H ≤ 32) ∧
    ∀ h₁ h₂ h₃, let P' : SeedEngine.Setup.Setting := { P with hashName := h₁, hashKey := h₂, hashList := h₃ }
      P'.Ok ∧ (∃ T : Serves S.E Y.keying P', ∀ τ, T.fits τ) ∧ ∃ W : P'.Wiring, W.κ.failure = 0
variable (S)
/-- The suite runs on streams from a cipher at the cut `z` and the price `ε`. For blocks of 128 bits there are keys and a set-up that serve, and the
streams of seeds are tables of blocks. For each cipher, all counters, each `F₀` and each forger with counted calls and at most `2⁶⁶` starts, the gap
of the form of `Joined.Statement.LongForm` is at most `ε`. -/
def FromCipher (size : ℕ) (z : Cut) (ε : ℝ) : Prop := ∀ (Blk : Type) [Fintype Blk] [Nonempty Blk], Fintype.card Blk = 2 ^ 128 →
  ∃ Y : S.Keyring, Y.Served ∧ ∀ P : SeedEngine.Setup.Setting, ∃ same, ∀ (κ : Type) [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk)
    ctr₁ ctr₂ F₀, let L : Y.Long P _ := Keyring.inRows (z := z) same enc ctr₁ ctr₂ F₀
    let C₁ := Role.counter₁ κ ctr₁ _ same; let C₂ := Role.counter₂ ctr₂ _ same
    let C₃ : Counter {b // L.cover b} (fun b => L.π.Z b) Blk := ⟨fun b => b.2.elim, fun b => b.2.elim, fun b => b.2.elim⟩
    L.Whole ∧ L.Ciphered enc z 0 0 C₁ C₂ C₃ ∧ ∀ (T : Serves S.E Y.keying P) (W : P.Wiring) H C cap strong (B : S.Attacker W) s₀ s₁ k n pairs,
      B.Starts s₀ s₁ size → B.Keeps k n pairs → s₀ + s₁ ≤ 2 ^ 66 →
      L.gap enc z 0 C₁ C₂ C₃ T W (whole Y W H C cap strong B) (s₀ + s₁) (size * s₁) (coverReads k n) ≤ ε
/-- Let all streams of seeds come from a cipher on blocks of 128 bits, in any form, and be read within 1/2 of uniform. Then the most parts times the
longest part pass `n` blocks, at most three parts have a price above `ε`, and a price of `2⁻²⁵` needs more than `parts` parts. -/
def Longer (size n : ℕ) (ε : ℝ) (parts : ℕ) : Prop := ∀ (Y : S.Keyring) (δ : ℝ) (apart : ℕ), Y.Reads δ apart → δ ≤ 1 / 2 →
  ∀ (P : SeedEngine.Setup.Setting) (c : ℕ) (L : Y.Long P c) (Blk κ : Type) [Fintype Blk] [Fintype κ] [Nonempty κ]
    (enc : κ → Equiv.Perm Blk) (z : Cut) c₃ b₃ C₁ C₂ C₃, Fintype.card Blk = 2 ^ 128 → L.Whole → L.Ciphered enc z c₃ b₃ C₁ C₂ C₃ →
    n < z.c₁ * z.b₁ ∧ (z.c₁ ≤ 3 → ε < z.price size) ∧ (z.price size ≤ 1 / 2 ^ 25 → parts < z.c₁)
end Suite
open Suite

/-- **A cipher in counter mode, with counts by use.** The gap is at most the square of the blocks over twice the number of values of a block, for
each part of each counted label. At `2⁶⁶` starts, blocks of 128 bits and no long part of a cover this is at most the price of the cut. -/
def CipherByUse : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (W : P.Wiring) (C : Finset G.H) (cap s₀ s₁ size c pairs : ℕ)
    (strong : Bool) (B : S.Attacker W) (L : Y.Long P c) (k : SeedEngine.Setting.Counts) (n : Counts) (Blk κ : Type) [Fintype Blk]
    [Nonempty Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk) (z : Cut) (c₃ b₃ : ℕ) C₁ C₂ C₃, L.Ciphered enc z c₃ b₃ C₁ C₂ C₃ →
    B.Starts s₀ s₁ size → B.Keeps k n pairs →
  let gap := L.gap enc z c₃ C₁ C₂ C₃ T W (whole Y W H C cap strong B) (s₀ + s₁) (size * s₁) (coverReads k n)
  gap ≤ z.c₁ * (s₀ + s₁) * (z.b₁ * (z.b₁ - 1) / 2 / Fintype.card Blk) +
    z.c₂ * (size * s₁) * (z.b₂ * (z.b₂ - 1) / 2 / Fintype.card Blk) +
    #(coverKeys S) * (c₃ * coverReads k n * (b₃ * (b₃ - 1) / 2 / Fintype.card Blk)) ∧
  (Fintype.card Blk = 2 ^ 128 → s₀ + s₁ ≤ 2 ^ 66 → c₃ = 0 → gap ≤ z.price size)
/-- **The calls of these solvers.** With at most `c'` parts to a label, a solver against `F₀` asks at most `c'` times as often as the solver against `F`
(`SolverCalls`). A solver against the cipher asks for at most the blocks of one part. All call the hash of the engine no more often. Work is not counted. -/
def CipherCalls : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (P : SeedEngine.Setup.Setting)
    (T : Serves S.E Y.keying P) (W : P.Wiring) (A : Joint Y.keying P (Wire W) Wire.Ans Prop) (c : ℕ) (L : Y.Long P c) (Blk κ : Type)
    [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk) (z : Cut) (c₃ b₃ : ℕ) C₁ C₂ C₃,
    L.Ciphered enc z c₃ b₃ C₁ C₂ C₃ → ∀ a m n,
  let D := setSolver T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} a A
  let D₀ := (L.inner T W A a).via (expanding L.first)
  (∀ c', (∀ l, L.π.count l ≤ c') → D.Calls Sum.isRight n → D₀.Calls Sum.isRight (c' * n)) ∧
  (L.atBatch C₁ T W A a m).Calls Sum.isRight z.b₁ ∧ (L.atRun C₂ T W A a m).Calls Sum.isRight z.b₂ ∧
  (L.atCover C₃ T W A a m).Calls Sum.isRight b₃ ∧ (D.Calls Sum.isLeft n → D₀.Calls Sum.isLeft n ∧
    (L.atBatch C₁ T W A a m).Calls Sum.isLeft n ∧ (L.atRun C₂ T W A a m).Calls Sum.isLeft n ∧ (L.atCover C₃ T W A a m).Calls Sum.isLeft n)
/-- **A stream is as long as its type.** If all streams of seeds come from the cipher and are read within `δ` of uniform, the blocks of a seed hold
the share `1 - δ` of its values, in each batch that parses under a key and in each run. -/
def LongEnough : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (c apart : ℕ)
    (δ : ℝ) (L : Y.Long P c) (Blk κ : Type) [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk) (z : Cut)
    c₃ b₃ C₁ C₂ C₃, Y.Reads δ apart → L.Whole → L.Ciphered enc z c₃ b₃ C₁ C₂ C₃ → ∀ kid : S.Kid,
  (∀ rid V, (∃ x, kid.J.X.parse x ≠ none) → (1 - δ) * Fintype.card (SeedEngine.Setting.Use.Ans kid.J.E (.seed rid V)) ≤
    (Fintype.card Blk : ℝ) ^ (z.c₁ * z.b₁)) ∧
  ∀ x V, (1 - δ) * Fintype.card (Use.seed (G := G) x V).Ans ≤ (Fintype.card Blk : ℝ) ^ (z.c₂ * z.b₂)
/-- **Figures with an instance** among 25 holders on nine slots, with and without lever (b), with whole and with short verdicts, in both ways to
give out the key, for each ExpandA and corrupt set. Each cut with `5 · 2²¹` blocks for a batch and `2¹³` for a run serves at its price. This is
`4 · 10⁻⁶` at three parts and `2⁻²⁵` at 512. At this set-up no form has `10⁷` blocks or fewer. -/
def CipherMet : Prop := ∀ lever brief again : Bool, ∃ Γ, Wide Γ ∧ ∀ (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G), RunsMet G C lever brief ∧ S.Met expandA C lever brief again ∧
    (∀ A x y, (S.J A).order x = some y → y.r.attempts.length = 36) ∧
    (∀ z : Cut, 5 * 2 ^ 21 ≤ z.c₁ * z.b₁ → 2 ^ 13 ≤ z.c₂ * z.b₂ → S.FromCipher 36 z (z.price 36)) ∧
    S.FromCipher 36 ⟨3, 3495254, 2, 2 ^ 12⟩ (4 / 10 ^ 6) ∧ S.FromCipher 36 ⟨512, 5 * 2 ^ 12, 2, 2 ^ 12⟩ (1 / 2 ^ 25) ∧
    S.Longer 36 (10 ^ 7) (3.6 / 10 ^ 6) 363
/-- **The figure of `WholeCipher` has an instance** at the same set-ups. All parts of all seeds come from the cipher, three to a label, with 3,495,254
blocks in a batch and `2¹³` in a run, and no part of a cover is long. The gap at this cut is the gap of that claim. -/
def ThreeParts : Prop := ∀ lever brief again : Bool, ∃ Γ, Wide Γ ∧ ∀ (expandA : Rho → Mat) (C : Finset (Fin Γ.N)), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (S : Suite Γ G), RunsMet G C lever brief ∧ S.Met expandA C lever brief again ∧
    (∀ A x y, (S.J A).order x = some y → y.r.attempts.length = 36) ∧
    ∀ (Blk : Type) [Fintype Blk] [Nonempty Blk], Fintype.card Blk = 2 ^ 128 →
    let z : Cut := ⟨3, 3495254, 3, 2 ^ 13⟩
    ∃ Y : S.Keyring, Y.Served ∧ ∀ P : SeedEngine.Setup.Setting, ∃ same, ∀ (κ : Type) [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk)
      ctr₁ ctr₂ F₀, ∃ three, let L : Y.Long P 3 := { Keyring.inRows (z := z) same enc ctr₁ ctr₂ F₀ with count := three }
      let C₁ := Role.counter₁ κ ctr₁ _ same; let C₂ := Role.counter₂ ctr₂ _ same
      let C₃ : Counter {b // L.cover b} (fun b => L.π.Z b) Blk := ⟨fun b => b.2.elim, fun b => b.2.elim, fun b => b.2.elim⟩
      L.Whole ∧ L.Ciphered enc z 0 0 C₁ C₂ C₃ ∧ ∀ (T : Serves S.E Y.keying P) (W : P.Wiring) H C cap strong (B : S.Attacker W) s₀ s₁ k n pairs,
        B.Starts s₀ s₁ 36 → B.Keeps k n pairs → s₀ + s₁ ≤ 2 ^ 66 →
        L.gap enc z 3 C₁ C₂ C₃ T W (whole Y W H C cap strong B) (s₀ + s₁) (36 * s₁) (coverReads k n) < 4 / 10 ^ 6
end ExactSeeds.SlotBatch.Joined
