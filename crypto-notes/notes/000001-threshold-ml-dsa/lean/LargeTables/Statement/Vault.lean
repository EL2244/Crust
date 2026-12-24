import LargeTables.Statement.Numbers
import MoulinTables.Statement.Signers

/-! # Frazil for large groups: the profile and the ideal steps

The *vault* holds all secrets of the ideal steps: key generation, the outputs of batches (Lemma 1), Commit, the coin, the number and the verdict. It
also holds the oracle H₊. It tests no rule. The file Signers says when honest holders and the functionality make these calls.

In each of the following points the model differs from proofs/frazil-large.md, and the adversary sees more or names more.

* One call of Commit draws the noise of all honest members of all panels, and shows both sums whole. Commit in proofs/frazil.md, which that file takes over,
  shows them term by term, and for w
  in top digits.
* Attempts share wires, so the share of a member at a place reads the nonces of other attempts too. The adversary names each share as a function of
  all nonces. Only their sum over the honest members of the panel is fixed: k x plus a known value. No test is made on these functions. The first honest
  member takes what the others leave of the sum. The adversary may also move the centre of an honest noise by a real vector.
* The coin is an item of its own in both forms. With one attempt a list, proofs/frazil-large.md makes it a part of the attempt.

Digests are ideal, so a label of H₊ holds the list itself in place of d₁. -/
noncomputable section
namespace LargeTables
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Row Short Plus KeyTest)
open MoulinCores (Chal)
open Moulin (Digits)

/-- What is fixed outside the protocol. All N holders prepare. -/
structure Profile where
  (N f T T₁ T₂ : ℕ)
  /-- Lists are chains of up to 16 positions, or hold one attempt. -/
  chain : Bool
  /-- The panels of the places of y and of w. -/
  (wide : Name → Fin (5 * 256) → Finset (Fin N)) (narrow : Name → Fin (6 * 256) → Finset (Fin N))
  /-- The deviations of a member's noise. -/
  dev : ℝ × ℝ
  /-- The 16 offsets that are hashed, in order. Moulin.ranked is one case. -/
  rank : Mat → Digits → Fin 16 → Fin 8192
  /-- The values of a coin, of 256 bits or more in proofs/frazil-large.md. -/
  Toss : Type
  [tosses : Fintype Toss] [toss : Inhabited Toss]
attribute [instance] Profile.tosses Profile.toss
namespace Profile
variable (p : Profile)
abbrev Party := Fin p.N
/-- The profile of Frazil whose lists and candidates serve here. -/
abbrev base : MoulinTables.Profile := ⟨p.N, p.f, p.T, p.T₁, p.T₂, 0, univ, p.wide, p.narrow, p.dev, p.rank⟩
/-- The longest list. -/
def most : ℕ := if p.chain then 16 else 1
/-- The chance to guess a coin. -/
def luck : ℝ := 1 / Fintype.card p.Toss
/-- The bounds on a profile that the proof over the ideal steps reads. They ask no honest majority, so they admit 100 of 100 beside 99
corrupt holders, and they do not bound the noise from above. The messages ask more (Wire/Rings). -/
structure Ok : Prop where
  /-- Two signer sets share f + 1 members. -/
  overlap : p.N + p.f < 2 * p.T
  sizes : p.N ≤ 256 ∧ p.f + 1 ≤ p.T₁ ∧ p.f + 1 ≤ p.T₂
  panels : ∀ a, (∀ i, #(p.wide a i) = p.T₁) ∧ ∀ i, #(p.narrow a i) = p.T₂
  widths : 0 ≤ p.dev.1 ∧ 0 ≤ p.dev.2 ∧ Row.three.smooth₁ + 32 * 1183 ^ 2 ≤ (p.T₁ - p.f : ℕ) * p.dev.1 ^ 2 ∧
    Row.three.smooth₂ + 1200 ^ 2 ≤ (p.T₂ - p.f : ℕ) * p.dev.2 ^ 2
  ranks : ∀ A w, Injective (p.rank A w)
end Profile

variable (p : Profile)
/-- A list, as d₁ fixes it: signers, message, coin and positions. -/
abbrev Listing := MoulinTables.Listing p.base
/-- The shares a_j in [0, 2^17) as functions of all nonces, the known parts of their sums, and the moves of the centres. -/
structure Split where
  (share₁ : (Name → Pair) → p.Party → Vec 5 Short) (share₂ : (Name → Pair) → p.Party → Vec 6 Short)
  (base₁ : Vec 5 Short) (base₂ : Vec 6 Short) (move₁ : p.Party → Vec 5 ℝ) (move₂ : p.Party → Vec 6 ℝ)
variable {p}
/-- The shares of the honest members of each panel sum to k₁ x₁ or 2 k₂ x₂ of the attempt a, plus the known part, whatever the nonces are. -/
def Split.Sums (s : Split p) (C : Finset p.Party) (a : Name) : Prop := ∀ X : Name → Pair,
  (∀ i, ∑ j ∈ p.wide a i \ C, s.share₁ X j i = Row.three.k₁ * (X a).1 i + s.base₁ i) ∧
  ∀ i, ∑ j ∈ p.narrow a i \ C, s.share₂ X j i = 2 * Row.three.k₂ * (X a).2 i + s.base₂ i
/-- The first member of H takes what the others leave of the total. -/
def completed (H : Finset p.Party) (total : Short) (a : p.Party → Short) (j : p.Party) : Short := if H.min = j then total - ∑ l ∈ H.erase j, a l else a j
/-- The shares, put right for the attempt a. Shares that have their sums stay as they are. -/
def Split.fixed (s : Split p) (C : Finset p.Party) (a : Name) : Split p := { s with
  share₁ := fun X j i => completed (p.wide a i \ C) (Row.three.k₁ * (X a).1 i + s.base₁ i) (s.share₁ X · i) j
  share₂ := fun X j i => completed (p.narrow a i \ C) (2 * Row.three.k₂ * (X a).2 i + s.base₂ i) (s.share₂ X · i) j }
/-- The noise (y_j, y'_j) of party j, which is zero off its panels. -/
def Split.noise (s : Split p) (a : Name) (X : Name → Pair) (j : p.Party) : PMF Pair := indep₂
  (fun i => if j ∈ p.wide a i then gauss p.dev.1 (q * (s.share₁ X j i).val / 2 ^ 17 + s.move₁ j i) else pure 0)
  fun i => if j ∈ p.narrow a i then gauss p.dev.2 (q * (s.share₂ X j i).val / 2 ^ 17 + s.move₂ j i) else pure 0

variable (p) in
/-- The calls of the ideal steps. -/
inductive Ask
  | key
  /-- A new nonce with its μ, a new kit and a new coin. They show nothing. -/
  | nonce (a : Name) | kit (κ : Name) | coin (n : Name)
  /-- Commit by all parties outside C. It shows ∑ y_j - μ and ∑ y'_j + A μ. -/
  | commit (a : Name) (C : Finset p.Party) (split : Split p)
  /-- The oracle H₊. -/
  | plus (κ : p.Toss) (l : Listing p) (i : ℕ)
  /-- A list is complete, and its coin shows. -/
  | complete (l : Listing p)
  /-- The number D = T'(c) + ρ. -/
  | number (a κ : Name) (c : Chal)
  /-- The verdict at the number D, and μ + c s₁ if it is a pass. -/
  | verdict (a κ : Name) (c : Chal) (D : Long)
abbrev Ask.Reply : Ask p → Type
  | key => Option Public | nonce _ | kit _ | coin _ => Unit | commit .. => Vec 5 Fq × Vec 6 Fq | plus .. => Plus
  | complete _ => p.Toss | number .. => Long | verdict .. => Option (Vec 5 Fq)

variable (p) in
/-- All secrets beside the key, and the table of H₊. A name that was not drawn holds zeros. -/
structure Vault where
  (nonces : Name → Pair := 0) (masks : Name → Vec 5 Fq := 0)
  kits : Name → Kit := fun _ => ⟨0, 0, 0⟩
  coins : Name → p.Toss := default
  shifts : p.Toss × Listing p × ℕ → Option Plus := fun _ => none
/-- The true answers. -/
def Vault.answer (key : Key) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .key, V => pure (if KeyTest key.2 then some key.pub else none, V)
  | .nonce a, V => do
    let x ← Row.three.table; let μ ← unif (Vec 5 Fq)
    pure ((), { V with nonces := update V.nonces a x, masks := update V.masks a μ })
  | .kit κ, V => do pure ((), { V with kits := update V.kits κ (← Kit.law) })
  | .coin n, V => do pure ((), { V with coins := update V.coins n (← unif p.Toss) })
  | .commit a C split, V => do
    let y ← each p.N fun j => if j ∈ C then pure 0 else split.noise a V.nonces j
    pure ((modq (∑ j, y j).1 - V.masks a, modq (∑ j, y j).2 + key.1.2.app (V.masks a)), V)
  | .plus κ l i, V => (fun r => (r.1, { V with shifts := r.2 })) <$> MoulinTables.lookUp V.shifts (κ, l, i)
  | .complete l, V => pure (V.coins l.coin, V)
  | .number a κ c, V => pure (statistic key.2 (V.nonces a) c + (V.kits κ).mask, V)
  | .verdict a κ c D, V => pure (if (V.kits κ).Passes (index D) then some (V.masks a + modq (scale c key.2.1)) else none, V)

end LargeTables
