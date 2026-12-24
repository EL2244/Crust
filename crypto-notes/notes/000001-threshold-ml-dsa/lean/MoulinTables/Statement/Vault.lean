import MoulinTables.Statement.Numbers
import Moulin.Statement.Pick

/-! # Frazil in three rounds: the profile and the ideal steps

The *vault* holds all secrets of the ideal steps: key generation, the outputs of batches (Lemma 1), Commit, the coin, Mask and the verdict. It
also holds the oracle `H₊`. It tests no rule. The file `Signers` says when honest preparers and the functionality make these calls.

In each of the following points the model differs from proofs/frazil.md, and the adversary sees more or names more.

* One call of Commit draws the noise of all honest members of all panels, and shows both sums whole. That file shows them term by term, and for `w`
  in top digits.
* The adversary names its pieces of `r` and `r̂`. Only the pieces `υ_U` are drawn for it, since Lemma 4 fails if they are named. It may have any number
  of kits made, and use those that it likes.
* Points enter through sums alone. A member's weighted point of a place is `λ k x + b`, and the adversary names all `λ` and `b`, with `∑ λ = 1` over the
  honest members of the panel (`MoulinCores.Points`). It may also move the centre of an honest noise by a real vector `δ`.

Digests are ideal, so a label of `H₊` holds the list itself in place of `d₁`. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open Moulin (Digits)

/-- Attempts, kits and coins are named by numbers. -/
abbrev Name := ℕ
/-- What is fixed outside the protocol. There are `n₀ = seeds + 1` seeds, and the adversary knows all but one. -/
structure Profile where
  (N f T T₁ T₂ seeds : ℕ)
  preparers : Finset (Fin N)
  /-- The panels of the places of `y` and of `w`. -/
  (wide : Name → Fin (5 * 256) → Finset (Fin N)) (narrow : Name → Fin (6 * 256) → Finset (Fin N))
  /-- The deviations of a member's noise. -/
  dev : ℝ × ℝ
  /-- The 16 offsets that are hashed, in order. `Moulin.ranked` is one case. -/
  rank : Mat → Digits → Fin 16 → Fin 8192
namespace Profile
variable (p : Profile)
abbrev Party := Fin p.N
/-- The bounds on a profile that the proof reads. They ask no honest majority, do not tie `seeds` to the sets of `f` holders, and let panels hold parties
that do not prepare. The file proofs/frazil.md realizes the ideal steps only for `2f + 1 ≤ T`, `n₀ = C(N, f)`, `N ≤ 25` and panels of preparers. -/
structure Ok : Prop where
  /-- Two signer sets share `f + 1` members. -/
  overlap : #p.preparers + p.f < 2 * p.T
  sizes : p.N ≤ 256 ∧ p.seeds + 1 ≤ 5200300 ∧ p.f + 1 ≤ p.T₁ ∧ p.f + 1 ≤ p.T₂
  panels : ∀ a, (∀ i, #(p.wide a i) = p.T₁) ∧ ∀ i, #(p.narrow a i) = p.T₂
  widths : 0 ≤ p.dev.1 ∧ 0 ≤ p.dev.2 ∧ Row.three.smooth₁ + 32 * 1183 ^ 2 ≤ (p.T₁ - p.f : ℕ) * p.dev.1 ^ 2 ∧
    Row.three.smooth₂ + 1200 ^ 2 ≤ (p.T₂ - p.f : ℕ) * p.dev.2 ^ 2
  ranks : ∀ A w, Injective (p.rank A w)
end Profile

/-- The coin `κ`, of 64 bytes. -/
abbrev Toss := Fin 64 → Fin 256
/-- A shift `y⁺`, plus 4 at each place. -/
abbrev Plus := Vec 5 (Fin 9)
def Plus.int (y : Plus) : Vec 5 ℤ := fun i => (y i).val - 4
/-- A position: an attempt with its `w*`, and a kit. -/
structure Position where (attempt : Name) (commit : Digits) (kit : Name)
variable (p : Profile)
/-- A list, as `d₁` fixes it. -/
structure Listing where (signers : Finset p.Party) (msg : Bytes) (coin : Name) (positions : List Position)
/-- The weighted points of a nonce and the moves of the centres, for each member and place. -/
structure Split where
  (unit₁ base₁ : p.Party → Vec 5 Short) (unit₂ base₂ : p.Party → Vec 6 (ZMod (2 ^ 16))) (move₁ : p.Party → Vec 5 ℝ) (move₂ : p.Party → Vec 6 ℝ)
variable {p}
/-- The 16 candidates for `w₁` on `w* + rd(A y⁺)`. -/
def Profile.candidate (p : Profile) (A : Mat) (w : Digits) (y : Plus) (j : Fin 16) : High :=
  let v := w + Moulin.phase (A.app (modq y.int)); Moulin.bucket (Moulin.offsetBy A v (p.rank A v j))
/-- The first admitted challenge among 16. -/
def firstAdmitted (c : Fin 16 → Chal) : Option Chal := ((List.finRange 16).map c).find? fun c => decide (Admitted c)
/-- The units of the honest members of each panel sum to 1. -/
def Split.Sums (s : Split p) (C : Finset p.Party) (a : Name) : Prop :=
  (∀ i, ∑ j ∈ p.wide a i \ C, s.unit₁ j i = 1) ∧ ∀ i, ∑ j ∈ p.narrow a i \ C, s.unit₂ j i = 1
/-- The noise `(y_j, y'_j)` of party `j`, which is zero off its panels. -/
def Split.noise (s : Split p) (a : Name) (x : Pair) (j : p.Party) : PMF Pair := indep₂
  (fun i => if j ∈ p.wide a i then gauss p.dev.1 (q * (s.unit₁ j i * Row.three.k₁ * x.1 i + s.base₁ j i).val / 2 ^ 17 + s.move₁ j i) else pure 0)
  fun i => if j ∈ p.narrow a i then gauss p.dev.2 (q * (s.unit₂ j i * Row.three.k₂ * x.2 i + s.base₂ j i).val / 2 ^ 16 + s.move₂ j i) else pure 0

variable (p) in
/-- The calls of the ideal steps. -/
inductive Ask
  | key
  /-- A new nonce with its `μ`. It shows `e_u`. -/
  | nonce (a : Name) (known : Fin p.seeds → Fin 256 → Short)
  /-- A new kit. It shows the known `υ_U` and `e_o`. -/
  | kit (κ : Name) (known : Fin p.seeds → Fp)
  | coin (n : Name)
  /-- Commit by all parties outside `C`. It shows `∑ y_j - μ` and `∑ y'_j + A μ`. -/
  | commit (a : Name) (C : Finset p.Party) (split : Split p)
  /-- The oracle `H₊`. -/
  | plus (κ : Toss) (l : Listing p) (i : ℕ)
  /-- A list is complete, and its coin shows. -/
  | complete (l : Listing p)
  | mask (a κ : Name) (c : Chal)
  /-- The verdict at the number `D`, and `μ + c s₁` if it is a pass. -/
  | verdict (a κ : Name) (c : Chal) (D : Fp)
abbrev Ask.Reply : Ask p → Type
  | key => Option Public | nonce .. => Fin 256 → Short | kit .. => (Fin p.seeds → Fp) × Dial | coin _ => Unit
  | commit .. => Vec 5 Fq × Vec 6 Fq | plus .. => Plus | complete _ => Toss | mask .. => Fp | verdict .. => Option (Vec 5 Fq)

variable (p) in
/-- All secrets beside the key, and the table of `H₊`. A name that was not drawn holds zeros. -/
structure Vault where
  nonces : Name → Nonce p.seeds := fun _ => ⟨⟨0, 0⟩, 0, 0, 0⟩
  kits : Name → Kit p.seeds := fun _ => ⟨⟨0, 0⟩, 0, 0⟩
  coins : Name → Toss := 0
  shifts : Toss × Listing p × ℕ → Option Plus := fun _ => none
/-- A call of a random function with the table `T`. -/
def lookUp {X : Type} (T : X → Option Plus) (x : X) : PMF (Plus × (X → Option Plus)) :=
  (T x).elim ((fun y => (y, update T x (some y))) <$> unif Plus) fun y => pure (y, T)
/-- The true answers. -/
def Vault.answer (key : Key) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .key, V => pure (if KeyTest key.2 then some key.pub else none, V)
  | .nonce a known, V => do
    let x ← Row.three.table; let r ← unif (Fin 256 → Short); let μ ← unif (Vec 5 Fq)
    let e := (fun i => (product x key.2 i : Short)) - ∑ U, known U - r
    pure (e, { V with nonces := update V.nonces a ⟨⟨known, e⟩, x, r, μ⟩ })
  | .kit κ known, V => do
    let υ ← unif (Fin p.seeds → Fp); let hidden ← unif (Fp × Fp); let E ← Row.three.coin; let o ← unif Dial
    let pieces U := (known U, υ U); let e := o - E.1 - scaledSum pieces hidden
    pure ((υ, e), { V with kits := update V.kits κ ⟨⟨pieces, e⟩, hidden, E⟩ })
  | .coin n, V => do pure ((), { V with coins := update V.coins n (← unif Toss) })
  | .commit a C split, V => do
    let n := V.nonces a
    let y ← each p.N fun j => if j ∈ C then pure 0 else split.noise a n.x j
    pure ((modq (∑ j, y j).1 - n.mask, modq (∑ j, y j).2 + key.1.2.app n.mask), V)
  | .plus κ l i, V => (fun r => (r.1, { V with shifts := r.2 })) <$> lookUp V.shifts (κ, l, i)
  | .complete l, V => pure (V.coins l.coin, V)
  | .mask a κ c, V => pure (statistic key.2 (V.nonces a) c + (V.kits κ).mask, V)
  | .verdict a κ c D, V => pure (if (V.kits κ).Passes .three (index p.seeds D) then some ((V.nonces a).mask + modq (scale c key.2.1)) else none, V)

end MoulinTables
