import Moulin.Statement.Mac
import Moulin.Statement.Test
/-! # Conditional release: the response shows only if every opened value was true and the attempt passed

The game has one honest party `i₀`. The environment holds all other shares and plays the coordinator, with no bound on
its running time. For each attempt it makes two calls.

* `check` names the true masks of the rows, the sum of the corrupt parties' shares and the claims, which follow from the
  values `w` and `v` that the coordinator returned. The reply is the third message of `i₀`.
* `release` names the returned sum and the share `z` of the response that `i₀` holds. The reply is its fourth message.

In the real game `i₀` holds the total of the shares less the corrupt part, under uniform keys, and follows the protocol.
In the ideal game a simulator forms both messages. It never sees the masks, and it gets `z` only if all claims are true,
the claim `b = 1` among them, and the returned sum is the true one.

*Ideal here:* preprocessing gives correct shares and uniform keys, and each row serves one claim. The keys are drawn at
`check`, since no earlier message reads them. The environment picks masks, corrupt shares and `z` as late as it likes,
which only helps it. The game holds for any rows and claims. The protocol uses 256 rows for `w`, one for `v` and one for
`b`, and `OpenedDigits`, `OpenedValue` and `AcceptBit` say what its three kinds of claim mean. *Left out:* the first two messages, which are shares of `w` and `v`; further honest parties, whom
pairwise pads join into one; how preprocessing is realized. -/
noncomputable section
namespace Moulin.Cover
open Classical Common Finset Function

/-! ## The algebra -/
/-- `F` has `P^3` elements. -/
def FieldSize : Prop := Fintype.card F = P ^ 3
/-- The product of `F` in coordinates, from `Y^3 = 7`. -/
def FieldProduct : Prop := ∀ x y : F, let a := coords x; let b := coords y
  coords (x * y) = ![a 0 * b 0 + 7 * (a 1 * b 2 + a 2 * b 1), a 0 * b 1 + a 1 * b 0 + 7 * (a 2 * b 2),
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0]
/-- **The messages sum as intended.** Both messages are additive in the shares. On the total, the third is
`∑ Δ_ρ error_ρ - φ`, and the cover is that of `δ = φ + sum`. -/
def Sums : Prop := ∀ (Rows : Type) [Fintype Rows] (κ : Rows → Type) [∀ ρ, Fintype (κ ρ)] (c : (ρ : Rows) → Claim (κ ρ)) (sum : F),
  (∀ S S' : Shares κ, (S + S').masked c = S.masked c + S'.masked c ∧ (S + S').cover sum = S.cover sum + S'.cover sum) ∧
  ∀ (M : Type) [CommRing M] [Algebra M F] (m : (ρ : Rows) → κ ρ → M) (K : Keys Rows), (total m K).masked c = ∑ ρ, K.1 ρ * (c ρ).error (m ρ) - K.2.1 ∧
    (total m K).cover sum = cover (K.2.1 + sum) K.2.2
/-- **The MAC check.** If some error is not 0, the check value is uniform over the keys. So it meets any value that was
fixed without the keys with probability `P^-3`. -/
def MacCheck : Prop := ∀ (Rows : Type) [Fintype Rows] (e : Rows → F), e ≠ 0 →
  (unif (Rows → F)).map (fun Δ => ∑ ρ, Δ ρ * e ρ) = unif F
/-- **The cover** is 0 at `δ = 0`, and uniform on all 1,280 coefficients at every other `δ`. -/
def Hides : Prop := (∀ Δ', cover 0 Δ' = 0) ∧ ∀ δ ≠ 0, (unif (Fin 429 → F)).map (cover δ) = unif (Vec 5 Fp)
/-- **The claim on the commitment.** A digit row has three masks `mw` of the packed commitment, whose true value is
`dw + mw` for a public `dw`. The three values count as one element of `F`, and the claim is true just when the returned `W` is. -/
def OpenedDigits : Prop := ∀ mw dw W : Fin 3 → Fp,
  (⟨basis, coords.symm (W - dw)⟩ : Claim (Fin 3)).error mw = 0 ↔ W = dw + mw
/-- **The claim on `v`.** Its true value is a public linear form `v₀ + ∑ a_k m_k` in the masks of its row. -/
def OpenedValue : Prop := ∀ (κ : Type) [Fintype κ] (a m : κ → Fp) (v₀ v : Fp),
  (⟨fun k => algebraMap Fp F (a k), algebraMap Fp F (v - v₀)⟩ : Claim κ).error m = 0 ↔ v = v₀ + ∑ k, a k * m k
/-- **The claim on the accept bit.** The masks of the cell row are the one-hot bits of the cell of `r`. The claim that the
bits of the cells admitted by `v` sum to 1 is true just when `b = 1`. -/
def AcceptBit : Prop := ∀ (ρ : Row) (v r : Fp),
  (⟨fun j => if Admitted ρ v j then 1 else 0, 1⟩ : Claim (Fin 120)).error
    (fun j => if r.val / 2 ^ 37 = j then (1 : Fp) else 0) = 0 ↔ Accepts ρ v r
/-- **The test at loading.** True sums pass. A shift of the key vector passes for one MAC key `χ` at most, so with
probability `P^-3`. A shift of the MAC key or the tags alone passes only if the shifts give the whole key vector. -/
def Loading : Prop := ∀ (ι : Type) (k : ι → F),
  (∀ χ j, loadError k χ 0 0 0 j = 0) ∧
  (∀ a e t, a ≠ 0 → ∀ χ χ', (∀ j, loadError k χ a e t j = 0) → (∀ j, loadError k χ' a e t j = 0) → χ = χ') ∧
  ∀ χ e t, (e, t) ≠ 0 → (∀ j, loadError k χ 0 e t j = 0) → k = fun j => t j / e
/-- The shifts `(a, e, t)` of one loading. -/
abbrev Shift (ι : Type) := (ι → F) × F × (ι → F)
/-- The MAC key `χ` is drawn once and serves every loading. Each call shows whether the test passes. -/
def loadings {ι : Type} (k : ι → F) : Env (Shift ι) fun _ => Prop :=
  ⟨F, unif F, fun x χ => .pure (∀ j, loadError k χ x.1 x.2.1 x.2.2 j = 0, χ)⟩
/-- The ideal test reads no MAC key. It refuses every shift of the key vector. -/
def idealLoadings {ι : Type} (k : ι → F) : Env (Shift ι) fun _ => Prop := .fixed fun x => x.1 = 0 ∧ ∀ j, x.2.1 * k j = x.2.2 j
/-- **The long-term key bears reuse.** Over `n` loadings with shifts chosen on earlier outcomes, the real test differs from
the ideal one with probability `n P^-3` at most. -/
def Reloading : Prop := ∀ (ι : Type) (k : ι → F) (n : ℕ) (A : Prog (Shift ι) (fun _ => Prop) Prop), A.Calls (fun _ => true) n →
  |(loadings k).Pr A - (idealLoadings k).Pr A| ≤ n / (P : ℝ) ^ 3

/-! ## The game -/
variable (M : Type) [CommRing M] [Algebra M F] {Rows : Type} [Fintype Rows] (κ : Rows → Type) [∀ ρ, Fintype (κ ρ)]
/-- The two calls of one attempt. Masks lie in `M`, which is `F_P` or `F`. -/
inductive Call
  | check (masks : (ρ : Rows) → κ ρ → M) (corrupt : Shares κ) (claims : (ρ : Rows) → Claim (κ ρ))
  | release (sum : F) (z : Vec 5 Fp)
variable {M κ}
/-- A call out of turn gets `none`. -/
abbrev Call.Reply : Call M κ → Type | .check .. => Option F | .release .. => Option (Vec 5 Fp)
/-- Each call is answered once, in order. -/
inductive Stage (α : Type) | fresh | checked (a : α) | done

/-- The honest party. It keeps its shares between the two calls. -/
def real : (x : Call M κ) → Stage (Shares κ) → PMF (x.Reply × Stage (Shares κ))
  | .check m C c, .fresh => (unif (Keys Rows)).map fun K => (some ((total m K - C).masked c), .checked (total m K - C))
  | .release sum z, .checked S => .pure (some (z + S.cover sum), .done)
  | .check .., s => .pure (none, s)
  | .release .., s => .pure (none, s)

/-- The simulator's third message, for a uniform `u` that stands for the true sum. -/
def simCheck (C : Shares κ) (c : (ρ : Rows) → Claim (κ ρ)) (u : F) : F := u - C.masked c
/-- The simulator's fourth message, from the released share or from nothing. -/
def simRelease (C : Shares κ) (sum : F) : Option (Vec 5 Fp) → PMF (Vec 5 Fp)
  | some z => .pure (z - C.cover sum)
  | none => unif _
/-- The simulator behind the ideal gate. The state holds whether all claims are true, the corrupt shares and `u`. -/
def ideal : (x : Call M κ) → Stage (Prop × Shares κ × F) → PMF (x.Reply × Stage (Prop × Shares κ × F))
  | .check m C c, .fresh => (unif F).map fun u => (some (simCheck C c u), .checked (∀ ρ, (c ρ).error (m ρ) = 0, C, u))
  | .release sum z, .checked (valid, C, u) =>
      (simRelease C sum (if valid ∧ sum = u then some z else none)).map fun y => (some y, .done)
  | .check .., s => .pure (none, s)
  | .release .., s => .pure (none, s)

/-- `n` attempts side by side, whose calls the environment interleaves at will. -/
def attempts {α : Type} (n : ℕ) (h : (x : Call M κ) → Stage α → PMF (x.Reply × Stage α)) :
    Env (Fin n × Call M κ) fun x => x.2.Reply where
  σ := Fin n → Stage α
  start := .pure fun _ => .fresh
  answer x s := (h x.2 (s x.1)).map fun r => (r.1, update s x.1 r.2)

/-- **Conditional release.** No environment tells the real game from the ideal one over `n` attempts, but with
advantage `n P^-3`. -/
def Release : Prop := ∀ (M : Type) [CommRing M] [Algebra M F] (Rows : Type) [Fintype Rows] (κ : Rows → Type)
  [∀ ρ, Fintype (κ ρ)] (n : ℕ) (A : Prog (Fin n × Call M κ) (fun x => x.2.Reply) Prop),
  |(attempts n real).Pr A - (attempts n ideal).Pr A| ≤ n / (P : ℝ) ^ 3
/-- **The bound in numbers.** `P^-3` lies between `1.21` and `1.22` times `2^-132`. So `Release` gives `2^-71.7` at `2^60` attempts
and `2^-67.7` at `2^64`, for an adversary of any power. -/
def Numbers : Prop := 1.21 / 2 ^ 132 ≤ 1 / (P : ℝ) ^ 3 ∧ 1 / (P : ℝ) ^ 3 ≤ 1.22 / 2 ^ 132
end Moulin.Cover
