import Pingo.Folding.Statement.FiatShamir
import Pingo.Folding.Prime

/-! # Pingo: the field of the check, and Lemma 4 at the numbers of the design

The check works modulo the prime `P = 2^255 - 19`. A field value is read from 32 bytes of a stream by `fe`. This file bounds
its largest mass and its distance from uniform, and states Lemma 4 of proofs/pingo.md with 37 equations, nine levels and digests of 64 bytes.
The bytes of a stream are taken as uniform and independent. These claims take coins and masks by `fe`, as the specification
does. A game whose coins are exactly uniform uses the general claims with `ε = 1 / P`. -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal

/-- The field of the check. -/
abbrev Fp := ZMod prime

/-- Reads 32 bytes as a little-endian number, clears the top bit and reduces modulo the prime. -/
def fe (b : Fin 32 → Fin 256) : Fp := ((∑ i, (b i).val * 256 ^ i.val) % 2 ^ 255 : ℕ)

/-- The distribution of `fe` on uniform bytes. -/
def feLaw : PMF Fp := (unif (Fin 32 → Fin 256)).map fe

/-- The masks of `n` levels and the value `x_*`, when each is a fixed value (the sum of its other pieces) plus one hidden
piece of its own that `fe` reads from fresh bytes. -/
def masks (n : ℕ) (a : (Fin n → Fp × Fp) × Fp) : PMF ((Fin n → Fp × Fp) × Fp) := do
  let r ← each n fun _ => (do pure (← feLaw, ← feLaw) : PMF (Fp × Fp))
  let z ← feLaw
  pure (a + (r, z))

/-- **The prime.** -/
def IsPrime : Prop := prime.Prime

/-- **The mass of `fe`.** No value has a mass above `2^-254`, the value 0 reaches it, and the distance from uniform is at most
`19 · 2^-255`. So `2n + 1` masks with hidden pieces are within `(2n + 1) · 19 · 2^-255` of uniform. -/
def Mass : Prop :=
  (∀ a, feLaw a ≤ 1 / 2 ^ 254) ∧ feLaw 0 = 1 / 2 ^ 254 ∧ statDist feLaw (unif Fp) ≤ 19 / 2 ^ 255 ∧
    ∀ n a, statDist (masks n a) (unif _) ≤ (2 * n + 1) * (19 / 2 ^ 255)

/-- The shape of the design: 37 equations, nine levels, digests of 64 bytes, and `k` proofs in a view. -/
abbrev design (In View Other : Type) (Reply : Other → Type) (k : ℕ) : Shape := ⟨In, View, Other, Reply, Dig, 37, 9, k⟩

/-- **Lemma 4 (a) at the numbers of the design.** With `Q` calls, a false proof passes with no clash with chance at most
`Q 2^-253`, in both forms, and a clash under fold has chance at most `Q² 2^-512`. The step from (P2) to one system for both maps of
`FooledRead` is not part of the claim. -/
def SoundAtDesign : Prop :=
  ∀ {In View Other α : Type} {Reply : Other → Type} {k : ℕ} (O : (z : Other) → PMF (Reply z))
    (P : Prog (Call (design In View Other Reply k) Fp) (Ans _ Fp) α) (Q : ℕ), P.Calls Call.counts Q →
    (∀ sys see, chance (S := design In View Other Reply k) (unif Dig) feLaw O P (fun L => Fooled sys see L ∧ ¬ Clash L)
      ≤ Q / 2 ^ 253) ∧
    (∀ sys see, chance (S := design In View Other Reply k) (unif Dig) feLaw O P (fun L => FooledRead sys see L ∧ ¬ Clash L)
      ≤ Q / 2 ^ 253) ∧
    chance (S := design In View Other Reply k) (unif Dig) feLaw O P Clash ≤ Q ^ 2 / 2 ^ 512

/-- **Lemma 4 (b) at the numbers of the design.** With `x_*` at any of the 512 places, the 19 values of an honest proof are
within `2^-245 + Q 2^-506` of uniform. For `r ≤ 2^70` proofs, which covers `2^64` blocks of at most 64 proofs, with masks as near to
uniform as `masks` gives them and `Q` calls in all, the distance is at most `r 2^-245 + Q 2^-430`. -/
def HidesAtDesign : Prop :=
  (∀ {In View Other : Type} {Reply : Other → Type} {k : ℕ} (O : (z : Other) → PMF (Reply z)) (X Y : ℕ → Fp) (p : ℕ), p < 512 →
    ∀ (a : (Fin 9 → Fp × Fp) × Fp) (h₀ : Dig) (L : Log (design In View Other Reply k) Fp) (T : Tab (Ans _ Fp)) (Q : ℕ),
      Tab.size T + 9 ≤ Q →
      statDist (lawWith (ro (answers (S := design In View Other Reply k) (unif Dig) feLaw O))
          (logs ((real 9 X Y p (masks 9 a)).serve chain (0, h₀)) L) T)
        (lawWith (ro (answers (S := design In View Other Reply k) (unif Dig) feLaw O))
          (logs ((ideal 9).serve chain (0, h₀)) L) T) ≤ 1 / 2 ^ 245 + Q / 2 ^ 506) ∧
  ∀ {In View Other α : Type} {Reply : Other → Type} {k : ℕ} (O : (z : Other) → PMF (Reply z))
    (A : Client (design In View Other Reply k) Fp (19 * (19 / 2 ^ 255)) α) (q r Q : ℕ), A.Calls Sum.isLeft q →
    A.Calls Sum.isRight r → q + 9 * r ≤ Q → r ≤ 2 ^ 70 →
      statDist (A.run (unif Dig) feLaw O fun j => real 9 j.X j.Y j.p j.M) (A.run (unif Dig) feLaw O fun _ => ideal 9) ≤
        r / 2 ^ 245 + Q / 2 ^ 430

end Pingo.Folding
