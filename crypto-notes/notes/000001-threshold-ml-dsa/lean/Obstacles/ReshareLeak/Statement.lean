import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Int.Defs

/-!
# A resharing step whose verdict reads a secret

The model follows one coefficient of a key through a refresh at 2 of 3. Parties 1 and 2 deal, and party 3 receives
the sum of two words, each a point of a dealer's line under a pad. The check that the point lies on the summed line
is ideal, and shows its verdict alone. The coordinator and party 2 are corrupt.

The claims are exact statements on one run, with no probability and no running time. The public key is left out, so
that a leaked parity is news to the adversary rests on MLWE, outside this model. More coefficients, receivers and
runs, other indexes, and a wrap under an honest coordinator are outside it too.
-/

namespace ReshareLeak

/-- The modulus of ML-DSA. -/
def q : ℤ := 8380417

/-- The prime in which the coordinator adds words. It is 1 modulo `q`. -/
def P : ℤ := 240 * q * 2 ^ 13 + 1

/-- The centred representative of a residue modulo `P`. -/
def centred (v : ℤ) : ℤ := if P / 2 < v then v - P else v

/-- The receiving step in the form that leaks, on the integer sum of the pads and the delivered word. -/
def recvFaulty (pads x : ℤ) : Option ℤ := some (centred ((x - pads) % P) % q)

/-- A mutant of the repair that tests the range after the pads are removed, for `ν` dealers. It still leaks. -/
def recvLate (ν pads x : ℤ) : Option ℤ := if ν * q ≤ x - pads then none else some ((x - pads) % q)

/-- The repair, which tests the range of the delivered word. -/
def recvFixed (ν pads x : ℤ) : Option ℤ := if ν * q ≤ x then none else some ((x - pads) % q)

/-- What a dealer holds: its old share, a fresh line, and its pad toward party 3. -/
structure Dealer where
  share : ℤ
  constant : ℤ
  slope : ℤ
  pad : ℤ

/-- Pads are residues modulo `q`. -/
def Dealer.Valid (d : Dealer) : Prop := 0 ≤ d.pad ∧ d.pad < q

/-- The dealer's line at the index of a party. -/
def Dealer.point (d : Dealer) (j : ℤ) : ℤ := (d.constant + d.slope * j) % q

/-- The word for party 3, which the coordinator sees. -/
def Dealer.word (d : Dealer) : ℤ := (d.point 3 + d.pad) % q

/-- The offset that party 1 publishes after a pass. Its Lagrange weight is 2. -/
def Dealer.offset (d : Dealer) : ℤ := (2 * d.share - d.constant) % q

/-- What the adversary sees of party 1 in a run that passes, apart from the public key. -/
def Dealer.view (d : Dealer) : ℤ × ℤ × ℤ := (d.word, d.point 2, d.offset)

/-- The sum that an honest coordinator delivers. -/
def honestSum (d₁ d₂ : Dealer) : ℤ := d₁.word + d₂.word

/-- What all parties see when the check has run. -/
inductive Verdict
  | refused
  | failed
  | passed
  deriving DecidableEq

/-- The verdict on party 3's point when it runs `recv` on the delivered word `x`. -/
def verdict (recv : ℤ → ℤ → Option ℤ) (d₁ d₂ : Dealer) (x : ℤ) : Verdict :=
  match recv (d₁.pad + d₂.pad) x with
  | none => .refused
  | some p => if p = (d₁.point 3 + d₂.point 3) % q then .passed else .failed

/-- A simulator, which reads the honest sum and the delivered word and no secret. -/
def simulate (honest x : ℤ) : Verdict :=
  if 2 * q ≤ x then .refused else if (x - honest) % q = 0 then .passed else .failed

/-- The inverse of 2 modulo `q`, and the threshold at which the attack cuts the range of the honest pad. -/
def half : ℤ := (q + 1) / 2

/-- The word that the attack delivers, for the largest difference `edge` that the step treats as honest. -/
def aimedWord (edge : ℤ) (d₂ : Dealer) : ℤ := half + d₂.pad + edge

/-- Party 2 picks its line after it has seen party 1's word. -/
def Rushing (edge : ℤ) (d₁ d₂ : Dealer) : Prop := d₂.point 3 = (half + edge - d₁.word) % q

/-- The value `b` with pad = `b + s/2` modulo `q`, from party 1's view and party 2's share. -/
def padLessHalfKey (view : ℤ × ℤ × ℤ) (share₂ : ℤ) : ℤ :=
  (view.1 - half * (3 * view.2.1 - share₂ + view.2.2)) % q

/-- All three steps pass on the honest sum, so honest tests cannot tell them apart. -/
def HonestRunsPass : Prop :=
  ∀ d₁ d₂ : Dealer, d₁.Valid → d₂.Valid → ∀ recv ∈ [recvFaulty, recvLate 2, recvFixed 2],
    verdict recv d₁ d₂ (honestSum d₁ d₂) = .passed

/-- For each old share, each view comes from exactly one line and pad. So with a uniform line and a uniform, fresh,
secret pad, the view is uniform whatever the share is. -/
def ViewHidesShare : Prop :=
  ∀ share w p o : ℤ, 0 ≤ w ∧ w < q → 0 ≤ p ∧ p < q → 0 ≤ o ∧ o < q →
    ∃! c : ℤ × ℤ × ℤ, (0 ≤ c.1 ∧ c.1 < q) ∧ (0 ≤ c.2.1 ∧ c.2.1 < q) ∧ (0 ≤ c.2.2 ∧ c.2.2 < q) ∧
      Dealer.view ⟨share, c.1, c.2.1, c.2.2⟩ = (w, p, o)

/-- What a receiver can meet: a sum of two pads, and a word below `P`. -/
def Legal (pads x : ℤ) : Prop := 0 ≤ pads ∧ pads ≤ 2 * (q - 1) ∧ 0 ≤ x ∧ x < P

/-- On what it can meet, an affine receive returns residues and is right on honest sums, a change of the word moves its
result by the same amount modulo `q`, and its refusal does not read the pads. -/
structure Affine (recv : ℤ → ℤ → Option ℤ) : Prop where
  residue : ∀ pads x p, Legal pads x → recv pads x = some p → 0 ≤ p ∧ p < q
  honest : ∀ d₁ d₂ : Dealer, d₁.Valid → d₂.Valid → verdict recv d₁ d₂ (honestSum d₁ d₂) = .passed
  moves : ∀ pads x x' p p', Legal pads x → Legal pads x' → recv pads x = some p → recv pads x' = some p' →
    (p' - p) % q = (x' - x) % q
  refusal : ∀ pads pads' x, Legal pads x → Legal pads' x → (recv pads x).isSome = (recv pads' x).isSome

/-- The repair is an affine receive. -/
def FixedIsAffine : Prop := ∀ ν, 2 ≤ ν → Affine (recvFixed ν)

/-- Under the repair the verdict is the simulator's, for every delivered word. -/
def FixedIsSimulated : Prop :=
  ∀ (d₁ d₂ : Dealer) (x : ℤ), verdict (recvFixed 2) d₁ d₂ x = simulate (honestSum d₁ d₂) x

/-- The faulty step is right exactly when the word less the pads is at most `P / 2`. -/
def FaultyHasThreshold : Prop :=
  ∀ pads x, 0 ≤ x - pads → x - pads < P → (recvFaulty pads x = some ((x - pads) % q) ↔ x - pads ≤ P / 2)

/-- Two worlds with equal views get unequal verdicts on one word below `P`, so the verdict is no function of the
view and the word. -/
def PartsTwoWorlds (recv : ℤ → ℤ → Option ℤ) : Prop :=
  ∃ (d₁ d₁' d₂ : Dealer) (x : ℤ), d₁.Valid ∧ d₁'.Valid ∧ d₂.Valid ∧ d₁.view = d₁'.view ∧ 0 ≤ x ∧ x < P ∧
    verdict recv d₁ d₂ x ≠ verdict recv d₁' d₂ x

/-- No affine receive parts two worlds. -/
def AffinePartsNoWorlds : Prop := ∀ recv, Affine recv → ¬ PartsTwoWorlds recv

/-- The stronger form for a leak: both worlds hold keys of size at most 4, and exactly one of the runs passes. -/
def PartsSmallKeys (recv : ℤ → ℤ → Option ℤ) : Prop :=
  ∃ (d₁ d₁' d₂ : Dealer) (x s s' : ℤ), d₁.Valid ∧ d₁'.Valid ∧ d₂.Valid ∧ d₁.view = d₁'.view ∧ 0 ≤ x ∧ x < P ∧
    |s| ≤ 4 ∧ |s'| ≤ 4 ∧ (2 * d₁.share - d₂.share - s) % q = 0 ∧ (2 * d₁'.share - d₂.share - s') % q = 0 ∧
    verdict recv d₁ d₂ x ≠ .passed ∧ verdict recv d₁' d₂ x = .passed

/-- The aimed word is a legal word, and the run passes exactly when the honest pad is in the upper half. -/
def VerdictShowsPad (recv : ℤ → ℤ → Option ℤ) (edge : ℤ) : Prop :=
  ∀ d₁ d₂ : Dealer, d₁.Valid → d₂.Valid → Rushing edge d₁ d₂ →
    0 ≤ aimedWord edge d₂ ∧ aimedWord edge d₂ < P ∧
      (verdict recv d₁ d₂ (aimedWord edge d₂) = .passed ↔ half ≤ d₁.pad)

/-- If the key coefficient `s` is at most `η` in size and the pad lies in the upper half, at least `η` from its ends,
the adversary reads the parity of `s` off its view. -/
def PadShowsParity : Prop :=
  ∀ (d₁ d₂ : Dealer) (s η : ℤ), |s| ≤ η → (2 * d₁.share - d₂.share - s) % q = 0 →
    half + η ≤ d₁.pad → d₁.pad < q - η → (Even s ↔ half ≤ padLessHalfKey d₁.view d₂.share)

/-- The whole attack: after a pass the guess is right, unless the pad is one of the `2η` values at the ends of the
upper half. At `η = 4` these are 8 of 4,190,208. -/
def PassShowsParity (recv : ℤ → ℤ → Option ℤ) (edge : ℤ) : Prop :=
  ∀ (d₁ d₂ : Dealer) (s η : ℤ), d₁.Valid → d₂.Valid → Rushing edge d₁ d₂ → |s| ≤ η →
    (2 * d₁.share - d₂.share - s) % q = 0 → verdict recv d₁ d₂ (aimedWord edge d₂) = .passed →
    (half ≤ d₁.pad ∧ d₁.pad < half + η) ∨ (q - η ≤ d₁.pad ∧ d₁.pad < q) ∨
      (Even s ↔ half ≤ padLessHalfKey d₁.view d₂.share)

end ReshareLeak
