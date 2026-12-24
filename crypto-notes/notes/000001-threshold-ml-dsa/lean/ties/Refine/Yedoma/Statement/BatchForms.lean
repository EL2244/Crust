import Refine.Yedoma.Statement.Batch
import Refine.Yedoma.Statement.Script
import ExactSeeds.Statement.Batch
/-! # The sums of a preparer

Each sum is affine in what the preparer reads, so it gives on points the point of what it gives on values. The claims read the lists
as values. Nonces and one-hot vectors are those of the model, and the other sums are stated as formulas on the helpers of the steps. A line is the sum of its residues plus the offset of the code (Statement.Linked), so ξ + off stands for the residue of a line
in ExactSeeds.Batch. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Classical
open Refine.SeedEngine (bit phi pointQ)
open _root_.ExactSeeds (Fp)
open _root_.ExactSeeds.Lines (NonceFits nonceOf oneHot num)
open Common (q Fq)
open Points Play
open Pieces (number)
open Sign (vector)

/-- **Nonces.** A place with a line holds the wire of the model, and so the coefficient that the digits of the line give. Summands
are the words of the line, and only holders outside the set of leaders add the public part to their value. -/
def NonceForms : Prop := ∀ [Engine] (b : Mind) l x a mixed words own lines r h r',
  b.newPart l x a (mixed, words, own) lines r = some (h, r') → let c := b.p.codeOf
  h.y.length = lines.length ∧ h.summands.length = b.p.leaders ∧ ∀ n < lines.length, let k := lines[n]!
    if k = noLane then h.y[n]! = 0 ∧ h.own[n]! = 0 ∧ ∀ w ∈ h.summands, w[n]! = 0 else ∃ t ∈ number (replies r) l.top k,
      (h.y[n]! : Fq) = mixed[k]! + c.offset 23 + c.gap - 2 ^ 20 * t - 524288 + 1 ∧
      (∀ s u, s = (mixed[k]! + c.offset 23 : Fq) → NonceFits c.gap s t u → t ≠ 0 → (h.y[n]! : Fq) = nonceOf c.gap s) ∧
      (∀ w < b.p.leaders, (h.summands[w]!)[n]! = (words[w]!)[k]!) ∧ (0 < b.p.leaders → ∃ U, preparers r = some (U, r) ∧
        ∀ y ∈ (b.o.news x.kind)[x.first + a]?, (h.own[n]! : Fq) = own[k]! +
          if (panel U y.turn b.p.leaders).val.testBit b.me then 0 else (h.y[n]! : Fq) - mixed[k]!)

/-- **The helpers of the rounding.** times gives -16 A y, subtract puts 4190208 plus this less ξ on the lane of each place, less takes
the offset away, and lastWords gives the number 4190208 - 16 A y₀ less the offset that a set enters under leaders. -/
def RoundingForms : Prop :=
  (∀ A kept fresh, ∀ x ∈ times A kept fresh, x.length = 1536 ∧ vector q 6 x = -16 • (Fips204.toMat A).app (vector q 5 (kept ++ fresh))) ∧
  (∀ (p : Profile) count a a' n n', p.Valid → a < count → a' < count → n < 1536 → n' < 1536 →
    rounded p count a n < count * 1536 ∧ (rounded p count a n = rounded p count a' n' → a = a' ∧ n = n')) ∧
  (∀ x (place : ℕ → ℕ) form, (∀ n < 1536, ∀ n' < 1536, place n = place n' → n = n') → ∀ out ∈ subtract x place form,
    out.length = form.length ∧ (∀ n < 1536, (out[place n]! : Fq) = 4190208 + x[n]! - form[place n]!) ∧
      ∀ i, (∀ n < 1536, place n ≠ i) → out[i]! = form[i]!) ∧
  ∀ k : Code, (∀ x, ∀ y ∈ less x k.roundingConstant, y.length = x.length ∧ ∀ i < x.length, (y[i]! : Fq) + k.offset 23 = x[i]!) ∧
    ∀ own, ∀ y ∈ lastWords k own, y.length = own.length ∧ ∀ i < own.length, ∃ r < q,
      y[i]! = (if k = .leaders 1 then r + 8191 else r) ∧ (r : Fq) + k.offset 23 = 4190208 + own[i]!

/-- **Digits, vectors and masks.** A digit is the wire of the model. On its powers the tables hold its one-hot vector, which a part
reads at k xor θ. The line of a mask is -ζ - 516 in the low part and -ζ - 514 in a nonce. -/
def SlotForms : Prop :=
  (∀ (k : Code) v part, part < 1024 → (digitOf k v part : Fp) = v + k.offset 10 + 3 - part) ∧
  (∀ [Engine] (b : Mind) r hot r', b.hot r = some (hot, r') → hot.length = 3 * b.p.slots ∧ ∀ i < hot.length, ∀ powers n points,
    b.powersAt i r = some ((powers, n), r) → powers.mapM (residues 1021) r = some (points, r) → powers.length = 2 ^ (4 + i % 3) - 1 →
    hot[i]!.length = 2 ^ (4 + i % 3) * n ∧ ∀ l < n, ∀ V : Fp, (∀ e < powers.length, ((points[e]!)[l]! : Fp) = V ^ (e + 1)) →
      ∀ k < 2 ^ (4 + i % 3), ((hot[i]!)[k * n + l]! : Fp) = oneHot (4 + i % 3) V k) ∧
  (∀ (b : Mind) y x a i size hot, ∀ out ∈ b.vectors y x a i size hot, ∀ z ∈ x.digits[i]?, ∀ j < (shape x.kind).slots,
    let lane := j * x.count + a
    let table := hot[b.vectorOf x z lane]!
    ∃ θ ∈ number y z.theta lane, ∀ k < size, out[j * size + k]! = table[(k ^^^ θ) * (table.length / 2 ^ z.bits) + z.place[lane]!]!) ∧
  ∀ [Engine] (b : Mind) s l x a hot zeta r y r', b.near s l x a hot zeta r = some (y, r') → ∀ j < (shape x.kind).slots,
    (zeta[l.maskOf[x.start + j * x.count + a]!]! : Fp) + b.p.codeOf.offset 10 = -y.zeta[j]! - if x.kind = .Low then 516 else 514

/-- **The helpers of gates.** A summand is the number with its ten bits, term is the summand of a leader less a multiple of μ, and plus
adds a multiple. -/
def GateForms : Prop :=
  (∀ [Engine] (g : GateRun) i r x r', Mind.gateNumbers g i r = some (x, r') → ∀ bits : ℕ → List U64,
    (∀ k < 10, knownBits (g.bits[i]!)[k]! r = some (bits k, r)) → ∀ l < x.length, x[l]! = num 10 fun k => (bit (bits k) l).toNat) ∧
  (∀ mu L (leads : Bool) own, ∀ x ∈ term mu L leads own, x.length = mu.length ∧ ∀ l < mu.length,
    (x[l]! : Fq) = (if leads then (own[l]! : Fq) else 0) - L * mu[l]!) ∧
  ∀ a (c : Fq) b, ∀ x ∈ plus a c.val b, x.length = a.length ∧ ∀ l < a.length, (x[l]! : Fq) = a[l]! + c * b[l]!

end Refine.Yedoma
