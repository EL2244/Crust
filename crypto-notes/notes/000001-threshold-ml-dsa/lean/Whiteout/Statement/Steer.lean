import Whiteout.Statement.Game
/-! # The steering rule, the table of cosines and the sum of responses

The rule below has the shape that section 6 of specs/whiteout.md specifies. Its choice of shift, of the eight places that may move, of their
directions and of scores is left free, so the claim covers any tuning of them. -/
noncomputable section
namespace Whiteout
open Common Classical Finset Function

/-- The place of `x` on a circle of `2^16` points. -/
def phase (x : Fq) : ℤ := (65536 * x.val + 4190208) / 8380417 % 65536
/-- Column `j` of the matrix. -/
def column (A : Mat) (j : Fin 5) : Vec 6 Fq := fun i => A i.divNat j i.modNat
/-- The cell of each coefficient of `w + A (X^a, X^b, 0, 0, 0)`, computed from phases alone. -/
def cells (A : Mat) (w : Vec 6 Fq) (a b : ZMod 512) : Vec 6 (ZMod 16) :=
  let f : Vec 6 ℤ := phase ∘ w + rot a (phase ∘ column A 0) + rot b (phase ∘ column A 1)
  fun i => ((f i + 2048) % 65536 / 4096 : ℤ)
/-- The free choices, which may read the session, the key and the summed commitment. -/
structure Tuning where
  (a b : ZMod 512) (near : Fin 8 ↪ Fin (6 * 256)) (up : Fin 8 → Bool)
  (score : (Fin 256 → Fin 256 → ℤ) → Fin 256 → ℤ)
/-- Candidate `j` moves the places named by the bits of `j` one cell up or down. -/
def Tuning.candidate (U : Tuning) (A : Mat) (w : Vec 6 Fq) (j : Fin 256) : Vec 6 (ZMod 16) := fun i =>
  cells A w U.a U.b i + ∑ b : Fin 8 with U.near b = i ∧ j.val.testBit b, if U.up b then 1 else -1
/-- The first candidate of least score among those whose challenge passes the filter. -/
def Tuning.best (U : Tuning) (c : Fin 256 → Fin 256 → ℤ) : Option (Fin 256) :=
  ((List.finRange 256).filter fun j => ∀ r, spectrum (c j) r ≤ 2 ^ 8 * 392).argmin (U.score c)
variable {N : ℕ}
def steered (A : Mat) (ball : Seed → Fin 256 → ℤ) (spin : Session N → Fin N → ZMod 512)
    (known : Session N → Fin N × Fin N → Vec 5 Fq) (U : Session N → (t w : Vec 6 Fq) → Tuning) : Rule N :=
  ⟨ball, spin, known, fun s t w => (U s t w).candidate A w, fun s t w => (U s t w).best⟩
/-- **Steering.** The rule meets all that the proof asks. -/
def Steering : Prop := ∀ (N : ℕ) A ball spin known U, (∀ x, ball x ∈ Ball) → (steered (N := N) A ball spin known U).Valid

/-- The first quarter of the table of cosines. -/
def quarter : List ℤ := [16777216, 16775953, 16772163, 16765847, 16757007, 16745643, 16731757, 16715352, 16696429, 16674992, 16651044,
  16624588, 16595628, 16564169, 16530216, 16493773, 16454846, 16413442, 16369565, 16323224, 16274424, 16223173,
  16169479, 16113350, 16054795, 15993821, 15930439, 15864658, 15796488, 15725939, 15653022, 15577747, 15500126,
  15420172, 15337895, 15253308, 15166424, 15077256, 14985817, 14892122, 14796184, 14698017, 14597637, 14495059,
  14390298, 14283370, 14174291, 14063077, 13949745, 13834313, 13716797, 13597215, 13475586, 13351928, 13226258,
  13098597, 12968963, 12837376, 12703856, 12568423, 12431097, 12291899, 12150850, 12007971, 11863283, 11716809,
  11568571, 11418590, 11266890, 11113493, 10958422, 10801701, 10643353, 10483403, 10321873, 10158790, 9994176,
  9828057, 9660458, 9491405, 9320922, 9149035, 8975771, 8801154, 8625213, 8447972, 8269459, 8089701,
  7908725, 7726557, 7543226, 7358759, 7173184, 6986529, 6798821, 6610090, 6420363, 6229669, 6038037,
  5845495, 5652074, 5457801, 5262706, 5066819, 4870169, 4672785, 4474698, 4275936, 4076531, 3876512,
  3675909, 3474752, 3273072, 3070900, 2868265, 2665197, 2461729, 2257890, 2053710, 1849222, 1644455,
  1439440, 1234209, 1028791, 823219, 617523, 411733, 205882, 0]
/-- **The table.** Its entries and their mirror images are the rounded cosines. -/
def Cosines : Prop := ∀ m < 512, cosine m = if m ≤ 128 then quarter.getD m 0 else if m ≤ 256 then -quarter.getD (256 - m) 0
  else if m ≤ 384 then -quarter.getD (m - 256) 0 else quarter.getD (512 - m) 0

/-- **The sum of responses.** Among honest signers the masks cancel and the shares recombine, so the responses add up to the
summed nonce plus `c s₁`. -/
def Recombines : Prop := ∀ (N : ℕ) (S : Setting N) R E (s : Session N) (s₁ : Vec 5 Fq) (a : Fin (S.T - 1) → Vec 5 Fq) c,
  S.Valid → S.T ≤ #s.signers → Disjoint s.signers S.corrupt → (∀ i, E.share i = s₁ + ∑ j, place i ^ (j.val + 1) • a j) →
  ∑ i ∈ s.signers, (scale c (lagrange s i • E.share i) + maskOf S R E s i) = scale c s₁
end Whiteout
