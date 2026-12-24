import Glaze.Centred.Game.Statement.Heavy
import Glaze.Centred.Game.Statement.Shifted
/-! # The centred row: the list, the key check in integers and the weights

Section 3 of specs/glaze-centred.md, and sections 2 and 3 of specs/glaze-keygen.md. A key has a *list* of rows and of signer sets, fixed before any seed is drawn. KeyCheck is one integer
program for each listed row. It gives `κ` or refuses. `Listing.setting` is the setting of the game for a list: this check, the rotation and the steering of the specifications, and the
written sampler of heavy draws. A rest is a share less a *cut*, a function of the party's estimates. The claims for a dealt key hold for each cut, and key generation has the cut `Row.cut`.

No claim bounds the chance that a key passes the check, beyond that it is positive. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.KeyOnly JointTest Classical
open Finset hiding image

namespace Row
variable (ρ : Row)
/-! ## KeyCheck -/
/-- The variances less `16²`, as fractions: on the first part, on the first polynomial of the second part, and on the others. -/
def reduced (p : Fin 3) : ℤ × ℤ :=
  let second (d : ℕ) : ℤ × ℤ := (12 * d ^ 2 - ρ.T' * ρ.cell ^ 2 - 256 * (12 * ρ.T'), 12 * ρ.T')
  if p = 0 then (ρ.dev₁ ^ 2 - 256 * ρ.T', ρ.T') else second (if p = 1 ∧ ρ.dev₀ ≠ 0 then ρ.dev₀ else ρ.dev₂)
/-- The class of a polynomial. -/
def sort (j : Fin 11) : Fin 3 := if j.val < 5 then 0 else if j.val = 5 then 1 else 2
/-- `S` and `B²/2` with 64 bits after the point, by the programs of section 3 of specs/glaze.md. -/
def fixedScale : ℤ := 9 ^ 6 * 6 * 2 ^ 64 * 2 ^ 64 / (ρ.m₀ * 12786308645202655660)
def fixedHalf : ℤ := let B := ρ.b * 2 ^ 64 * 2 ^ 64 / ρ.fixedScale; (B * B + 2 ^ 63) / 2 ^ 64 / 2
/-- `cos(π t (2 z + 1)/256)` with 48 bits after the point, and the value of a self-adjoint element at root `z`, times `2⁴⁸`. -/
def cosine (t z : Fin 128) : ℤ := (Spec.cossin (2 ^ 39 * (t * (2 * z + 1) % 512))).1
def atRoot (p : Fin 128 → ℤ) (z : Fin 128) : ℤ := 2 ^ 48 * p 0 + 2 * ∑ t with t ≠ 0, p t * cosine t z
/-- `1/(1 - ω²)` with 64 bits after the point. -/
def cover : ℤ :=
  let om := max ((1200 ^ 2 * (ρ.reduced 2).2 * 2 ^ 64).tdiv (ρ.reduced 2).1) ((32 * 1183 ^ 2 * (ρ.reduced 0).2 * 2 ^ 64).tdiv (ρ.reduced 0).1)
  (2 ^ 64 * 2 ^ 64 : ℤ).tdiv (2 ^ 64 - om)
/-- Polynomial `j` of a pair. -/
def _root_.Glaze.Game.polyOf (x : Pair) (j : Fin 11) (k : Fin 256) : ℤ :=
  if h : j.val < 5 then x.1 (finProdFinEquiv (⟨j, h⟩, k)) else x.2 (finProdFinEquiv (⟨j - 5, by omega⟩, k))
/-- Step 1, for the rest `x/D`. -/
def gamma (x : Pair) (t : Fin 128) : ℤ := ∑ p : Fin 3,
  ((∑ j with sort j = p, polyMul (polyOf x j) (conjugate (polyOf x j)) (t.castLE (by norm_num))) * ((ρ.reduced p).2 * 2 ^ 64)).tdiv ((ρ.reduced p).1 * ρ.D ^ 2)
/-- Steps 3 to 5. -/
def kappa (G : Fin 128 → ℤ) : Fin 128 → ℤ :=
  let target (z : Fin 128) : ℤ := ρ.fixedScale / 2 ^ 20 * (max ((atRoot G z / 2 ^ 48 * ρ.cover + 2 ^ 63) / 2 ^ 64) (2 ^ 44) * 2 ^ 64).sqrt / 2 ^ 76
  let near (t : Fin 128) : ℤ := (∑ z, target z * cosine t z + 2 ^ 86) / 2 ^ 87
  let κ (t : Fin 128) : ℤ := if t = 0 then near t else min (max (near t) (-364)) 364
  let least := univ.inf' univ_nonempty fun z => atRoot κ z - 2 ^ 16 * target z
  fun t => if t = 0 then κ t + 1 - least / 2 ^ 48 else κ t
/-- **KeyCheck**: (K4), then `κ`, (K1) and (K3). -/
def keyCheck (x : Pair) : Option (Fin 128 → ℤ) :=
  let G := ρ.gamma x; let room := 2 * ρ.fixedHalf - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 49 * G 0
  let κ := ρ.kappa G; let k := selfAdjoint κ; let M := ∑ t, k t ^ 2; let left := ρ.b ^ 2 - 49 * M
  if (0 ≤ room ∧ 4476 * (2 * ∑ t with t ≠ 0, G t ^ 2).sqrt ≤ 100 * room) ∧ |κ 0| ≤ 29524 ∧
    0 ≤ left ∧ 4476 ^ 2 * (∑ t, polyMul k k t ^ 2 - M ^ 2) ≤ (100 * left) ^ 2 then some κ else none

/-! ## The weights of key generation -/
/-- For `T`, `N` and a size `T'` of signer sets, the weights in units of `2⁻³⁰`, as code/glaze/keygen/src/tables.rs lists them. -/
def _root_.Glaze.Game.weights : List ((ℕ × ℕ × ℕ) × List ℤ) := [
  ((5, 7, 5), [207922318, 250002440, 62496381]),
  ((6, 9, 6), [75005745, 158985089, 50352327, 75292054, 5444654, 9994898]),
  ((7, 10, 7), [145659411, 128936683, 32236800, 84212100, 5242346, 6849321]),
  ((8, 12, 8), [70047954, 93450661, 27729439, 27192111, 2170083, 3338856, 60564134, 2243477, 698263, 2801661]),
  ((9, 13, 9), [111796789, 79135119, 19784244, 31360952, 2234835, 2721671, 58175130, 1959837, 504157, 1573592]),
  ((11, 15, 11), [150507807, 66738862, 12740103, 34534023, 2039428, 1723617, 56417775, 1590306, 314647, 645856]),
  ((13, 19, 13), [76083968, 38850446, 9712326, 7959045, 641200, 729532, 8623048, 391903, 108921, 293912, 10297636, 279666, 39809, 23357,
    114135, 26565019, 400905, 33714, 8913, 9651, 73036]),
  ((13, 19, 14), [70649398, 36075414, 11099883, 7390542, 1118103, 664804, 8007116, 951849, 141567, 233278, 9562090, 975259, 71230, 25214,
    80046, 24667518, 2241135, 83762, 13591, 8750, 45182]),
  ((13, 19, 16), [61818224, 31565987, 12626209, 6466724, 1710125, 735966, 7006227, 1655983, 364979, 194569, 1855148, 337290, 59618, 49494,
    745587, 88632, 13182, 21722]),
  ((13, 19, 19), [52057451, 13290812, 955664, 294141, 77884, 31302]),
  ((14, 20, 14), [89474167, 35645963, 8073775, 8704174, 654664, 654758, 8338078, 355638, 89838, 210693, 10387729, 263921, 34986, 17982,
    76626, 26453733, 371953, 29268, 7037, 6477, 43009]),
  ((17, 25, 17), [57561244, 23108990, 5777482, 3018547, 257603, 283487, 2495066, 128397, 36941, 93096, 1648337, 56102, 8913, 5209,
    23026, 2218324, 50210, 5220, 1501, 1544, 10235, 4362687, 63219, 4417, 792, 368, 603, 5475,
    15332025, 128861, 5843, 697, 189, 136, 325, 3847]),
  ((17, 25, 18), [54363397, 21825157, 6419372, 2850850, 396678, 264861, 2356452, 252745, 45051, 78565, 1556763, 141443, 13661, 5537,
    17787, 2095083, 167872, 9929, 2037, 1449, 7252, 4120316, 298566, 10705, 1352, 442, 504, 3547,
    14480246, 966322, 19187, 1516, 291, 143, 244, 2264]),
  ((17, 25, 19), [51502165, 20676464, 6892341, 2700805, 504967, 264797, 2232428, 350164, 64542, 69138, 1474828, 208489, 26393, 6528,
    14272, 1984816, 260469, 26032, 3176, 1496, 5343, 3903457, 483997, 40443, 2758, 610, 461, 2400,
    1626722, 117876, 4227, 534, 174, 199, 1400]),
  ((17, 25, 21), [46597197, 18707277, 7483063, 2443586, 655546, 292350, 2019816, 487115, 117682, 65452, 1334368, 303206, 61993, 13616,
    10899, 391674, 73069, 12100, 2567, 3357, 131024, 18522, 2345, 580, 1268, 54603, 4961, 479,
    194, 624]),
  ((17, 25, 25), [39141646, 7857163, 373288, 95698, 16692, 4900, 1639, 683])]
/-- The pairs `(s, a)` of a size of group and a count of further signers in it, in the order of the weights. -/
def pairs (t : ℕ) : List (ℕ × ℕ) := (List.range' 1 (ρ.m - 1)).flatMap fun s => ((List.range s).filter (s - 1 ≤ · + (ρ.N - t))).map (s, ·)
def beta (t s a : ℕ) : ℤ := (((ρ.pairs t).zip ((weights.lookup (ρ.T, ρ.N, t)).getD [])).lookup (s, a)).getD 0
/-- Lines 3 and 4 of ShareAndRest: `D` times the weighted sum of the estimates, rounded to an integer. -/
def cut (S : Finset (Party ρ)) (i : Party ρ) (e : Finset (Party ρ) → Pair) : Pair :=
  let acc := ∑ G with i ∈ G ∧ #G < ρ.m, ρ.beta #S #G (#(G ∩ S) - 1) • e G
  (fun k => (ρ.D * acc.1 k + 2 ^ 29) / 2 ^ 30, fun k => (ρ.D * acc.2 k + 2 ^ 29) / 2 ^ 30)
end Row

/-! ## The list -/
/-- The numbers of rows, and the signer sets. No set stands for all sets of the listed sizes. -/
structure Listing (ρ : Row) where (numbers : List ℕ) (sets : List (Finset (Party ρ)))
namespace Listing
variable {ρ : Row} (L : Listing ρ)
/-- The numbers of the row of the table with the key of `ρ` and the number `r`, if there is one. -/
def _root_.Glaze.Game.Row.find (ρ : Row) (r : ℕ) : Option Size := (rows.find? fun σ => σ.number = r ∧ σ = ρ.sized σ.size).map Row.size
/-- **CheckList** for the class of `ρ`. A set counts as the integer with bit `i` for party `i`. -/
def Checks : Prop := L.numbers.Pairwise (· < ·) ∧ (∀ r ∈ L.numbers, (ρ.find r).isSome) ∧ (∃ r ∈ L.numbers, ∃ z ∈ ρ.find r, z.dev₀ ≠ 0) ∧
  (L.sets.map fun S => ∑ i ∈ S, 2 ^ i.val).Pairwise (· < ·) ∧ ∀ S ∈ L.sets, ∃ r ∈ L.numbers, ∃ z ∈ ρ.find r, #S = z.T'
/-- The rest `x/D` passes KeyCheck at the row `r`. -/
def _root_.Glaze.Game.Row.passes (ρ : Row) (r : ℕ) (x : Pair) : Prop := ((ρ.sized ((ρ.find r).getD ρ.size)).keyCheck x).isSome
/-- The dealer keeps a deal if each rest of each listed set passes at each listed row of its size. -/
def dealer (cut : Finset (Party ρ) → Party ρ → (Finset (Party ρ) → Pair) → Pair) : Dealer ρ :=
  let size r := (ρ.find r).getD ρ.size; let listed S r := r ∈ L.numbers ∧ (L.sets = [] ∨ S ∈ L.sets)
  { cut, size, listed
    shape r x := ((ρ.sized (size r)).keyCheck x).getD 0
    pass d := ∀ S r, #S = (size r).T' → listed S r → ∀ i ∈ S, ρ.passes r ((d.heldBy i).share S i - cut S i (d.heldBy i).estimate) }
/-- The setting of the game. -/
def setting (cut : Finset (Party ρ) → Party ρ → (Finset (Party ρ) → Pair) → Pair) : Setting :=
  let Δ := L.dealer cut; ⟨ρ, .spec, Δ, Δ.steering, fun r => Heavy.sampler (Δ.row r) (2 ^ 19)⟩
end Listing

namespace Centred
/-! ## The claims -/
/-- **Lemma N6 (b), without its margin at the roots.** A rest that passes KeyCheck passes the key check of the proof over the reals, at the three widths, with the `κ` of the program. -/
def CheckSound : Prop := ∀ ρ ∈ rows, ∀ x, ∀ κ ∈ ρ.keyCheck x, Short κ ∧ (ρ.checked x κ).Passes 49 44.76 0.016
/-- **Lemma N6 (c), in part.** A rest that passes has entries under `2²¹` in size, so its residues modulo `q` fix it (lemma D (d) of proofs/glaze-keygen.md). -/
def CheckShort : Prop := ∀ ρ ∈ rows, ∀ x, (ρ.keyCheck x).isSome → (∀ i, |x.1 i| < 2 ^ 21) ∧ ∀ i, |x.2 i| < 2 ^ 21
/-- **The dealer of a list is sound**, for each cut that is zero on zero estimates, at the rate `R` of its own check. Each number names a row of the table, and the check is one that key generation may run. -/
def ListSound : Prop := ∀ ρ ∈ rows, ∀ (L : Listing ρ) cut, (L.dealer cut).OnRows ∧ Generated.Checks (L.dealer cut) ρ.passes ∧
  ((∀ S i, cut S i 0 = 0) → ∃ R, (L.dealer cut).Sound R)
/-- **The weights serve.** Each row with `T < N` has one weight for each pair, the cut reads no `u₀`, and it is zero on zero estimates. -/
def WeightsServe : Prop := ∀ ρ ∈ rows, (ρ.T < ρ.N → ∃ w ∈ weights.lookup (ρ.T, ρ.N, ρ.T'), w.length = (ρ.pairs ρ.T').length) ∧
  (∀ L : Listing ρ, Generated.Unweighted (L.dealer ρ.cut)) ∧ ∀ S i, ρ.cut S i 0 = 0
/-- **The table.** Numbers name rows, a class has at most one centred and one plain row of each size, and each class has lists that pass. -/
def TableFits : Prop := (table.map (·.number)).Nodup ∧ (∀ ρ ∈ rows, ρ.find ρ.number = some ρ.size) ∧
  (∀ ρ ∈ rows, ∀ σ ∈ rows, σ = ρ.sized σ.size → σ.T' = ρ.T' → (σ.Centred ↔ ρ.Centred) → σ = ρ) ∧
  ∀ ρ ∈ rows, ∃ L : Listing ρ, L.Checks ∧ ρ.number ∈ L.numbers
/-- **Conditions (R1) and (R4)**, and the lengths of blocks of centred rows: `K` is `e^Λ/(1 - e^(-W))` to the nearest integer. The other conditions are `Figured`, `Heavy.Accepts`,
`ProgramsMeet` and `OnEngine.Room`. -/
def RowsMeet : Prop := ∀ ρ ∈ rows, let K := ρ.checked 0 0
  ρ.B ≤ 0.157 ∧ ρ.b < 2 ^ 16 ∧ K.dev 6 ≤ K.dev 5 ∧ K.dev 5 ≤ K.dev 0 ∧ K.dev 0 ≤ 6.2 * K.dev 6 ∧
  (ρ.Centred → ρ.K = round (Real.exp (ρ.level / 1000) / (1 - Real.exp (-3.5))))
/-- **Control.** The check is not empty and not blind: the rest zero passes on each row, and a rest with `2²¹` in all entries of its first part fails. -/
def CheckDecides : Prop := ∀ ρ ∈ rows, (ρ.keyCheck 0).isSome ∧ ρ.keyCheck (fun _ => 2 ^ 21, 0) = none
end Centred

end Glaze.Game
