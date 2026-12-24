import Glaze.Centred.Statement.List
import Glaze.Joined.Statement.Numbers
/-! # The joined form: the numbers of a row, the list and the key check in integers

Sections 2 and 3 of specs/glaze-joined.md. `follow` is the integer program that derives the numbers of a row from its columns. KeyCheck is the program of `Centred/Statement/List` with two inputs changed,
and with the `b` of the line. A key has a list of rows and of signer sets, fixed before any seed is drawn. `Listing.setting` is the setting of the game for a list: this check with any further
test of the dealer, the rotation and the steering of the specifications, and any sampler of heavy draws. A rest is a share less a *cut*, a function of the party's estimates (`Row.cut` is one).

No claim bounds the chance that a key passes. It is positive if the further test passes the deal zero, which the test on the length of a rest (`Listing.tests`) does not. `TestsMet` shows another deal for
these tests. The tests on pair keys and the digest of an entry are outside, since the dealer hands out pieces and estimates. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.KeyOnly JointTest Classical
open Finset hiding image

/-! ## Follow -/
/-- `a b / 2^s` to the nearest integer, a half away from zero, and `x / 2^s` to the nearest integer, a half up. -/
def ms (a b : ℤ) (s : ℕ) : ℤ := (a * b).sign * ((|a * b| + 2 ^ (s - 1)) / 2 ^ s)
def down (x : ℤ) (s : ℕ) : ℤ := (x + 2 ^ (s - 1)) / 2 ^ s
/-- `ln 2` at 64 and at 126 bits, and nats with 64 bits after the point in units of scores. -/
def ln64 : ℤ := 12786308645202655660
def ln126 : ℤ := 58966440806378323534486035691038621100
def inUnits (x : ℤ) : ℤ := (x * (2 * 3 * 2 ^ 37) / ln64 + 1) / 2
/-- The numbers that follow from a row. The last three serve the key check and the nonce. -/
structure Followed where (m₀ b C N₁ level far halfT root96 lift scale inverse half : ℤ)
  deriving DecidableEq
/-- **Follow.** All quotients with `/` have numerators that are not negative on the rows, or stand for shifts. -/
def Line.follow (L : Line) : Followed :=
  let one : ℤ := 2 ^ 120; let m₀ : ℤ := L.m₀
  let S : ℤ := 6 * 2 ^ 21 * 2 ^ 64 * 2 ^ 64 / (m₀ * ln64); let invS : ℤ := ln126 * m₀ / (6 * 2 ^ 21); let b : ℤ := S * L.bt / 10 ^ 5 / 2 ^ 64
  let t : ℤ := ln126 * L.m₁ / (3 * 2 ^ 22); let root : ℤ := ((one + t) * one).sqrt; let Bq : ℤ := b * invS / 2 ^ 6; let B2 := ms Bq Bq 120
  let series := ((List.range' 1 16).foldl (fun (s, p) (i : ℕ) => (s + (-1) ^ (i + 1) * p.tdiv i, ms p t 120)) ((0, t) : ℤ × ℤ)).1
  let Ct := 257 * series.tdiv 2 - ((B2 * one).tdiv (one + t)).tdiv 2
  let room := ((B2 - one * L.reserve ^ 2 / 10 ^ 8) * one).tdiv (one + t) / 2 ^ 56
  let level := inUnits (L.level * 2 ^ 64 / 1000)
  { m₀, b, level, C := inUnits (down Ct 56), N₁ := (25998000 * b + 2 ^ 20 - 1) / 2 ^ 20, far := (level + inUnits (350 * 2 ^ 64 / 100) / 2 + prime / 2) % prime
    halfT := down t 25, root96 := down root 24, lift := down (B2.tdiv 2 + Ct) 40
    scale := ms S root 120, inverse := invS * one / root, half := (room + 2 ^ 72 / 10 ^ 6).tdiv 2 }
/-- The record of a row, 27 values. -/
def Line.record (L : Line) : List ℤ := let f := L.follow
  [L.number, 65, ⌊1000 * L.width.1⌋, ⌊1000 * L.width.2⌋, L.T, L.N, L.T', 11, L.dev₁, L.dev₂, L.dev₀, L.bt, L.m₁, L.reserve, L.slack, L.level, L.chain, L.K, L.comb, 5, 10, L.bar,
    f.m₀, f.b, f.C, f.N₁, f.far]
/-- The lines of code/glaze/joined/vectors for the four rows: number, `m₀`, `b`, `C`, `N₁`, level, far, half_t, lift and root96. -/
def vectors : List (List ℤ) := [
  [211, 38, 44069, 83658102130, 1092631, 1345545021921, 10624813256746, 44691387913173399537061744, 175164681272837612966882, 79272841304420435324323891429],
  [212, 52, 45009, 81517151802, 1115937, 2578663868270, 11857932103095, 44831048500402066410615062, 175717304706627199943243, 79272980886170984245978722272],
  [213, 60, 44862, 78308432686, 1112292, 3385871911925, 12665140146750, 43993084977030065169295154, 172438287836128500916638, 79272143391981074411976294031],
  [214, 30, 44342, 32351038623, 1099399, 2043895974943, 11323164209768, 17597233990812026067718062, 68993826339658121435379, 79245757794443053373098790857]]

/-! ## KeyCheck -/
/-- Steps 3 to 5, on the scale `S` with 64 bits after the point. -/
def kappa (ρ : Row) (S : ℤ) (G : Fin 128 → ℤ) : Fin 128 → ℤ :=
  let target (z : Fin 128) : ℤ := S / 2 ^ 20 * (max ((Row.atRoot G z / 2 ^ 48 * ρ.cover + 2 ^ 63) / 2 ^ 64) (2 ^ 44) * 2 ^ 64).sqrt / 2 ^ 76
  let near (t : Fin 128) : ℤ := (∑ z, target z * Row.cosine t z + 2 ^ 86) / 2 ^ 87
  let κ (t : Fin 128) : ℤ := if t = 0 then near t else min (max (near t) (-364)) 364
  let least := univ.inf' univ_nonempty fun z => Row.atRoot κ z - 2 ^ 16 * target z
  fun t => if t = 0 then κ t + 1 - least / 2 ^ 48 else κ t
/-- **KeyCheck** for the rest `x/D`: (K4), then `κ`, (K1) and (K3). -/
def Line.keyCheck (L : Line) (x : Pair) : Option (Fin 128 → ℤ) :=
  let f := L.follow; let G := L.gamma x; let room := 2 * f.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 49 * G 0
  let κ := kappa L.toRow f.scale G; let k := selfAdjoint κ; let M := ∑ t, k t ^ 2; let left := f.b ^ 2 - 49 * M
  if (0 ≤ room ∧ 4476 * (2 * ∑ t with t ≠ 0, G t ^ 2).sqrt ≤ 100 * room) ∧ |κ 0| ≤ 29524 ∧
    0 ≤ left ∧ 4476 ^ 2 * (∑ t, polyMul k k t ^ 2 - M ^ 2) ≤ (100 * left) ^ 2 then some κ else none
/-- The test on the length of a rest: on each part, the squared length is at least half of what the variance `v` of a rest gives, in thousandths of the squared width. -/
def Line.Long (L : Line) (x : Pair) : Prop :=
  let v : ℤ := (List.lookup (L.T, L.N, L.T') [((7, 10, 7), 1856), ((13, 19, 13), 2246), ((17, 25, 17), 2402), ((17, 25, 25), 353)]).getD 1000
  let least (j : ℤ) (w : ℚ) : ℤ := 256 * j * (⌊1000 * w⌋ * L.D) ^ 2 * v / 10 ^ 9 / 2
  least 5 L.width.1 ≤ ∑ i, x.1 i ^ 2 ∧ least 6 L.width.2 ≤ ∑ i, x.2 i ^ 2

/-! ## The list -/
/-- The columns of the row with the number `r`, if it is a row of the table with the `T` and `N` of `ρ`. -/
def columns (ρ : Row) (r : ℕ) : Option (Size × Extra) := (table.find? fun x => x.1 = ρ.T ∧ x.2.1 = ρ.N ∧ x.2.2.1.number = r).map (·.2.2)
/-- The line with the key of `ρ` and the number `r`. A number that names no row of this class names its first row. -/
def lineAt (ρ : Row) (r : ℕ) : Line :=
  let x := ((columns ρ r).or ((table.find? fun x => x.1 = ρ.T ∧ x.2.1 = ρ.N).map (·.2.2))).getD (ρ.size, ⟨0, 0, 0, 0⟩); ⟨ρ.sized x.1, x.2⟩
/-- The numbers of rows, and the signer sets. No set stands for all sets of the listed sizes. -/
structure Listing (ρ : Row) where (numbers : List ℕ) (sets : List (Finset (Party ρ)))
/-- `D` times the part of a share that a party predicts from its estimates. -/
abbrev Cut (ρ : Row) := Finset (Party ρ) → Party ρ → (Finset (Party ρ) → Pair) → Pair
namespace Listing
variable {ρ : Row} (L : Listing ρ) (cut : Cut ρ)
/-- **CheckList** for the class of `ρ`. A set counts as the integer with bit `i` for party `i`. -/
def Checks : Prop := L.numbers.Pairwise (· < ·) ∧ L.numbers ≠ [] ∧ (∀ r ∈ L.numbers, (columns ρ r).isSome) ∧
  (L.sets.map fun S => ∑ i ∈ S, 2 ^ i.val).Pairwise (· < ·) ∧ ∀ S ∈ L.sets, ∃ r ∈ L.numbers, #S = (lineAt ρ r).T'
def Lists (S : Finset (Party ρ)) (r : ℕ) : Prop := r ∈ L.numbers ∧ (L.sets = [] ∨ S ∈ L.sets)
/-- Each rest of each listed set meets `P` at each listed row of its size. -/
def Rests (P : Line → Pair → Prop) (d : Deal ρ) : Prop :=
  ∀ S r, #S = (lineAt ρ r).T' → L.Lists S r → ∀ i ∈ S, P (lineAt ρ r) ((d.heldBy i).share S i - cut S i (d.heldBy i).estimate)
/-- The dealer keeps a deal if each such rest passes KeyCheck and the deal passes the further test `more`. -/
def dealer (more : Deal ρ → Prop) : Dealer ρ :=
  { cut, listed := L.Lists, size r := (lineAt ρ r).size
    shape r x := ((lineAt ρ r).keyCheck x).getD 0
    pass d := L.Rests cut (fun σ x => (σ.keyCheck x).isSome) d ∧ more d }
/-- The further tests of the specification: on the lengths of rests, and on the sizes of shares, of the key and of `u₀`. -/
def tests (d : Deal ρ) : Prop := let Below (x : Pair) (lo hi : ℤ) := (∀ i, x.1 i ∈ Set.Ico lo hi) ∧ ∀ i, x.2 i ∈ Set.Ico lo hi
  L.Rests cut Line.Long d ∧ (∀ S r, #S = (lineAt ρ r).T' → L.Lists S r → ∀ i ∈ S, Below (d.share S i) (1 - 2 ^ 40) (2 ^ 40)) ∧
  Below d.secret (-2 ^ 13) (2 ^ 13) ∧ Below (d.estimate ∅) (1 - 2 ^ 36) (2 ^ 36)
/-- The setting of the game: SteerJ on the file, at the signers and the deviation dev2 of the row. -/
def setting (more : Deal ρ → Prop) (heavy : ℕ → Heavy (Party ρ) .spec) : Setting :=
  ⟨ρ, .spec, L.dealer cut more, fun r => (lineAt ρ r).toExtra, fun r file => .joined (lineAt ρ r).T' (lineAt ρ r).dev₂ (.read file), heavy⟩
end Listing

/-! ## The claims -/
/-- **Follow gives the vectors of the code, and the roundings that the game reads.** -/
def Programmed : Prop := ∀ L ∈ lines, let f := L.follow
  [(L.number : ℤ), f.m₀, f.b, f.C, f.N₁, f.level, f.far, f.halfT, f.lift, f.root96] ∈ vectors ∧ f.b = L.b ∧ f.C = L.C ∧ f.N₁ = L.N₁ ∧ f.level = L.start ∧ f.far = L.far ∧
  |f.scale / 2 ^ 64 / (L.scale * √(1 + L.t)) - 1| ≤ 2⁻¹ ^ 60 ∧ |2 * f.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 64 * ((L.B ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + L.t))| ≤ 4
/-- **Lemma N6 (b) on the new scale.** A rest that passes KeyCheck passes the widened key check over the reals, with the `κ` of the program. -/
def CheckSound : Prop := ∀ L ∈ lines, ∀ x, ∀ κ ∈ L.keyCheck x, L.Passes x κ
/-- **Lemma N6 (c), in part.** A rest that passes has entries under `2²¹` in size. -/
def CheckShort : Prop := ∀ L ∈ lines, ∀ x, (L.keyCheck x).isSome → (∀ i, |x.1 i| < 2 ^ 21) ∧ ∀ i, |x.2 i| < 2 ^ 21
/-- **The dealer of a list is sound**, at the rate `R` of its own check. Each number names a line of the table, and a listed one names the row of this number. Some rate exists if the cut is zero on zero estimates and the
further test passes the deal zero. -/
def ListSound : Prop := ∀ ρ ∈ rows, ∀ L : Listing ρ, L.Checks → ∀ cut more heavy, let Γ := L.setting cut more heavy
  Γ.OnLines ∧ (∀ r ∈ L.numbers, (Γ.line r).number = r) ∧ (∀ R, ((deal ρ).toOuterMeasure {d | Γ.Δ.pass d}).toReal * R = 1 → Γ.Sound R) ∧
  ((∀ S i, cut S i 0 = 0) → more ⟨0, 0⟩ → ∃ R, Γ.Sound R)
/-- **The tests of the specification can be met.** With the cut of key generation, a deal passes KeyCheck and the further tests above with a positive chance, for each list. `Statement/Met` adds the test on the length of a recentred key. -/
def TestsMet : Prop := ∀ ρ ∈ rows, ∀ L : Listing ρ, L.Checks → ∀ heavy, ∃ R, (L.setting ρ.cut (L.tests ρ.cut) heavy).Sound R
/-- **The table.** Numbers name rows, a class has one row of each size at most, records differ, and each line stands in a list that passes. -/
def TableFits : Prop := (table.map (·.2.2.1.number)).Nodup ∧ (∀ L ∈ lines, ∀ L' ∈ lines, L.toRow = L'.toRow.sized L.size → (L.T' = L'.T' ∨ L.record = L'.record) → L = L') ∧
  ∀ L ∈ lines, L.record.length = 27 ∧ ∃ ρ ∈ rows, lineAt ρ L.number = L ∧ ∃ l : Listing ρ, l.Checks ∧ L.number ∈ l.numbers
/-- **Conditions on the rows**: the ranges that prover and verifier test, the sizes of sets, a scale of shares that is prime to `p'`, condition (R4) on the widths, and the length of a block, which is
`e^Λ/(1 - e^(-W))` to the nearest integer. -/
def RowsMeet : Prop := ∀ L ∈ lines, let K := L.checked 0 0
  (0 < L.m₀ ∧ L.m₀ < 2 ^ 7 ∧ L.m₁ < 2 ^ 11 ∧ 0 < L.b ∧ L.b ≤ 45200 ∧ |L.C| < 2 ^ 40 ∧ 0 < L.slack ∧ L.slack < 2 ^ 32 ∧ 0 < L.N₁ ∧ L.N₁ ≤ 1120700) ∧
  (L.T ≤ L.T' ∧ L.T' ≤ L.N ∧ L.T' ≤ 2 * L.T - 1 ∧ L.T < L.N) ∧ (L.D ≤ 2520 ∧ L.D.Coprime 1048573) ∧ (L.Centred ∧ L.bits = 11 ∧ (L.comb = 64 ∨ L.comb = 128)) ∧
  (K.dev 6 ≤ K.dev 5 ∧ K.dev 5 ≤ K.dev 0 ∧ K.dev 0 ≤ 6.2 * K.dev 6) ∧ L.K = round (Real.exp (L.level / 1000) / (1 - Real.exp (-3.5)))
/-- **Control.** The check is not empty and not blind: the rest zero passes on each line, and a rest with `2²¹` in all entries of its first part fails. The test on the length refuses the rest zero. -/
def CheckDecides : Prop := ∀ L ∈ lines, (L.keyCheck 0).isSome ∧ L.keyCheck (fun _ => 2 ^ 21, 0) = none ∧ ¬ L.Long 0

end Glaze.Game.Joined
