import Ml87.Glaze.Centred.Statement.List
import Ml87.Glaze.Groups.Statement.Numbers
-- A copy of `Ml87.Glaze.Joined.Statement.List` for keys on small groups.
/-! # The joined form: the numbers of a row, the list and the key check in integers

Sections 2 and 3 of specs/glaze-joined.md with sections 2 to 4 of specs/glaze-groups.md. `follow` is the integer program that derives the numbers of a row from its columns. KeyCheck is the program of `Centred/Statement/List`
with two inputs changed, and with the `b` of the line. A key has a list of rows and of signer sets, fixed before any seed is drawn. `Listing.setting` is the setting of the game for a list: this check with any further
test of the dealer, the rotation and the steering of the specifications, and any sampler of heavy draws. The dealer checks each rest ahead, on the rows 161 to 167 too.

No claim here bounds the chance that a key passes. `TestsMet` shows that it is positive under the tests of the specification. The tests on pair keys, on the
public key, on digests and tags, and Drawn are outside. -/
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
/-- The record of a row: the 27 values of the joined form, `h` and `v`, and the mode if it is not ahead. -/
def Line.record (L : Line) : List ℤ := let f := L.follow
  [(L.number : ℤ), 87, ⌊1000 * L.width.1⌋, ⌊1000 * L.width.2⌋, L.T, L.N, L.T', 11, L.dev₁, L.dev₂, L.dev₀, L.bt, L.m₁, L.reserve, L.slack, L.level, L.chain, L.K, L.comb, 5, 10, L.bar,
    f.m₀, f.b, f.C, f.N₁, f.far, L.h, L.floor] ++ if L.mode = 0 then [] else [(L.mode : ℤ)]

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
  let f := L.follow; let G := L.gamma x; let room := 2 * f.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 60 * G 0
  let κ := kappa L.toRow f.scale G; let k := selfAdjoint κ; let M := ∑ t, k t ^ 2; let left := f.b ^ 2 - 60 * M
  if (0 ≤ room ∧ 5490 * (2 * ∑ t with t ≠ 0, G t ^ 2).sqrt ≤ 100 * room) ∧ |κ 0| ≤ 29524 ∧
    0 ≤ left ∧ 5490 ^ 2 * (∑ t, polyMul k k t ^ 2 - M ^ 2) ≤ (100 * left) ^ 2 then some κ else none
/-- The test on the length of a rest: on each part, the squared length is at least half of what the variance `v` of a rest gives, in thousandths of the squared width. -/
def Line.Long (L : Line) (x : Pair) : Prop :=
  let least (j : ℤ) (w : ℚ) : ℤ := 256 * j * (⌊1000 * w⌋ * L.D) ^ 2 * L.floor / 10 ^ 9 / 2
  least 7 L.width.1 ≤ ∑ i, x.1 i ^ 2 ∧ least 8 L.width.2 ≤ ∑ i, x.2 i ^ 2

/-! ## The list -/
/-- The rows of the table with the `T`, `N`, `h` and widths of `ρ`, and the columns of the one with the number `r`. -/
def mates (ρ : Row) : List (Size × Extra) := (table.filter fun x => x.1 = (ρ.T, ρ.N, ρ.h) ∧ widths x.2.1.number = ρ.width).map (·.2)
def columns (ρ : Row) (r : ℕ) : Option (Size × Extra) := (mates ρ).find? fun x => x.1.number = r
/-- The line with the key of `ρ` and the number `r`. A number that names no row of this class names its first row. -/
def lineAt (ρ : Row) (r : ℕ) : Line := let x := ((columns ρ r).or (mates ρ).head?).getD (ρ.size, ⟨0, 0, 0, 0, 0, 0, 0⟩); ⟨ρ.sized x.1, x.2⟩
/-- The numbers of rows, and the signer sets. No set stands for all sets of the listed sizes. -/
structure Listing (ρ : Row) where (numbers : List ℕ) (sets : List (Finset (Party ρ)))
namespace Listing
variable {ρ : Row} (L : Listing ρ)
/-- **CheckList** for the class of `ρ`. A set counts as the integer with bit `i` for party `i`. A row whose mode is not ahead stands alone. The proofs name fewer lists than pass here. -/
def Checks : Prop := L.numbers.Pairwise (· < ·) ∧ L.numbers ≠ [] ∧ (∀ r ∈ L.numbers, (columns ρ r).isSome ∧ ((lineAt ρ r).mode ≠ 0 → L.numbers = [r])) ∧
  (L.sets.map fun S => ∑ i ∈ S, 2 ^ i.val).Pairwise (· < ·) ∧ ∀ S ∈ L.sets, ∃ r ∈ L.numbers, #S = (lineAt ρ r).T'
def Lists (S : Finset (Party ρ)) (r : ℕ) : Prop := r ∈ L.numbers ∧ (L.sets = [] ∨ S ∈ L.sets)
/-- Each rest of each listed set meets `P` at each listed row of its size. -/
def Rests (P : Line → Pair → Prop) (d : Deal ρ) : Prop :=
  ∀ S r, #S = (lineAt ρ r).T' → L.Lists S r → ∀ i ∈ S, P (lineAt ρ r) ((d.heldBy i).rest S i)
/-- The dealer keeps a deal if each such rest passes KeyCheck and the deal passes the further test `more`. -/
def dealer (more : Deal ρ → Prop) : Dealer ρ :=
  { listed := L.Lists, size r := (lineAt ρ r).size
    shape r x := ((lineAt ρ r).keyCheck x).getD 0
    pass d := L.Rests (fun σ x => (σ.keyCheck x).isSome) d ∧ more d }
/-- The further tests of the specification: the floor on the lengths of rests, and step 5 of the dealer. No polynomial of a share is zero, and the first `T - 1` shares give no polynomial of `s₁` at 0. -/
def tests (d : Deal ρ) : Prop := let F : Finset (Party ρ) := {i | i.val < ρ.T - 1}
  L.Rests Line.Long d ∧ ∀ j : Fin 7, (∀ i, ∃ k, d.point i (finProdFinEquiv (j, k)) ≠ 0) ∧
    ∃ k, (∑ i ∈ F, modp (d.share F i).1) (finProdFinEquiv (j, k)) ≠ (ρ.D • modp d.secret.1) (finProdFinEquiv (j, k))
/-- The setting of the game: SteerJ on the file, at the signers and the deviation dev2 of the row. -/
def setting (more : Deal ρ → Prop) (heavy : ℕ → Heavy (Party ρ) .spec) : Setting :=
  ⟨ρ, .spec, L.dealer more, fun r => (lineAt ρ r).toExtra, fun r file => .joined (lineAt ρ r).T' (lineAt ρ r).dev₂ (.read file), heavy⟩
end Listing

/-! ## The claims -/
/-- **Follow gives the roundings that the game reads.** -/
def Programmed : Prop := ∀ L ∈ lines, let f := L.follow
  f.b = L.b ∧ f.C = L.C ∧ f.N₁ = L.N₁ ∧ f.level = L.start ∧ f.far = L.far ∧
  |f.scale / 2 ^ 64 / (L.scale * √(1 + L.t)) - 1| ≤ 2⁻¹ ^ 60 ∧ |2 * f.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 64 * ((L.B ^ 2 - (L.reserve / 10 ^ 4) ^ 2) / (1 + L.t))| ≤ 4
/-- **Lemma N6 (b) on the new scale, without its margin at the roots.** A rest that passes KeyCheck passes the widened key check over the reals, with the `κ` of the program. -/
def CheckSound : Prop := ∀ L ∈ lines, ∀ x, ∀ κ ∈ L.keyCheck x, L.Passes x κ
/-- **Lemma N6 (c), in part.** A rest that passes has entries under `2²¹` in size. -/
def CheckShort : Prop := ∀ L ∈ lines, ∀ x, (L.keyCheck x).isSome → (∀ i, |x.1 i| < 2 ^ 21) ∧ ∀ i, |x.2 i| < 2 ^ 21
/-- **The dealer of a list is sound**, at the rate `R` of its own check. Each number names a line of the table, and a listed one names the row of this number. Some rate exists if the further test passes the deal zero. -/
def ListSound : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ more heavy, let Γ := L.setting more heavy
  Γ.OnLines ∧ (∀ r ∈ L.numbers, (Γ.line r).number = r) ∧ (∀ R, ((deal ρ).toOuterMeasure {d | Γ.Δ.pass d}).toReal * R = 1 → Γ.Sound R) ∧
  (more ⟨0, 0, 0⟩ → ∃ R, Γ.Sound R)
/-- **The tests of the specification can be met.** A deal passes KeyCheck and all further tests with a positive chance, for each list. -/
def TestsMet : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ heavy, ∃ R, (L.setting L.tests heavy).Sound R
/-- **The table.** Numbers name rows, records differ, a class has at most one row of each size in the mode ahead, and each line stands in a list that passes. -/
def TableFits : Prop := (table.map (·.2.1.number)).Nodup ∧ (∀ L ∈ lines, ∀ L' ∈ lines, (L.record = L'.record ∨ L.toRow = L'.toRow.sized L.size ∧ L.T' = L'.T' ∧ L.mode = 0 ∧ L'.mode = 0) → L = L') ∧
  ∀ L ∈ lines, ∃ ρ ∈ keys, lineAt ρ L.number = L ∧ ∃ l : Listing ρ, l.Checks ∧ L.number ∈ l.numbers
/-- **Conditions on the rows**: the ranges that prover and verifier test, the sizes of sets, a scale of shares that is prime to `p'`, condition (R4) on the widths, and the length of a block, which is
`e^Λ/(1 - e^(-W))` to the nearest integer on the rows 140 to 149. -/
def RowsMeet : Prop := ∀ L ∈ lines, let K := L.checked 0 0
  (0 < L.m₀ ∧ L.m₀ < 2 ^ 7 ∧ L.m₁ < 2 ^ 11 ∧ 0 < L.b ∧ L.b ≤ 45200 ∧ |L.C| < 2 ^ 40 ∧ 0 < L.slack ∧ L.slack < 2 ^ 32 ∧ 0 < L.N₁ ∧ L.N₁ ≤ 1120700) ∧
  (L.T ≤ L.T' ∧ L.T' ≤ L.N ∧ L.T' ≤ 2 * L.T - 1) ∧ (L.D ≤ 2520 ∧ L.D.Coprime 1048573) ∧ (L.Centred ∧ L.bits = 11 ∧ L.comb = 128) ∧
  (K.dev 8 ≤ K.dev 7 ∧ K.dev 7 ≤ K.dev 0 ∧ K.dev 0 ≤ 6.2 * K.dev 8) ∧ (L.number < 150 → L.K = round (Real.exp (L.level / 1000) / (1 - Real.exp (-3.5))))
/-- **Control.** The check is not empty and not blind: the rest zero passes on each line, and a rest with `2²¹` in all entries of its first part fails. The test on the length refuses the rest zero. -/
def CheckDecides : Prop := ∀ L ∈ lines, (L.keyCheck 0).isSome ∧ L.keyCheck (fun _ => 2 ^ 21, 0) = none ∧ ¬ L.Long 0

end Glaze.Game.Joined
