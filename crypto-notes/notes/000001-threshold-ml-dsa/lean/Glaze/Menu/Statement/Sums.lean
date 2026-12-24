import Mathlib

/-!
# Opened sums do not read the key

The step *Sums are known* in Lemma O1 of proofs/glaze-menu.md. Each set `Z` of at most `h` parties is
its own window and has one copy `n Z`. The set `H` of `m` parties is `H*` of that file, a copy is *inner* if its set lies in
`H`, and an inner copy is the hidden key `s` plus its offset. Offsets and all other copies are *known*. Copies, offsets and
`s` are integer vectors in steps of the grid, with one coefficient for each index in `κ`.

The claims are identities for each vector `s`, and *known* only names the offsets and the other copies. The printed numbers
need `H` of just `m = N - T + 1 = 9` parties. With fewer than 16 corrupt parties `H` is a set of nine honest ones, fixed ahead,
and not the set of all honest ones. The bytes of a sum are a function of it, so no claim names them.

Not in Lean: that offsets may be shown for `h > 5` or under key generation (`Glaze/SetCounts` treats a dealt key on small groups at `h ≤ 5`, with exact draws
and the reduction on ML-DSA-65), that the sums shorten a rest (the
numbers `c = 0` meet (O) too), steps and rounding, the six rounds, and all figures of Table O2 but the identity (O).
-/

namespace Glaze.Menu

open Finset

variable {N : ℕ} {κ : Type}

/-- The left side of (O). -/
def leftO (m d h : ℕ) (c : ℕ → ℤ) : ℤ := ∑ z ∈ Icc d h, c z * (m - d).choose (z - d)

/-- The sum `U_P`: the copies of all sets `Z ⊇ P` of `z ≤ h` parties, each times `c z`. -/
def opened (h : ℕ) (c : ℕ → ℤ) (n : Finset (Fin N) → κ → ℤ) (P : Finset (Fin N)) : κ → ℤ :=
  ∑ z ∈ Icc P.card h, c z • ∑ Z ∈ univ.filter (fun Z => P ⊆ Z ∧ Z.card = z), n Z

/-- The known values: the offset of each inner copy, and each other copy. -/
def known (H : Finset (Fin N)) (s : κ → ℤ) (n : Finset (Fin N) → κ → ℤ) : Finset (Fin N) → κ → ℤ :=
  fun Z => if Z ⊆ H then n Z - s else n Z

/-- **Lemma O1, the sums.** (a) The sum `U_P` is the same sum on the known values, plus the key times the left side of (O)
if `P` lies in `H`. (b) So under (O) it is the sum on the known values, for each set `P` of `d` parties. -/
def SumsClaim : Prop :=
  ∀ (N h : ℕ) (κ : Type) (c : ℕ → ℤ) (H P : Finset (Fin N)) (s : κ → ℤ) (n : Finset (Fin N) → κ → ℤ),
    opened h c n P = opened h c (known H s n) P + (if P ⊆ H then leftO H.card P.card h c else 0) • s ∧
    (leftO H.card P.card h c = 0 → opened h c n P = opened h c (known H s n) P)

/-- The sizes `d` of the four kinds. -/
def sizes : List ℕ := [1, 2, 2, 3]

/-- The seven classes of Table O2 with four kinds: `h`, and for each kind the numbers `c_d, .., c_h`, as the table of the
script holds them. For `h = 9, 7, 6` the class tuned for 17 signers comes before the one tuned for a mix. -/
def classes : List (ℕ × List (List ℤ)) :=
  [(9, [[65492, -7438, -250, -38, 22, 20, 14, 10, 8],
        [65515, -15486, -4133, 1730, 1325, 859, 605, 481],
        [-65495, 135, 1374, 627, 284, 148, 91, 66],
        [-65540, 5145, 1363, 495, 230, 131, 89]]),
   (9, [[65564, -8089, -214, 37, 28, 15, 8, 5, 4],
        [-65506, -1329, -37, 1221, 670, 365, 225, 161],
        [-65560, 829, 1672, 481, 170, 74, 40, 26],
        [-65534, 5120, 1421, 485, 206, 107, 67]]),
   (7, [[-65552, 4211, 297, 248, 94, 43, 24],
        [-65534, -3696, 750, 1237, 687, 396],
        [-65527, 1284, 1578, 455, 168, 76],
        [-65546, 5211, 1383, 502, 233]]),
   (7, [[-65542, 4313, 314, 251, 83, 34, 17],
        [-65513, -119, 927, 822, 395, 204],
        [-65520, 1011, 1811, 422, 130, 52],
        [-65529, 5184, 1435, 489, 208]]),
   (6, [[-65542, 2598, 551, 392, 87, 23],
        [-65555, -520, 1380, 779, 370],
        [-65520, 1783, 1634, 400, 135],
        [-65522, 5502, 1462, 529]]),
   (6, [[-65490, 6305, 323, 140, -11, -19],
        [-65548, 760, 1598, 552, 210],
        [-65520, 2688, 2809, -130, -221],
        [-65551, 5476, 1501, 509]]),
   (5, [[-65528, 2927, 629, 345, 74],
        [-65548, 3693, 1627, 158],
        [-65534, -1471, 1766, 1107],
        [-65532, 6572, 1740]])]

/-- The numbers `c_z` of a kind, given by its size `d` and its list. -/
def numbers (kind : ℕ × List ℤ) : ℕ → ℤ := fun z => kind.2.getD (z - kind.1) 0

/-- **The printed numbers meet (O)** at 17 of 25, where `m = 9`. So for each set `H` of nine among 25 parties, each sum of each
printed kind is the sum on the known values. -/
def ClassesClaim : Prop :=
  ∀ cl ∈ classes, cl.2.length = 4 ∧ ∀ kind ∈ sizes.zip cl.2,
    kind.2.length = cl.1 + 1 - kind.1 ∧ leftO (25 - 17 + 1) kind.1 cl.1 (numbers kind) = 0 ∧
    ∀ (κ : Type) (H P : Finset (Fin 25)) (s : κ → ℤ) (n : Finset (Fin 25) → κ → ℤ), H.card = 9 → P.card = kind.1 →
      opened cl.1 (numbers kind) n P = opened cl.1 (numbers kind) (known H s n) P

end Glaze.Menu
