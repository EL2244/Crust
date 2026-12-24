import ExactSeeds.Shares.Statement.Points
import SeedEngine.Witness.Rings
/-! # Rings, points, panels and vectors for runs on shares

Bits have points in the field with 256 elements, and residues in their own prime fields. The check fields have `2²⁵⁶`, `1021²⁶` and `q¹¹`
elements. Fields are fixed up to isomorphism only, and no modulus is named. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common
open SeedEngine (Points Nodes)
open SeedEngine.Witness

/-! ## Fields -/

instance prime : (c : Rg) → Fact c.size.Prime | .two => ⟨by norm_num⟩ | .short => ⟨by norm_num⟩ | .long => ⟨by norm_num⟩
instance primeShort : Fact (Nat.Prime 1021) := prime .short
/-- The degree of each check field over the values of its ring. -/
@[reducible] def degree : Rg → ℕ | .two => 256 | .short => 26 | .long => 11
instance (c : Rg) : NeZero (degree c) := ⟨by cases c <;> decide⟩
/-- The check fields. -/
abbrev K (c : Rg) := GaloisField c.size (degree c)
/-- The field of points of bits. -/
abbrev E := GaloisField 2 8

theorem card_K (c : Rg) : Fintype.card (K c) = c.size ^ degree c := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ (NeZero.ne _)]
theorem card_E : Fintype.card E = 256 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ (by decide)]; rfl
theorem residues_K (c : Rg) : SeedEngine.residues (K c) = Fintype.card (K c) := (residues_galoisField _ _).trans (card_K c).symm
/-- No check field has fewer than `q¹¹` elements. -/
theorem least_K (c : Rg) : q ^ 11 ≤ Fintype.card (K c) := by
  rw [card_K]; cases c <;> norm_num
/-- Coordinate 0 on the powers of a generator. -/
def first : E →+ ZMod 2 := ((powers 8).basis.coord ⟨0, (powers 8).dim_pos⟩).toAddMonoidHom
theorem first_bit (v : ZMod 2) : first (algebraMap _ _ v) = v := repr_algebraMap _ (powers_first 8) v
/-- The field of points of bits lies in its check field. -/
def embE : E →+* K .two := (exists_embedding 2 8 256 (by decide)).some
theorem exists_node (c : Rg) : ∃ ν : ℕ → K c, Nodes ν :=
  (exists_nodes (K c) (by rw [residues_K]; exact le_trans (by norm_num) (least_K c))).imp fun _ => And.left
/-- Fifteen distinct nodes in each check field. -/
def node (c : Rg) : ℕ → K c := (exists_node c).choose

/-! ## Points -/

variable {N : ℕ}
theorem exists_ptsE (h : N ≤ 255) : ∃ π : Points (Fin N) E, π.Slot 0 :=
  let ⟨s, hs⟩ := bit_row 8 N (by omega)
  ⟨s.points, hs ▸ (bits s).isSlot ()⟩
/-- Distinct points other than zero for at most 255 holders. -/
def ptsE (h : N ≤ 255) : Points (Fin N) E := (exists_ptsE h).choose
/-- Holder `j` stands at `j + 1` modulo a prime above the number of holders. -/
def ptsZ (p : ℕ) [Fact p.Prime] (h : N < p) : Points (Fin N) (ZMod p) := (primeSpots p N 1 h).points
theorem ptsZ_x (p : ℕ) [Fact p.Prime] (h : N < p) (j) : (ptsZ p h).x j = ((j.val + 1 : ℕ) : ZMod p) := (prime_row p N h).1 j
theorem ptsZ_slot (p : ℕ) [Fact p.Prime] (h : N < p) : (ptsZ p h).Slot 0 :=
  (prime_row p N h).2 ▸ (whole (primeSpots p N 1 h)).isSlot 0

/-! ## Panels -/

/-- The panel of `n` members of `O` for the place `k`. Panels follow each other around `O`, in the order of the holders. -/
def panel (n : ℕ) (O : Finset (Fin N)) (k : ℕ) : Finset (Fin N) := (((O.sort (· ≤ ·)).rotate (k * n)).take n).toFinset
theorem panel_subset (n : ℕ) (O : Finset (Fin N)) (k : ℕ) : panel n O k ⊆ O := fun _ h =>
  (mem_sort _).1 (List.mem_rotate.1 (List.mem_of_mem_take (List.mem_toFinset.1 h)))
theorem card_panel {n : ℕ} {O : Finset (Fin N)} (h : n ≤ #O) (k : ℕ) : #(panel n O k) = n := by
  rw [panel, List.toFinset_card_of_nodup ((List.nodup_rotate.2 (sort_nodup _ _)).sublist (List.take_sublist ..)),
    List.length_take, List.length_rotate, length_sort, min_eq_left h]

/-! ## The vectors of check 1 -/

/-- The products stand first, in a fixed order, and `x₀` follows them. -/
def lay (σ : Slots) (c : Rg) : Option (Product σ c) → ℕ
  | none => Fintype.card (Product σ c)
  | some t => Fintype.equivFin _ t
theorem lay_le (σ : Slots) (c : Rg) : ∀ t, lay σ c t ≤ Fintype.card (Product σ c)
  | none => le_rfl
  | some _ => (Fin.is_lt _).le
theorem lay_injective (σ : Slots) (c : Rg) : Injective (lay σ c)
  | none, none, _ => rfl
  | none, some _, h => absurd h (Fin.is_lt _).ne'
  | some _, none, h => absurd h (Fin.is_lt _).ne
  | some _, some _, h => congrArg some ((Fintype.equivFin _).injective (Fin.ext h))
theorem sum_part (g : Part → ℕ) : ∑ P, g P = g .low + g .kept + g .fresh := by
  rw [show (univ : Finset Part) = {.low, .kept, .fresh} from rfl, sum_insert (by decide), sum_pair (by decide), add_assoc]
/-- At the design's slots check 1 has 174 products on bits. -/
theorem products_two : Fintype.card (Product design .two) = 174 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := Seat design × Fin 3), Fintype.card_prod, Fintype.card_sigma,
    sum_part]
  simp only [Fintype.card_fin]; rfl
/-- It has 1,400 products modulo `p`. -/
theorem products_short : Fintype.card (Product design .short) = 1400 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_eq_fintype_card
    (α := ((P : Part) × Fin P.width) ⊕ ((s : Seat design) × Fin s.1.height)), Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_sigma, Fintype.sum_sigma, sum_part, sum_part]
  simp only [Fintype.card_fin, sum_const, card_univ]; rfl
/-- Three levels on bits and four modulo `p`. -/
def blocks : Rg → List ℕ | .two => [6, 6, 5] | .short => [7, 6, 6, 6] | .long => []
theorem lay_lt : ∀ c, c ≠ .long → ∀ t, lay design c t < (blocks c).prod
  | .two, _, t => (lay_le _ _ t).trans_lt (by rw [products_two]; decide)
  | .short, _, t => (lay_le _ _ t).trans_lt (by rw [products_short]; decide)
  | .long, h, _ => absurd rfl h
end ExactSeeds.Shares.Witness
