import ExactSeeds.SlotRuns.Statement.Points
import ExactSeeds.Shares.Witness.EngineWeights
/-! # Ranks, points, coordinates and verdicts for runs on slots

The check fields, nodes, panels and weights are those of the witnesses of `Shares`. This file adds the order in which a slot fills its
bundles and its vectors of check 1, points and slots in each ring, a basis for the points of bits, and the coordinates that Verdict keeps. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common
open SeedEngine.Witness
open Shares.Witness (K degree basis basis_dim)

/-! ## Ranks -/

section Rank
variable {α : Type} [Fintype α]
/-- The number of members of `T` that come before `y`, in a fixed order of the type. -/
def rank (T : Finset α) (y : α) : ℕ := #{x ∈ T | Fintype.equivFin α x < Fintype.equivFin α y}
theorem rank_lt {T : Finset α} {y : α} (h : y ∈ T) : rank T y < #T :=
  card_lt_card (filter_ssubset.2 ⟨y, h, lt_irrefl _⟩)
theorem rank_lt_card (T : Finset α) (y : α) : rank T y < Fintype.card α :=
  (card_le_card (filter_subset_filter _ (subset_univ T))).trans_lt (rank_lt (mem_univ y))
theorem rank_lt_rank {T : Finset α} {x y : α} (hx : x ∈ T) (h : Fintype.equivFin α x < Fintype.equivFin α y) : rank T x < rank T y :=
  card_lt_card ((ssubset_iff_of_subset (monotone_filter_right _ fun _ _ k => k.trans h)).2 ⟨x, by simp [hx, h], by simp⟩)
theorem rank_inj {T : Finset α} {x y : α} (hx : x ∈ T) (hy : y ∈ T) (h : rank T x = rank T y) : x = y := by
  rcases lt_trichotomy (Fintype.equivFin α x) (Fintype.equivFin α y) with k | k | k
  exacts [absurd h (rank_lt_rank hx k).ne, (Fintype.equivFin α).injective k, absurd h (rank_lt_rank hy k).ne']

variable {S : Type} (w : ℕ) {n : ℕ} (room : Fintype.card α ≤ n) (D : Finset α) (h : α → S)
/-- Each slot fills its bundles from the first, with `w` places for a bundle: the bundle and the coordinate of the place `y`. -/
def fill (y : α) : Fin n × ℕ :=
  (⟨rank {x ∈ D | h x = h y} y / w, ((Nat.div_le_self ..).trans_lt (rank_lt_card ..)).trans_le room⟩, rank {x ∈ D | h x = h y} y % w)
theorem fill_lt {y : α} (hy : y ∈ D) : (fill w room D h y).1.val * w + (fill w room D h y).2 < #{x ∈ D | h x = h y} :=
  (Nat.div_add_mod' ..).trans_lt (rank_lt (by simp [hy]))
theorem fill_inj {y y' : α} (hy : y ∈ D) (hy' : y' ∈ D) (e : h y = h y') (same : fill w room D h y = fill w room D h y') : y = y' := by
  have a := congrArg (fun p : Fin n × ℕ => p.1.val * w + p.2) same
  simp only [fill, Nat.div_add_mod'] at a
  exact rank_inj (by simp [hy]) (by simp [hy', e]) (a.trans (by rw [e]))
end Rank

/-- A bound on the bundles of a round: the number of all places of `most` attempts. -/
def room (most : ℕ) (σ : Slots) : ℕ := ∑ c, Fintype.card (Fin most × Place σ c)
theorem le_room (most : ℕ) (σ : Slots) (c : Rg) : Fintype.card (Fin most × Place σ c) ≤ room most σ :=
  single_le_sum (f := fun c => Fintype.card (Fin most × Place σ c)) (fun _ _ => Nat.zero_le _) (mem_univ c)
/-- The entries of check 1 in a slot. -/
def entries (σ : Slots) {S : Type} (L : Layout S) (c : Rg) (t : S) : Finset (Option (Product σ c)) := {p | L.Stands c t p}
theorem mem_entries {σ : Slots} {S : Type} {L : Layout S} {c t} {p : Option (Product σ c)} : p ∈ entries σ L c t ↔ L.Stands c t p := by
  simp [entries]

/-! ## Points of bits -/

variable {m N κ : ℕ}
theorem card_bits (h : m ∣ 8) : Nat.card (GaloisField 2 m) = 2 ^ m := GaloisField.card 2 m (by rintro rfl; simp at h)
theorem dim_bits (h : m ∣ 8) : (powers m).dim = m := (powers m).finrank.symm.trans (GaloisField.finrank 2 (by rintro rfl; simp at h))
/-- Coordinate `b` on the powers of a generator. -/
def coord (m b : ℕ) : GaloisField 2 m →+ ZMod 2 :=
  if h : b < (powers m).dim then ((powers m).basis.coord ⟨b, h⟩).toAddMonoidHom else 0
theorem coord_pow (h : m ∣ 8) {b b' : ℕ} (hb : b < m) (hb' : b' < m) (v : ZMod 2) :
    coord m b ((powers m).gen ^ b' * algebraMap _ _ v) = if b = b' then v else 0 := by
  rw [← dim_bits h] at hb hb'
  rw [coord, dif_pos hb, mul_comm, ← Algebra.smul_def, ← (powers m).basis_eq_pow ⟨b', hb'⟩]
  change (powers m).basis.repr _ _ = _
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp [eq_comm]
/-- The field of points of bits lies in its check field. -/
def intoBits (h : m ∣ 8) : GaloisField 2 m →+* K .two :=
  haveI : NeZero m := ⟨by rintro rfl; simp at h⟩
  (exists_embedding 2 m 256 (h.trans (by decide))).some
/-- Points and slots in the field with `2 ^ m` elements. -/
def spotsE (h : m ∣ 8) (one : 0 < κ) (fit : N + κ ≤ 2 ^ m) : Spots (Fin N) (Fin κ) (GaloisField 2 m) :=
  (exists_spots _ (by rw [card_bits h]; simpa using fit) (⟨0, one⟩ : Fin κ)).choose
theorem fit_le (h : m ∣ 8) (fit : N + κ ≤ 2 ^ m) : N + κ ≤ 256 :=
  fit.trans (Nat.pow_le_pow_right two_pos (Nat.le_of_dvd (by decide) h))

/-! ## Verdicts -/

/-- The coordinates that Verdict keeps: 160 bits, 16 residues modulo `p` and seven modulo `q` if it is short, and else all. -/
def kept : Bool → Rg → ℕ | true, .two => 160 | true, .short => 16 | true, .long => 7 | false, c => degree c
theorem kept_le (brief : Bool) (c : Rg) : kept brief c ≤ (basis c).dim := by
  rw [basis_dim]; cases brief <;> cases c <;> decide
/-- The first coordinates on the powers of a generator of the check field. -/
def cut (brief : Bool) (c : Rg) : K c →+ (Fin (kept brief c) → c.V) :=
  (LinearMap.funLeft c.V c.V (Fin.castLE (kept_le brief c))).toAddMonoidHom.comp (basis c).basis.equivFun.toLinearMap.toAddMonoidHom
theorem cut_onto (brief : Bool) (c : Rg) : Surjective (cut brief c) :=
  (LinearMap.funLeft_surjective_of_injective c.V c.V _ (Fin.castLE_injective (kept_le brief c))).comp
    (basis c).basis.equivFun.surjective
theorem card_kept (brief : Bool) (c : Rg) : Fintype.card (Fin (kept brief c) → c.V) = c.size ^ kept brief c := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
end ExactSeeds.SlotRuns.Witness
