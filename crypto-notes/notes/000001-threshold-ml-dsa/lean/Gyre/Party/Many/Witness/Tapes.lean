import Gyre.Party.Witness.HonestToy
/-! # The tape of a batch whose dealers give all receivers the same points -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical
open Gyre.Party.Witness (through_const)
variable {O : Oracles} {x : Task} {link fresh : ℕ → Bytes} {B : Batch} {pts : ℕ → ℕ → Fq}

/-- If the stream of dealer `i` is `pts i` for each receiver, its polynomials are constant, and each extracted value is a sum over the dealers. -/
theorem clear_const (nd : B.listed.Nodup) (small : ∀ i ∈ B.listed, i < 256) (some : ∀ i ∈ B.listed, B.seeded i ≠ [])
    (h : ∀ i ∈ B.listed, ∀ l, ∀ r < B.len, O.points (O.dealtKey (seedOf O x link fresh B i) B.sid i l) B.sid i l r = pts i r)
    {t : ℕ} (ht : t / (B.listed.length - B.f) < B.len) : clear O x link fresh B t =
      (B.listed.map fun i : ℕ => (i : Fq) ^ (t % (B.listed.length - B.f)) * pts i (t / (B.listed.length - B.f))).sum := by
  have one : ∀ i ∈ B.listed, through (B.seeded i) ((B.seeded i).map fun l =>
      B.stream O (O.dealtKey (seedOf O x link fresh B i) B.sid i l) i l) 0 B.len = (List.range B.len).map (pts i) := fun i hi => by
    rw [← through_const (P := B.seeded i) (points_of_le (nd.filter _) fun a ha => small a (List.mem_filter.1 ha).1) (some i hi)]
    exact congrArg (through _ · _ _) (List.map_congr_left fun l _ => List.map_congr_left fun c hc => h i hi l c (List.mem_range.1 hc))
  rw [clear, List.map_congr_left one, tape, ← List.map_prod_left_eq_zip, List.map_map]
  simp only [Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some]
/-- With two or more listed parties, some of them read their points from the stream of each dealer. -/
theorem seeded_ne (nd : B.listed.Nodup) (two : 2 ≤ B.listed.length) {i : ℕ} (hi : i ∈ B.listed) : B.seeded i ≠ [] := by
  have lt := List.idxOf_lt_length_of_mem hi
  have lt' : (B.listed.idxOf i + 1) % B.listed.length < B.listed.length := Nat.mod_lt _ (by omega)
  refine List.ne_nil_of_mem (a := B.listed[(B.listed.idxOf i + 1) % B.listed.length]) (List.mem_filter.2 ⟨List.getElem_mem _, ?_⟩)
  rw [nd.idxOf_getElem]
  generalize B.listed.idxOf i = a at *
  generalize B.listed.length = n at *
  have : ((a + 1) % n + n - a) % n = 1 := by
    rcases (show a + 1 < n ∨ a + 1 = n by omega) with e | e
    · rw [Nat.mod_eq_of_lt e, show a + 1 + n - a = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [e, Nat.mod_self, show 0 + n - a = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  simp [this]
end Gyre.Party.Many.Witness
