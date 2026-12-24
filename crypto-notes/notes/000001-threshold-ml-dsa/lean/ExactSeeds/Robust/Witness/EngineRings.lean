import ExactSeeds.Robust.Statement.Points
import ExactSeeds.SlotRuns.Witness.EngineRings
/-! # The robust form on points: weights, bundles, entries of checks and rows of accounts

The check fields, nodes, points, slots and coordinates are those of the witnesses of `Shares` and `SlotRuns`. This file adds weights for the rows
of five attempts, bundles on a given number of slots, the entries of a check or an audit in a slot, and pairs and block counts for accounts. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common
open Shares (Rg Seat Place Product)
open Shares.Witness (K Fst snd pair pair_injective pairs_sound height_le)
open SlotRuns.Witness (rank rank_lt rank_lt_card rank_inj)

/-! ## Weights -/

/-- Two vectors of weights. The first has entries for each of five attempts. -/
abbrev Wt (σ : Slots) (c : Rg) := (Fin 5 × Fst σ c → K c) × (Fin (snd c) → K c)
/-- The row `x` of attempt `i` takes the pair of `x`, with `i` in its first entry. -/
def weight (σ : Slots) (c : Rg) (w : Wt σ c) (i : Fin 5) (x : Place σ c) : K c := w.1 (i, (pair σ c x).1) * w.2 (pair σ c x).2
/-- These weights hide false rows with chance at most `2/k`. -/
theorem weight_sound (σ : Slots) (c : Rg) (d : Fin 5 → Place σ c → c.V) (h : d ≠ 0) :
    mean (unif (Wt σ c)) (fun w => ind (∑ i, ∑ x, weight σ c w i x * algebraMap c.V (K c) (d i x) = 0)) ≤ 2 / Fintype.card (K c) := by
  have := pairs_sound (R := Fin 5 × Place σ c) c (fun y => ((y.1, (pair σ c y.2).1), (pair σ c y.2).2))
    (fun y y' e => by
      obtain ⟨a, b⟩ := Prod.mk.inj e
      obtain ⟨a, a'⟩ := Prod.mk.inj a
      exact Prod.ext a (pair_injective σ c (Prod.ext a' b)))
    (fun y => d y.1 y.2) fun e => h (funext fun i => funext fun x => congrFun e (i, x))
  simpa only [Fintype.sum_prod_type, weight] using this

/-! ## Bundles -/

section Bundles
variable {α : Type} [Fintype α] {κ n : ℕ} (w k : ℕ) (room : Fintype.card α ≤ n) (D : Finset α) (h : α → Fin (κ + 1))
/-- The number of earlier places with the same home. -/
def turn (y : α) : ℕ := rank {x ∈ D | h x = h y} y
theorem group_lt (s : Fin (κ + 1)) : s.val / k < κ + 1 := (Nat.div_le_self ..).trans_lt s.2
/-- Slots form groups of `k` in their order. Each slot fills the bundles of its group from the first, with `w` places for a bundle. -/
def pos (y : α) : Fin (n * (κ + 1)) × ℕ :=
  (⟨turn D h y / w * (κ + 1) + (h y).val / k, by
    have a : turn D h y / w + 1 ≤ n := (((Nat.div_le_self ..).trans_lt (rank_lt_card ..)).trans_le room)
    have b := group_lt k (h y)
    have := Nat.mul_le_mul_right (κ + 1) a
    rw [Nat.add_mul] at this
    omega⟩, turn D h y % w)
/-- The group of slots of a bundle. -/
def zone (b : Fin (n * (κ + 1))) : Finset (Fin (κ + 1)) := {s | s.val / k = b.val % (κ + 1)}
theorem card_zone (one : 0 < k) (b : Fin (n * (κ + 1))) : #(zone k b) ≤ k := by
  refine (card_le_card_of_injOn (t := range k) (fun s => s.val % k) (fun s _ => ?_) fun s hs s' hs' e => ?_).trans (card_range k).le
  · simpa using Nat.mod_lt _ one
  · have a : s.val / k = s'.val / k := ((mem_filter.1 hs).2).trans (mem_filter.1 hs').2.symm
    refine Fin.ext ?_
    rw [← Nat.div_add_mod s.val k, ← Nat.div_add_mod s'.val k, a]
    exact congrArg _ e
theorem pos_mod (y : α) : (pos w k room D h y).1.val % (κ + 1) = (h y).val / k := by
  change (_ * (κ + 1) + _) % _ = _
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (group_lt k _)]
theorem pos_div (y : α) : (pos w k room D h y).1.val / (κ + 1) = turn D h y / w := by
  change (_ * (κ + 1) + _) / _ = _
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos κ), Nat.div_eq_of_lt (group_lt k _), Nat.zero_add]
theorem mem_zone (y : α) (s : Fin (κ + 1)) : s ∈ zone k (pos w k room D h y).1 ↔ s.val / k = (h y).val / k := by
  simp [zone, pos_mod]
theorem pos_turn (y : α) : (pos w k room D h y).1.val / (κ + 1) * w + (pos w k room D h y).2 = turn D h y := by
  rw [pos_div]; exact Nat.div_add_mod' ..
theorem turn_lt {y : α} (hy : y ∈ D) : turn D h y < #{x ∈ D | h x = h y} := rank_lt (by simp [hy])
theorem pos_inj {y y' : α} (hy : y ∈ D) (hy' : y' ∈ D) (e : h y = h y') (same : pos w k room D h y = pos w k room D h y') : y = y' := by
  have a : turn D h y = turn D h y' := by rw [← pos_turn w k room, same, pos_turn]
  exact rank_inj (by simp [hy]) (by simp [hy', e]) (a.trans (by rw [turn, e]))
end Bundles

/-! ## The entries of a check -/

/-- The entries that a check may have in a slot. -/
def entries (σ : Slots) {S : Type} (mode : Mode) (L : Fin 5 → Layout S) (c : Rg) (t : S) : Finset (Option (Fin 5 × Product σ c)) :=
  {p | p.elim True fun p => (mode ≠ .audit → p.1 = 0) ∧ (L p.1).Has c p.2 t}
/-- The attempts under a test: five in an audit, and else one. -/
def covered (mode : Mode) : ℕ := if mode = .audit then 5 else 1
theorem card_entries (σ : Slots) {S : Type} (mode : Mode) (L : Fin 5 → Layout S) (c : Rg) (t : S) :
    #(entries σ mode L c t) ≤ covered mode * Fintype.card (Product σ c) + 1 := by
  unfold covered
  split_ifs with a
  · exact (card_le_univ _).trans (by rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin])
  · refine (card_le_card (t := univ.image (Option.map fun p => (0, p))) fun p hp => ?_).trans
      (card_image_le.trans (by rw [card_univ, Fintype.card_option, one_mul]))
    rcases p with _ | ⟨i, p⟩
    · exact mem_image.2 ⟨none, mem_univ _, rfl⟩
    · obtain rfl : i = 0 := (mem_filter.1 hp).2.1 a
      exact mem_image.2 ⟨some p, mem_univ _, rfl⟩

/-! ## Accounts -/

/-- The length of each vector of weights for up to `cap` rows. -/
abbrev side (cap : ℕ) : ℕ := cap.sqrt + 1
/-- Rows fill a square. -/
def cell (cap n : ℕ) : Fin (side cap) × Fin (side cap) := (Fin.ofNat _ (n / side cap), Fin.ofNat _ n)
theorem cell_inj (cap : ℕ) : Set.InjOn (cell cap) (Set.Iio cap) := fun n hn n' hn' e => by
  have lt {x : ℕ} (h : x < cap) : x / side cap < side cap := Nat.div_lt_of_lt_mul (h.trans (Nat.lt_succ_sqrt cap))
  obtain ⟨a, b⟩ := Prod.mk.inj e
  have a' : n / side cap % side cap = n' / side cap % side cap := congrArg Fin.val a
  have b' : n % side cap = n' % side cap := congrArg Fin.val b
  rw [Nat.mod_eq_of_lt (lt hn), Nat.mod_eq_of_lt (lt hn')] at a'
  rw [← Nat.div_add_mod n (side cap), ← Nat.div_add_mod n' (side cap), a', b']
/-- The least number of levels of eight blocks that holds `n` products and one more entry, and at least one level. -/
def cuts (n : ℕ) : List ℕ := List.replicate (Nat.log 8 n + 1) 8
theorem cuts_ne (n : ℕ) : cuts n ≠ [] := by simp [cuts]
theorem cuts_mem (n : ℕ) : ∀ b ∈ cuts n, 1 ≤ b ∧ b ≤ 8 := fun b h => by rw [List.eq_of_mem_replicate h]; decide
theorem lt_cuts (n : ℕ) : n < (cuts n).prod := by
  rw [cuts, List.prod_replicate]; exact Nat.lt_pow_succ_log_self (by decide) n
theorem length_cuts {n n' : ℕ} (h : n ≤ n') : (cuts n).length ≤ (cuts n').length := by
  simp only [cuts, List.length_replicate]
  exact Nat.succ_le_succ (Nat.log_mono_right h)
end ExactSeeds.Robust.Witness
