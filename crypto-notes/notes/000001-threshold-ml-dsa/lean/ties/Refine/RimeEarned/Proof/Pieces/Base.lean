import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Picks
import Refine.RimeEarned.Statement.PiecesCalls
/-! # The rows on replicated pieces -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Result Rust rime_earned RimeCapped Fips204 Finset
open RimeCappedAny (Parties subsets bitset holding whole Size)
def rows : List Row := RimeEarned.rows.filter (·.kind = .pieces)
/-- x holds a row on replicated pieces. -/
structure IsRow (x : params.Row) (ρ : Row) : Prop where (mem : ρ ∈ rows) (first : RimeEarned.IsRow x ρ)
variable {x : params.Row} {ρ : Row}
theorem mem_rows : ρ ∈ rows ↔ ρ ∈ RimeEarned.rows ∧ ρ.kind = .pieces := by simp [rows]
theorem IsRow.of (h : RimeEarned.IsRow x ρ) (k : ρ.kind = .pieces) : IsRow x ρ := ⟨mem_rows.2 ⟨h.1, k⟩, h⟩
theorem IsRow.kind (h : IsRow x ρ) : ρ.kind = .pieces := (mem_rows.1 h.1).2
theorem IsRow.number (h : IsRow x ρ) : x.number.val = ρ.number := h.first.number
theorem IsRow.t (h : IsRow x ρ) : x.t.val = ρ.T := h.first.t
theorem IsRow.b1 (h : IsRow x ρ) : x.b1.val = ρ.b1 := h.first.b1
theorem IsRow.ba (h : IsRow x ρ) : x.ba.val = ρ.bA := h.first.ba
theorem IsRow.bb (h : IsRow x ρ) : x.bb.val = ρ.bB := h.first.bb
theorem IsRow.bw (h : IsRow x ρ) : x.bw.val = ρ.bW := h.first.bw
theorem IsRow.m (h : IsRow x ρ) : x.m.val = ρ.m := h.first.m
theorem IsRow.x1 (h : IsRow x ρ) : x.x1.val = ρ.X1 := h.first.x1
theorem IsRow.x2 (h : IsRow x ρ) : x.x2.val = ρ.X2 := h.first.x2
theorem IsRow.nb1 (h : IsRow x ρ) : x.nb1.val = ρ.nb1 := h.first.nb1
theorem IsRow.nb2 (h : IsRow x ρ) : x.nb2.val = ρ.nb2 := h.first.nb2
theorem IsRow.a1 (h : IsRow x ρ) : x.a1.val = ρ.a1 := h.first.a1
theorem IsRow.a2 (h : IsRow x ρ) : x.a2.val = ρ.a2 := h.first.a2
theorem IsRow.nr (h : IsRow x ρ) : x.nr.val = ρ.nr := h.first.nr
theorem IsRow.nc (h : IsRow x ρ) : x.nc.val = ρ.nc := h.first.nc
theorem IsRow.lv (h : IsRow x ρ) : x.lv.val = ρ.lv := h.first.lv
theorem IsRow.dl (h : IsRow x ρ) : x.dl.val = ρ.dl := h.first.dl
theorem IsRow.n (h : IsRow x ρ) : x.n.val = ρ.N := h.first.n
theorem IsRow.gam (h : IsRow x ρ) : x.gam.val = ρ.gam := h.first.gam
theorem IsRow.p1 (h : IsRow x ρ) : x.p1.val = ρ.P1 := h.first.p1
theorem IsRow.p2 (h : IsRow x ρ) : x.p2.val = ρ.P2 := h.first.p2
theorem IsRow.counts (h : IsRow x ρ) : nats x.counts.val = ρ.counts := h.first.counts
theorem IsRow.set (h : IsRow x ρ) : Mldsa.par x.set = ρ.P := h.first.set
theorem IsRow.forall₂ (h : IsRow x ρ) :
    List.Forall₂ (fun y s => y.k.val = s.k ∧ y.v.val = s.v ∧ ints y.w.val = s.w.map (↑)) x.sizes.val ρ.sizes := h.first.2.2
theorem IsRow.sizes (h : IsRow x ρ) : ρ.Sizes := h.first.sizes
theorem rows_sized (h : ρ ∈ rows) : ρ.Sizes := rows_sizes ρ (mem_rows.1 h).1

/-- The number of sublists of k + 1 entries that hold a given entry. -/
theorem count_mem {a : ℕ} : ∀ (l : List ℕ) (k : ℕ), l.Nodup → a ∈ l →
    ((subsets (k + 1) l).filter ([a] ⊆ ·)).length = (l.length - 1).choose k
  | [], _, _, h => by cases h
  | b :: t, k, hn, ha => by
    rw [List.nodup_cons] at hn
    rw [subsets, List.filter_append, List.length_append, List.filter_map, List.length_map, List.length_cons, Nat.add_sub_cancel]
    by_cases c : a = b
    · subst c
      rw [List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 fun S hS => by
        simpa using fun m => hn.1 (((Picks.mem_subsets _ _ _).1 hS).1.subset m), Picks.subsets_length]
      rfl
    · have m : a ∈ t := (List.mem_cons.1 ha).resolve_left c
      have e : (subsets k t).filter ((fun S : List ℕ => decide ([a] ⊆ S)) ∘ (b :: ·)) = (subsets k t).filter ([a] ⊆ ·) :=
        List.filter_congr fun S _ => by simp [c]
      have p := List.length_pos_of_mem m
      rw [e, count_mem t k hn.2 m]
      cases k with
      | zero => simp [subsets]
      | succ k =>
        rw [count_mem t k hn.2 m]
        obtain ⟨n, hn⟩ : ∃ n, t.length = n + 1 := ⟨t.length - 1, by omega⟩
        rw [hn, Nat.add_sub_cancel, Nat.choose_succ_succ]
theorem holding_length (L : List Parties) (G : Parties) : (holding L G).length = (L.filter (G ⊆ ·)).length := by
  have e : L = (List.range L.length).map (L[·]!) := List.ext_getElem (by simp) fun j h _ => by simp [h]
  conv_rhs => rw [e, List.filter_map, List.length_map]
  rfl
/-- The number of sublists of k + 1 entries of a range that start with j. -/
theorem count_head (j k : ℕ) : ∀ (n a : ℕ), a ≤ j → j < a + n →
    ((subsets (k + 1) (List.range' a n)).filter (·.head? = some j)).length = (a + n - 1 - j).choose k
  | 0, a, h1, h2 => by omega
  | n + 1, a, h1, h2 => by
    rw [List.range'_succ, subsets, List.filter_append, List.length_append, List.filter_map, List.length_map]
    by_cases c : a = j
    · subst c
      rw [List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 fun S hS => by
        have := ((Picks.mem_subsets _ _ _).1 hS).1.subset
        simpa using fun m => by have := List.mem_range'_1.1 (this (List.mem_of_mem_head? m)); omega, Picks.subsets_length,
        List.length_range', show a + (n + 1) - 1 - a = n by omega]
      rfl
    · rw [List.filter_eq_nil_iff.2 (by simpa using fun _ _ => c), count_head j k n (a + 1) (by omega) (by omega),
        show a + 1 + n - 1 - j = a + (n + 1) - 1 - j by omega]
      exact Nat.zero_add _
theorem sum_swap {α β : Type} (A : List α) (L : List β) (P : α → β → Bool) :
    (A.map fun l => (L.filter (P l)).length).sum = (L.map fun S => (A.filter (P · S)).length).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction L with
    | nil => simp
    | cons T M ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih]
      cases P a T <;> simp <;> omega
theorem sum_if {β : Type} (M : List β) (p : β → Prop) [DecidablePred p] (g : ℕ) :
    (M.map fun S => if p S then g else 0).sum = g * (M.filter (p ·)).length := by
  induction M with
  | nil => simp
  | cons S M ih => by_cases c : p S <;> simp [List.filter_cons, c, ih, Nat.mul_add, Nat.add_comm]
/-- Party j sends a seed to each other holder of each set whose least party it is. -/
theorem sent_all (N g : ℕ) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ N) : let L := subsets (g + 1) (List.range' 1 N)
    ((List.range' 1 N).map fun l => ((holding L [l]).filter fun m => l ≠ j ∧ L[m]!.head? = some j).length).sum = g * (N - j).choose g := by
  intro L
  have e l : ((holding L [l]).filter fun m => l ≠ j ∧ L[m]!.head? = some j).length =
      (L.filter fun S => decide (l ∈ S ∧ l ≠ j ∧ S.head? = some j)).length := by
    have e : L = (List.range L.length).map (L[·]!) := List.ext_getElem (by simp) fun j h _ => by simp [h]
    conv_rhs => rw [e, List.filter_map, List.length_map]
    rw [holding, List.filter_filter]
    exact congrArg _ (List.filter_congr fun m _ => by simp [Bool.and_comm, Bool.and_left_comm, Bool.and_assoc])
  simp only [e]
  rw [sum_swap _ L fun l S => decide (l ∈ S ∧ l ≠ j ∧ S.head? = some j)]
  have f S (hS : S ∈ L) : ((List.range' 1 N).filter fun l => decide (l ∈ S ∧ l ≠ j ∧ S.head? = some j)).length =
      if S.head? = some j then g else 0 := by
    obtain ⟨s, l⟩ := (Picks.mem_subsets _ _ _).1 hS
    split_ifs with c
    · have nd : S.Nodup := (List.nodup_range' ..).sublist s
      have p : ((List.range' 1 N).filter fun l => decide (l ∈ S ∧ l ≠ j ∧ S.head? = some j)).Perm (S.erase j) :=
        (List.perm_ext_iff_of_nodup ((List.nodup_range' ..).filter _) (nd.erase _)).2 fun x => by
          rw [List.mem_filter, nd.mem_erase_iff]; simp only [decide_eq_true_eq]
          exact ⟨fun h => ⟨h.2.2.1, h.2.1⟩, fun h => ⟨s.subset h.2, h.2, h.1, c⟩⟩
      rw [p.length_eq, List.length_erase_of_mem (List.mem_of_mem_head? c), l]; rfl
    · simp [c]
  rw [List.map_congr_left f, ← show 1 + N - 1 - j = N - j by omega, ← count_head j g N 1 hj.1 (by omega), sum_if]
theorem sets_length (ρ : Row) (k : ℕ) : (ρ.sets k).length = ρ.N.choose k := by rw [Row.sets, Picks.subsets_length, List.length_range']
theorem sets_holding (ρ : Row) {k i : ℕ} (hk : 1 ≤ k) :
    ((ρ.sets k).filter ([i] ⊆ ·)).length = if 1 ≤ i ∧ i ≤ ρ.N then (ρ.N - 1).choose (k - 1) else 0 := by
  split_ifs with c
  · have := count_mem (a := i) (List.range' 1 ρ.N) (k - 1) List.nodup_range' (List.mem_range'_1.2 (by omega))
    rwa [Nat.sub_add_cancel hk, List.length_range'] at this
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro S hS
    simpa using fun m => c (by have := List.mem_range'_1.1 (((Picks.mem_subsets _ _ _).1 hS).1.subset m); omega)
/-- The number of pieces that a party holds. -/
theorem held_length (ρ : Row) {i : ℕ} (hi : 1 ≤ i ∧ i ≤ ρ.N) : (ρ.held i).length = (ρ.N - 1).choose (ρ.N - ρ.T) := by
  rw [Row.held, holding_length, Row.holders, sets_holding ρ (by unfold Row.g; omega), if_pos hi, Row.g, Nat.add_sub_cancel]
theorem held_le (ρ : Row) (i : ℕ) : (ρ.held i).length ≤ (ρ.N - 1).choose (ρ.N - ρ.T) := by
  rw [Row.held, holding_length, Row.holders, sets_holding ρ (by unfold Row.g; omega), Row.g, Nat.add_sub_cancel]
  split_ifs <;> omega
theorem own_le (ρ : Row) (h : ∀ s ∈ ρ.sizes, 1 ≤ s.k) (i : ℕ) :
    (ρ.own i).length ≤ (ρ.sizes.map fun s => (ρ.N - 1).choose (s.k - 1)).sum := by
  rw [Row.own, holding_length, Row.groups, List.filter_flatMap, List.length_flatMap]
  refine List.sum_le_sum fun s hs => ?_
  rw [sets_holding ρ (h s hs)]
  split_ifs <;> omega
/-- Sizes of the sharing on both rows. The row with a key check is the small one. -/
structure Counted (ρ : Row) : Prop where
  (N : ρ.T < ρ.N ∧ ρ.N ≤ 19) (g : 4 ≤ ρ.g ∧ ρ.g ≤ 7 ∧ ρ.g ≤ ρ.T ∧ ρ.g = ρ.N - ρ.T + 1)
  (holders : ρ.holders.length ≤ 50388 ∧ ∀ i, (ρ.held i).length ≤ 18564)
  (groups : ρ.groups.length ≤ 43795 ∧ ∀ i, (ρ.own i).length ≤ 12616) (odd : (ρ.odd = 3 ∨ ρ.odd = 105) ∧ ρ.den = 4096 * ρ.odd)
  (quorums : (ρ.sets ρ.T).length ≤ 27132)
  (small : ρ.nc ≠ 0 → ρ.N = 10 ∧ ρ.T = 7 ∧ ρ.odd = 3 ∧ ρ.l = 5 ∧ ρ.k = 6 ∧ (ρ.sets ρ.T).length ≤ 120 ∧
    ∀ i, (ρ.held i).length ≤ 84 ∧ (ρ.own i).length ≤ 46)
  (sizes : (ρ.sizes.map (·.k)).Nodup ∧ ρ.sizes.length ≤ 6 ∧ ∀ s ∈ ρ.sizes, s.w.length = s.k ∧ 1 ≤ s.k ∧ s.k < ρ.g ∧ ∀ w ∈ s.w, w < 2 ^ 10)
theorem rows_counted : ∀ ρ ∈ rows, Counted ρ := by
  have : ∀ ρ ∈ rows, (ρ.T < ρ.N ∧ ρ.N ≤ 19) ∧ (4 ≤ ρ.g ∧ ρ.g ≤ 7 ∧ ρ.g ≤ ρ.T) ∧
    (ρ.N.choose ρ.g ≤ 50388 ∧ (ρ.N - 1).choose (ρ.N - ρ.T) ≤ 18564) ∧
    ((ρ.sizes.map fun s => ρ.N.choose s.k).sum ≤ 43795 ∧ (ρ.sizes.map fun s => (ρ.N - 1).choose (s.k - 1)).sum ≤ 12616) ∧
    ((ρ.odd = 3 ∨ ρ.odd = 105) ∧ ρ.den = 4096 * ρ.odd) ∧ ρ.N.choose ρ.T ≤ 27132 ∧
    (ρ.nc ≠ 0 → ρ.N = 10 ∧ ρ.T = 7 ∧ ρ.odd = 3 ∧ ρ.l = 5 ∧ ρ.k = 6 ∧ (ρ.sizes.map fun s => (ρ.N - 1).choose (s.k - 1)).sum ≤ 46) ∧
    ((ρ.sizes.map (·.k)).Nodup ∧ ρ.sizes.length ≤ 6 ∧ ∀ s ∈ ρ.sizes, s.w.length = s.k ∧ 1 ≤ s.k ∧ s.k < ρ.g ∧ ∀ w ∈ s.w, w < 2 ^ 10) := by
    decide +kernel
  intro ρ h
  obtain ⟨a, b, c, d, e, f, g, s⟩ := this ρ h
  have own := own_le ρ fun z hz => (s.2.2 z hz).2.1
  refine ⟨a, ⟨b.1, b.2.1, b.2.2, rfl⟩, ⟨by rw [Row.holders, sets_length]; exact c.1, fun i => (held_le ρ i).trans c.2⟩,
    ⟨?_, fun i => (own i).trans d.2⟩, e, by rwa [sets_length], fun n => ?_, s⟩
  · rw [Row.groups, List.length_flatMap]; simpa only [sets_length] using d.1
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g n
    refine ⟨g1, g2, g3, g4, g5, by rw [sets_length, g1, g2]; decide, fun i => ⟨(held_le ρ i).trans ?_, (own i).trans g6⟩⟩
    rw [g1, g2]; decide
theorem IsRow.counted (h : IsRow x ρ) : Counted ρ := rows_counted ρ h.1
end Refine.RimeEarned.Pieces
