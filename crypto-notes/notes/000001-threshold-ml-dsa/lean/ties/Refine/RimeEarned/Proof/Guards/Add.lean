import Refine.RimeEarned.Proof.Pieces.Shares.Lists
import Refine.RimeEarned.Statement.Guards
/-! # Shares on replicated pieces add up -/
noncomputable section
namespace Refine.RimeEarned.Guards.Add
open Classical Finset Rust Fips204 RimeCapped Pieces
open RimeCappedAny (Parties holding whole)
variable {φ : Fns} {ρ : Row}
theorem bind_ok {α β : Type} {r : Except Why α} {f : α → Except Why β} {z} (h : r >>= f = .ok z) : ∃ a, r = .ok a ∧ f a = .ok z := by
  cases r with
  | error w => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem must_ok {α : Type} {o : Option α} {w z} (h : must w o = .ok z) : o = some z := by cases o <;> cases h; rfl
theorem of_every {α : Type} [Inhabited α] {n : ℕ} {f : ℕ → Option α} {x} (h : every n f = some x) {i} (hi : i < n) : f i = some (x i) := by
  unfold every at h
  split_ifs at h with c
  cases h
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (c i hi)
  simp [e]
theorem list_sum {S : List ℕ} (h : S.Nodup) (f : ℕ → ℤ) : (S.map f).sum = ∑ i ∈ S.toFinset, f i := (List.sum_toFinset f h).symm
/-- If each place has one owner in S, who holds it, then the sums over the owned places add up to the sum over all places. -/
theorem cover (L : List Parties) {S : List ℕ} (h : S.Nodup) (own : ℕ → Option ℕ) (H : ∀ m < L.length, ∃ i ∈ S, own m = some i ∧ i ∈ L[m]!)
    (w : ℕ → ℤ) : (S.map fun i => (((holding L [i]).filter fun m => own m = some i).map w).sum).sum = ∑ m ∈ range L.length, w m := by
  have e (i : ℕ) : (((holding L [i]).filter fun m => own m = some i).map w).sum =
      ∑ m ∈ range L.length, if own m = some i ∧ i ∈ L[m]! then w m else 0 := by
    rw [list_sum ((holding_sorted L [i]).nodup.filter _), ← sum_filter]
    congr 1; ext m; simp [mem_holding]; tauto
  simp only [e, list_sum h]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨i, hi, e1, e2⟩ := H m (mem_range.1 hm)
  rw [sum_eq_single_of_mem i (List.mem_toFinset.2 hi) fun l _ ne => if_neg fun c => ne (Option.some.inj (c.1.symm.trans e1)), if_pos ⟨e1, e2⟩]
/-- The seed at a held place, in the joined seeds. -/
theorem seed_at {l : List ℕ} {seed : ℕ → Bytes} (hs : ∀ m, (seed m).length = 32) {m} (hm : m ∈ l) :
    part (l.flatMap seed) (32 * l.idxOf m) 32 = seed m := by
  have lt := List.idxOf_lt_length_iff.2 hm
  rw [Sh.part_flat hs lt, getElem!_pos l _ lt, List.getElem_idxOf]
/-- Shares from one list of seeds. -/
theorem drawn_from {gid salt i s} {seed : ℕ → Bytes} (hs : ∀ m, (seed m).length = 32)
    (h : shares φ ρ gid salt i ((ρ.held i).flatMap seed) = .ok s) : (∀ m ∈ ρ.held i, piece φ ρ (seed m) salt m = some (s.piece m)) ∧
    ∀ l, s.pair l = φ.H "pair" [gid, le 2 (min i l), le 2 (max i l), common ρ seed [i, l]] 32 := by
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨y, -, h⟩ := bind_ok h
  cases h
  refine ⟨fun m hm => ?_, fun l => ?_⟩
  · have := of_every (must_ok hx) (mem_holding.1 hm).1
    simpa only [if_pos hm, seed_at hs hm] using this
  · have : common ρ (fun m => part ((ρ.held i).flatMap seed) (32 * (ρ.held i).idxOf m) 32) [i, l] = common ρ seed [i, l] := by
      refine List.flatMap_congr fun m hm => seed_at hs (mem_holding.2 ?_)
      obtain ⟨h1, h2⟩ := mem_holding.1 hm
      exact ⟨h1, fun j hj => h2 (by simp_all)⟩
    simp only [this]
theorem common_swap (seed : ℕ → Bytes) (i l : ℕ) : common ρ seed [i, l] = common ρ seed [l, i] := by
  unfold common holding
  congr 1
  exact List.filter_congr fun m _ => by simp [and_comm]
/-- A holder set meets each signer set. -/
theorem meets (hρ : ρ ∈ rows) {S} (hS : S ∈ ρ.sets ρ.T) {m} (hm : m < ρ.holders.length) :
    ∃ i ∈ S, (ρ.holders[m]! ∩ S).head? = some i ∧ i ∈ ρ.holders[m]! := by
  have hU : ρ.holders[m]! ∈ ρ.sets ρ.g := by rw [getElem!_pos ρ.holders m hm]; exact List.getElem_mem hm
  obtain ⟨u1, u2, u3⟩ := mem_sets.1 hU
  obtain ⟨s1, s2, s3⟩ := mem_sets.1 hS
  have hN := (by decide +kernel : ∀ ρ ∈ rows, ρ.T ≤ ρ.N) ρ hρ
  generalize ρ.holders[m]! = U at *
  cases e : U ∩ S with
  | cons i r =>
    have : i ∈ U ∩ S := by rw [e]; simp
    exact ⟨i, (List.mem_inter_iff.1 this).2, rfl, (List.mem_inter_iff.1 this).1⟩
  | nil =>
    have dis : Disjoint U.toFinset S.toFinset := disjoint_left.2 fun j h1 h2 => by
      have : j ∈ U ∩ S := List.mem_inter_iff.2 ⟨List.mem_toFinset.1 h1, List.mem_toFinset.1 h2⟩
      rw [e] at this; cases this
    have sub : U.toFinset ∪ S.toFinset ⊆ Icc 1 ρ.N := fun j hj => by
      rcases mem_union.1 hj with c | c
      exacts [mem_Icc.2 (u3 j (List.mem_toFinset.1 c)), mem_Icc.2 (s3 j (List.mem_toFinset.1 c))]
    have := card_le_card sub
    rw [card_union_of_disjoint dis, List.toFinset_card_of_nodup u2.nodup, List.toFinset_card_of_nodup s2.nodup, u1, s1,
      Nat.card_Icc, Row.g] at this
    omega
theorem pieces_add : PiecesAdd := by
  intro φ ρ hρ _ S hS gid salt seed s hs h
  have nd := (mem_sets.1 hS).2.1.nodup
  let x (m : ℕ) : ℕ → ℤ := (piece φ ρ (seed m) salt m).getD 0
  have hx : ∀ i ∈ S, ∀ m ∈ ρ.held i, (s i).piece m = x m := fun i hi m hm => by
    simp only [x, (drawn_from hs (h i hi)).1 m hm, Option.getD_some]
  refine ⟨fun i hi l hl => ?_, x, fun m hm => ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [(drawn_from hs (h i hi)).2, (drawn_from hs (h l hl)).2, common_swap, min_comm, max_comm]
  · obtain ⟨i, hi, -, hU⟩ := meets hρ hS hm
    have hm' : m ∈ ρ.held i := mem_holding.2 ⟨hm, by simpa using hU⟩
    rw [← hx i hi m hm']; exact (drawn_from hs (h i hi)).1 m hm'
  · rw [← cover ρ.holders nd (fun m => (ρ.holders[m]! ∩ S).head?) (fun m hm => meets hρ hS hm)]
    refine congrArg List.sum (List.map_congr_left fun i hi => congrArg List.sum (List.map_congr_left fun m hm => ?_))
    rw [hx i hi m (List.mem_of_mem_filter hm)]
  · refine cover ρ.holders List.nodup_range' (fun m => ρ.holders[m]!.head?) (fun m hm => ?_) _
    have hU : ρ.holders[m]! ∈ ρ.sets ρ.g := by rw [getElem!_pos ρ.holders m hm]; exact List.getElem_mem hm
    obtain ⟨u1, -, u3⟩ := mem_sets.1 hU
    cases e : ρ.holders[m]! with
    | nil => rw [e, Row.g] at u1; cases u1
    | cons j r =>
      have := u3 j (by rw [e]; simp)
      exact ⟨j, List.mem_range'_1.2 (by omega), rfl, by simp⟩
end Refine.RimeEarned.Guards.Add
