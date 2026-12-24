import Refine.PingoHelped.Statement.Whole
import Refine.PingoHelped.Proof.Pieces
/-! # Carried pieces and shares sum to the key -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
namespace Sm

theorem members_and (G A : ℕ) : members (G &&& A) = (members G).filter A.testBit := by
  rw [members, members, List.filter_filter]
  exact List.filter_congr fun p _ => by rw [Nat.testBit_and, Bool.and_comm]
theorem dvd_fold (m a : ℕ) : a ∣ (range m).foldl (fun a k => a.lcm (k + 1)) a ∧ ∀ c, 0 < c → c ≤ m → c ∣ (range m).foldl (fun a k => a.lcm (k + 1)) a := by
  induction m with
  | zero => exact ⟨dvd_rfl, fun c h1 h2 => by omega⟩
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    refine ⟨ih.1.trans (Nat.dvd_lcm_left ..), fun c h1 h2 => ?_⟩
    rcases Nat.lt_or_eq_of_le h2 with h | rfl
    exacts [(ih.2 c h1 (by omega)).trans (Nat.dvd_lcm_left ..), Nat.dvd_lcm_right ..]
/-- Two sets among n parties with more than n members in all meet. -/
theorem meet {n G A : ℕ} (hG : G < 2 ^ n) (hA : A < 2 ^ n) (h : n < size G + size A) : 0 < size (G &&& A) := by
  by_contra c
  have e : (members G).filter A.testBit = [] := by rw [← members_and]; exact List.length_eq_zero_iff.1 (Nat.eq_zero_of_not_pos c)
  have nd : (members G ++ members A).Nodup := (members_nodup G).append (members_nodup A) fun p h1 h2 =>
    List.filter_eq_nil_iff.1 e p h1 (mem_members.1 h2).2
  have := (nd.subperm (l₂ := range n) fun p hp => List.mem_range.2 ((List.mem_append.1 hp).elim
    (fun q => lt_of_bit hG (mem_members.1 q).2) fun q => lt_of_bit hA (mem_members.1 q).2)).length_le
  rw [List.length_append, List.length_range] at this
  unfold size at h; omega
/-- The count of a piece's holders in an active set is positive and divides L. -/
theorem divides {x : Plan} (h : x.Valid) {A G} (hA : x.CanBeActive A) (hG : G ∈ x.holders) : 0 < size (G &&& A) ∧ size (G &&& A) ∣ x.line.lcm := by
  have r := h.rowed
  have one (m) (hm : m < x.lists.length) (c : ¬ (x.line.kind = 2 ∧ m + 1 = x.lists.length)) : size (x.lists[m] &&& A) = 1 := by
    have := hA.2.2 m hm
    rwa [if_neg c, getElem!_pos x.lists m hm, Nat.and_comm] at this
  rcases (by have := h.fine.2.1; omega : x.line.kind = 0 ∨ x.line.kind = 1 ∨ x.line.kind = 2) with k | k | k
  · rw [Plan.holders, if_pos k, mem_lex_iff (by omega), Plan.widest, if_pos k] at hG
    have p := meet hG.1 (within_lt.1 hA.1) (by rw [hG.2, hA.2.1]; omega)
    have l1 : size (G &&& A) ≤ size G := by rw [size, members_and]; exact List.length_filter_le ..
    have l2 : size (G &&& A) ≤ size A := by rw [Nat.and_comm, size, members_and]; exact List.length_filter_le ..
    rw [Line.lcm, if_pos k]
    exact ⟨p, (dvd_fold _ 1).2 _ p (by rw [hG.2] at l1; rw [hA.2.1] at l2; unfold Plan.row at *; omega)⟩
  · rw [Plan.holders, if_neg (by omega), if_pos k] at hG
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hG
    rw [one m hm (by omega)]; simp
  · obtain ⟨l, t, a, b, c, e, m, ab, bc, cN, -⟩ := h.triangle k
    have two := hA.2.2 l.length (by simp [e])
    rw [if_pos ⟨k, by simp [e]⟩, e, show (l ++ [t])[l.length]! = t by simp, Nat.and_comm, size, members_and, m] at two
    rw [Line.lcm, if_neg (by omega), if_neg (by omega)]
    rw [Plan.holders_triangle k e m] at hG
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with q | rfl | rfl | rfl
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem q
      have := one i (by simp [e]; omega) (by simp [e]; omega)
      simp only [e, List.getElem_append_left hi] at this
      rw [this]; simp
    all_goals
      rw [size, members_and, Plan.size_pair (by omega) (by omega)]
      revert two
      cases ha : A.testBit a <;> cases hb : A.testBit b <;> cases hc : A.testBit c <;> simp [List.filter_cons, ha, hb, hc]
theorem sum_filter {α M : Type} [AddCommMonoid M] (l : List α) (p : α → Bool) (f : α → M) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [List.filter_cons, c, ih]
theorem sum_comm {α β M : Type} [AddCommMonoid M] (l : List α) (m : List β) (f : α → β → M) :
    (l.map fun a => (m.map (f a)).sum).sum = (m.map fun b => (l.map (f · b)).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, List.sum_map_add]
theorem sum_const {α M : Type} [AddCommMonoid M] (l : List α) (p : α → Bool) (v : M) :
    (l.map fun x => if p x then v else 0).sum = (l.filter p).length • v := by
  rw [← sum_filter, List.map_const', List.sum_replicate]
/-- The carrier of a piece is a party. -/
theorem carrier_lt {x : Plan} (h : x.Valid) {y} (hy : y ∈ x.pieces) : y.2 < x.row.N := by
  have s := h.small
  obtain ⟨m, hm, rfl⟩ := List.mem_mapIdx.1 hy
  have g := List.getElem_mem hm
  have lt : (if x.line.kind = 0 then m % x.widest else 0) < (members x.holders[m]).length := by
    split
    · rename_i c
      have : x.holders[m] ∈ lex (range x.row.N) x.widest := by generalize x.holders[m] = G at g; rwa [Plan.holders, if_pos c] at g
      exact (Nat.mod_lt _ s.level.1).trans_eq ((mem_lex_iff (s.row.2.2.1.trans (by norm_num)) ..).1 this).2.symm
    · exact (s.holders.2.2 _ g).2.1
  dsimp only
  rw [getElem!_pos (members x.holders[m]) _ lt]
  exact lt_of_bit (within_lt.1 (s.holders.2.2 _ g).1) (mem_members.1 (List.getElem_mem lt)).2
end Sm

open Sm in
theorem sums : Sums := by
  intro k h total
  refine ⟨?_, fun A hA => ?_⟩
  · show ((range k.x.row.N).map fun i => ((k.x.pieces.filter (·.2 = i)).map fun y => (k.piece y.1).getD 0).sum).sum = _
    simp only [sum_filter]
    rw [sum_comm, List.map_congr_left (g := fun y => (k.piece y.1).getD 0) fun y hy => ?_]
    · have : k.x.pieces.map (·.1) = k.x.holders := List.ext_getElem (by simp [Plan.pieces]) fun i _ _ => by simp [Plan.pieces]
      simp only [total]
      rw [← this, List.map_map]; rfl
    · rw [sum_const (range k.x.row.N) (fun i => decide (y.2 = i)), ← List.countP_eq_length_filter,
        show (range k.x.row.N).countP (fun i => decide (y.2 = i)) = (range k.x.row.N).count y.2 from
          List.countP_congr fun i _ => by rw [decide_eq_true_iff, beq_iff_eq]; exact eq_comm, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 (carrier_lt h hy)), one_smul]
  · show ((members A).map fun i => ((k.x.holders.filter (·.testBit i)).map fun G =>
      ((k.x.line.lcm / size (G &&& A) : ℕ) : ℤ) • (k.piece G).getD 0).sum).sum = _
    simp only [sum_filter]
    rw [sum_comm, List.smul_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun G hG => ?_)
    rw [sum_const (members A) G.testBit, ← members_and, Nat.and_comm, ← size, ← natCast_zsmul, smul_smul, ← Nat.cast_mul,
      Nat.mul_div_cancel' (divides h hA hG).2]
    rfl

end Refine.PingoHelped
