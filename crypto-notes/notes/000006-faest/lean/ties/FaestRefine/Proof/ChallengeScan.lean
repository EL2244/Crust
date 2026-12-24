import Faest.Proof.TreeAnc
import Mathlib.Data.List.Sort
/-! The walk of revealed_nodes up the tree, on lists of numbers. -/
namespace FaestRefine
open Faest Faest.Ctx
variable {C : Ctx} {δ : C.Chal} {t : Nat} {q rev : List Nat}

/-- The parents from `t` on are done: `q` lists the hidden nodes from `t` to `2t`, and `rev` the revealed nodes after `2t`. -/
structure Scan (δ : C.Chal) (t : Nat) (q rev : List Nat) : Prop where
  le : t ≤ C.P.L - 1
  q_sorted : q.Pairwise (· > ·)
  q_mem : ∀ x, x ∈ q ↔ C.hidden δ x = true ∧ t ≤ x ∧ x ≤ 2 * t
  rev_sorted : rev.Pairwise (· > ·)
  rev_mem : ∀ x, x ∈ rev ↔ x ∈ C.revealed δ ∧ 2 * t < x

theorem revealed_sorted (δ : C.Chal) : (C.revealed δ).Pairwise (· > ·) := by
  refine List.Pairwise.filterMap _ (R := (· > ·)) (fun a a' h b hb b' hb' => ?_) (List.pairwise_reverse.2 List.pairwise_lt_range)
  split at hb <;> split at hb' <;> simp at hb hb'
  have := Bool.toNat_le (C.hidden δ (2 * a' + 1))
  omega

theorem Scan.start (hP : ParamsOK C.P) (h : q.Pairwise (· > ·)) (hq : ∀ x, x ∈ q ↔ ∃ i < C.P.tau, x = C.P.pos i (C.idx δ i)) :
    Scan δ (C.P.L - 1) q [] := by
  refine ⟨le_rfl, h, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, .nil, fun x => by simp [mem_revealed]; omega⟩
  · obtain ⟨i, hi, rfl⟩ := (hq x).1 hx
    have := Params.pos_lt hP hi (idx_lt δ i)
    exact ⟨(hidden_pos_iff hP δ hi (idx_lt δ i)).2 rfl, C.P.pos_ge .., by omega⟩
  · exact (hq x).2 ((hidden_leaf_iff hP δ hx.2.1).1 hx.1)

theorem Scan.stop (h : Scan δ t (0 :: q) rev) : rev = C.revealed δ := by
  obtain rfl : t = 0 := by have := (h.q_mem 0).1 (by simp); omega
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => by omega) h.rev_sorted (revealed_sorted δ) ?_
  refine (List.perm_ext_iff_of_nodup (h.rev_sorted.imp Nat.ne_of_gt) (revealed_nodup δ)).2 fun x => ?_
  rw [h.rev_mem, mem_revealed]; exact and_iff_left_of_imp (·.1)

/-- One turn, on the node `a` with the parent `p` and the sibling `s`. -/
theorem Scan.step {a p s y : Nat} {r : List Nat} (h : Scan δ t (a :: q) rev)
    (hs : a = 2 * p + 1 ∧ s = 2 * p + 2 ∨ a = 2 * p + 2 ∧ s = 2 * p + 1) (hy : y :: r = q ++ [p]) :
    C.hidden δ p = true ∧ if y = s then Scan δ p r rev else Scan δ p (y :: r) (rev ++ [s]) := by
  obtain ⟨h1, h2_1, h3, h4, h5⟩ := h
  obtain ⟨h2, h6⟩ := List.pairwise_cons.1 h2_1
  obtain ⟨ha, hta, hat⟩ := (h3 a).1 (by simp)
  have hp : C.hidden δ p = true := by have := hidden_parent ha; rwa [show (a - 1) / 2 = p by omega] at this
  have hq x : x ∈ q ↔ C.hidden δ x = true ∧ t ≤ x ∧ x < a := by grind
  have gap x (hx : C.hidden δ x = true) : x ≤ p ∨ t ≤ x := by
    by_contra hc
    rcases hidden_child (by omega) hx with g | g <;> have := (h3 _).2 ⟨g, by omega, by omega⟩ <;> grind
  have hs' : (y :: r).Pairwise (· > ·) := by rw [hy, List.pairwise_append]; grind
  have hm x : x ∈ y :: r ↔ C.hidden δ x = true ∧ p ≤ x ∧ x < a := by rw [hy]; grind
  have hy := (List.pairwise_cons.1 hs').1
  have hr x : x ∈ C.revealed δ ∧ 2 * p < x ↔ x ∈ rev ∨ x = s ∧ C.hidden δ s = false := by
    have := gap ((x - 1) / 2)
    have : (x - 1) / 2 = p ↔ x = s ∨ x = a ∨ x = 0 ∧ p = 0 := by omega
    rw [h5, mem_revealed]; clear h5 hm hq h3 gap; grind
  have hn : C.hidden δ s = true → y = s := by have := h3 s; have := hm s; have := hm y; clear hr h5; grind
  clear h3 hq h2 h6 h2_1
  refine ⟨hp, ?_⟩
  split
  · exact ⟨by omega, hs'.tail, by clear hr h5; grind, h4, by grind⟩
  · exact ⟨by omega, hs', by clear hr h5; grind, by rw [List.pairwise_append]; grind, by grind⟩

/-- A turn of the insertion pass, which has gone through `a` and carries `x`. -/
theorem insert_step {a b : List Nat} {x y : Nat} (h : (a ++ y :: b).Pairwise (· > ·)) (ha : ∀ z ∈ a, x < z) (hx : x ∉ y :: b) :
    if y < x then (a ++ x :: b).Pairwise (· > ·) ∧ (∀ z ∈ a ++ [x], y < z) ∧ y ∉ b else (∀ z ∈ a ++ [y], x < z) ∧ x ∉ b := by
  simp only [List.pairwise_append, List.pairwise_cons] at h ⊢
  grind

end FaestRefine
