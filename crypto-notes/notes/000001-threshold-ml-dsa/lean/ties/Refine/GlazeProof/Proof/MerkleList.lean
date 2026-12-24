import Refine.GlazeProof.Proof.Abs
/-! # One level of the tree, on lists -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

/-- The places whose sibling is not known, and the places one level up. -/
def lone : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | i :: j :: rest => if i % 2 = 0 ∧ j = i + 1 then lone rest else lone (j :: rest) + 1
def ups : List ℕ → List ℕ
  | [] => []
  | [i] => [i / 2]
  | i :: j :: rest => i / 2 :: if i % 2 = 0 ∧ j = i + 1 then ups rest else ups (j :: rest)
/-- The digests one level up, with z for a node that is missing. -/
def above (node : Bytes → Bytes → Bytes) (z : Bytes) : List (ℕ × Bytes) → List Bytes → List Bytes
  | [], _ => []
  | [(i, d)], ns => [if i % 2 = 0 then node d (ns.headD z) else node (ns.headD z) d]
  | (i, d) :: (j, d') :: rest, ns =>
    if i % 2 = 0 ∧ j = i + 1 then node d d' :: above node z rest ns
    else (if i % 2 = 0 then node d (ns.headD z) else node (ns.headD z) d) :: above node z ((j, d') :: rest) ns.tail
/-- The next place holds the sibling of a. -/
def Sib (a : ℕ) (t : List ℕ) : Prop := a % 2 = 0 ∧ t.head? = some (a + 1)

theorem lone_cons (a : ℕ) (t : List ℕ) : lone (a :: t) = if Sib a t then lone t.tail else lone t + 1 := by
  cases t <;> simp [lone, Sib]
theorem ups_cons (a : ℕ) (t : List ℕ) : ups (a :: t) = a / 2 :: if Sib a t then ups t.tail else ups t := by
  cases t <;> simp [ups, Sib]
theorem above_cons (node z a d) (t : List (ℕ × Bytes)) (ns) : above node z ((a, d) :: t) ns =
    if Sib a (t.map (·.1)) then node d (t.headD (0, z)).2 :: above node z t.tail ns
    else (if a % 2 = 0 then node d (ns.headD z) else node (ns.headD z) d) :: above node z t ns.tail := by
  rcases t with _ | ⟨⟨j, d'⟩, t⟩ <;> simp [above, Sib]
theorem climb_eq (node z) (l : List (ℕ × Bytes)) (ns : List Bytes) : climb node l ns =
    if lone (l.map (·.1)) ≤ ns.length then some ((ups (l.map (·.1))).zip (above node z l ns), ns.drop (lone (l.map (·.1))))
    else none := by
  fun_induction climb node l ns with
  | case1 => simp [lone, ups]
  | case2 => simp [lone]
  | case3 => simp [lone, ups, above]
  | case4 i d j d' rest ns c ih => rw [ih]; simp only [List.map_cons, lone, ups, above, if_pos c]; split <;> simp
  | case5 i d j d' rest c => simp [lone, c]
  | case6 i d j d' rest c s ns ih =>
    rw [ih]; simp only [List.map_cons, lone, ups, above, if_neg c, List.length_cons, Nat.add_le_add_iff_right]; split <;> simp
theorem above_length (node z) (l : List (ℕ × Bytes)) (ns) : (above node z l ns).length = (ups (l.map (·.1))).length := by
  fun_induction above node z l ns with
  | case1 => rfl
  | case2 => rfl
  | case3 i d j d' rest ns c ih => simp only [List.map_cons, ups, if_pos c, List.length_cons, ih]
  | case4 i d j d' rest ns c ih => simpa only [List.map_cons, ups, if_neg c, List.length_cons, Nat.add_right_cancel_iff] using ih
theorem ups_le (l : List ℕ) : (ups l).length ≤ l.length ∧ lone l ≤ l.length ∧ ∀ x ∈ ups l, ∃ y ∈ l, x = y / 2 := by
  fun_induction lone l with
  | case1 => simp [ups]
  | case2 => simp [ups]
  | case3 i j rest c ih =>
    simp only [ups, if_pos c, List.length_cons, List.forall_mem_cons]
    exact ⟨by omega, by omega, ⟨i, by simp, rfl⟩, fun x m => (ih.2.2 x m).imp fun y h => ⟨by simp [h.1], h.2⟩⟩
  | case4 i j rest c ih =>
    simp only [ups, if_neg c, List.length_cons, List.forall_mem_cons] at ⊢
    have := ih.1; have := ih.2.1
    simp only [List.length_cons] at *
    exact ⟨by omega, by omega, ⟨i, by simp, rfl⟩, fun x m => (ih.2.2 x m).imp fun y h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩

/-- The state after k levels. -/
def levelsUp (node : Bytes → Bytes → Bytes) (s : List (ℕ × Bytes) × List Bytes) (k : ℕ) :=
  (List.range k).foldlM (fun s _ => climb node s.1 s.2) s
theorem levelsUp_succ (node s k) : levelsUp node s (k + 1) = (levelsUp node s k).bind fun s => climb node s.1 s.2 := by
  simp [levelsUp, List.range_succ, List.foldlM_append]
/-- The nodes that k levels take. -/
def needed (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => needed l k + lone (ups^[k] l)
theorem levelsUp_some {node l ns k r} (h : levelsUp node (l, ns) k = some r) :
    r.1.map (·.1) = ups^[k] (l.map (·.1)) ∧ r.2.length + needed (l.map (·.1)) k = ns.length := by
  induction k generalizing r with
  | zero => cases h; exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [levelsUp_succ] at h
    obtain ⟨s, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := ih e
    rw [climb_eq node []] at h
    split at h
    swap; · cases h
    cases h
    rename_i c
    rw [Function.iterate_succ_apply', needed, ← h1, List.map_fst_zip (above_length ..).ge, List.length_drop]
    exact ⟨rfl, by omega⟩

end Refine.Glaze.Argument
