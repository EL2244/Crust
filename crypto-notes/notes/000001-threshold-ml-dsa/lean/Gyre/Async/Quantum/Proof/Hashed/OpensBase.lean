import Gyre.Async.Quantum.Proof.Hashed.Plan
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Opening
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {h : In (V L) → Ans L} {D D' : Finset (In (V L) × Ans L)}

abbrev Apart (D : Finset (In (V L) × Ans L)) : Prop := ¬ HashChain.Clash (fun y : Ans L => (y.1 : ℕ)) D
abbrev Tabled (h : In (V L) → Ans L) (D : Finset (In (V L) × Ans L)) : Prop := ∀ y ∈ D, y.2 = h y.1
theorem find_mem {d x} (e : find D d = some x) : ∃ y, (x, y) ∈ D ∧ (y.1 : ℕ) = d := by
  unfold find at e
  split_ifs at e with k
  obtain rfl := Option.some.inj e
  exact ⟨_, k.choose_spec.1, k.choose_spec.2⟩
theorem find_head (hf : Tabled h D) {d x} (e : find D d = some x) : d = (h x).1 := by
  obtain ⟨y, h1, h2⟩ := find_mem e
  rw [← h2, show y = h x from hf _ h1]
theorem find_eq (hD : Apart D) {x y} (m : (x, y) ∈ D) : find D y.1 = some x := by
  have k : ∃ z ∈ D, (z.2.1 : ℕ) = y.1 := ⟨_, m, rfl⟩
  rw [find, dif_pos k]
  by_contra e
  exact hD ⟨_, k.choose_spec.1, _, m, fun e' => e (congrArg some e'), k.choose_spec.2⟩
theorem find_mono (hD : Apart D) (hs : D' ⊆ D) {d x} (e : find D' d = some x) : find D d = some x := by
  obtain ⟨y, h1, rfl⟩ := find_mem e
  exact find_eq hD (hs h1)

@[simp] theorem leaf_eq (z d) : (digs p h h).leaf z d = (h (.leaf z d)).1 := by simp only [digs, ite_self]
@[simp] theorem list_eq (z) : (digs p h h).list z = (h (.list z)).1 := rfl
@[simp] theorem node_eq (a b) : (digs p h h).node a b = (h (.node a b)).1 := rfl
@[simp] theorem vec_eq (s st j k e) : (digs p h h).vec s st j k e = (h (.vec (s, st, j, k) e)).1 := by simp only [digs, ite_self]

theorem below_succ {k d n a} : below D (k + 1) d n = some a ↔ ∃ l r, find D d = some (.node l r) ∧
    (if n < 2 ^ k then below D k l n else below D k r (n - 2 ^ k)) = some a := by
  rw [below, Option.bind_eq_some_iff]
  refine ⟨fun ⟨x, h1, h2⟩ => ?_, fun ⟨l, r, h1, h2⟩ => ⟨_, h1, h2⟩⟩
  cases x <;> first | exact ⟨_, _, h1, h2⟩ | cases h2
theorem below_mono (hD : Apart D) (hs : D' ⊆ D) : ∀ {k d n a}, below D' k d n = some a → below D k d n = some a
  | 0, _, _, _, e => e
  | k + 1, d, n, a, e => by
    obtain ⟨l, r, h1, h2⟩ := below_succ.1 e
    refine below_succ.2 ⟨l, r, find_mono hD hs h1, ?_⟩
    split_ifs at h2 ⊢ <;> exact below_mono hD hs h2
theorem getD_take (ds : List ℕ) {m n : ℕ} (e : n < m) : (ds.take m).getD n 0 = ds.getD n 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt e]
theorem getD_drop (ds : List ℕ) (m n : ℕ) : (ds.drop m).getD n 0 = ds.getD (m + n) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem below_tree (hf : Tabled h D) : ∀ (k d) (ds : List ℕ), (∀ n < 2 ^ k, below D k d n = some (ds.getD n 0)) →
    tree (digs p h h) k ds = d
  | 0, d, ds, e => by
    have := Option.some.inj (e 0 one_pos)
    cases ds <;> exact this.symm
  | k + 1, d, ds, e => by
    obtain ⟨l, r, h1, -⟩ := below_succ.1 (e 0 (by positivity))
    have sub n (hn : n < 2 ^ (k + 1)) : (if n < 2 ^ k then below D k l n else below D k r (n - 2 ^ k)) = some (ds.getD n 0) := by
      obtain ⟨l', r', h2, h3⟩ := below_succ.1 (e n hn)
      cases h1.symm.trans h2
      exact h3
    rw [tree, below_tree hf k l _ fun n hn => ?_, below_tree hf k r _ fun n hn => ?_, find_head hf h1, node_eq]
    · have := sub (2 ^ k + n) (by rw [pow_succ]; omega)
      rwa [if_neg (by omega), Nat.add_sub_cancel_left, ← getD_drop] at this
    · have := sub n (by rw [pow_succ]; omega)
      rwa [if_pos hn, ← getD_take ds hn] at this
theorem tree_below (hD : Apart D) : ∀ (k) (ds : List ℕ), (∀ y ∈ nodePts p h k ds, (y, h y) ∈ D) → ∀ n < 2 ^ k,
    below D k (tree (digs p h h) k ds) n = some (ds.getD n 0)
  | 0, ds, _, n, hn => by
    obtain rfl : n = 0 := by simpa using hn
    cases ds <;> rfl
  | k + 1, ds, e, n, hn => by
    simp only [nodePts, List.mem_append, List.mem_singleton] at e
    refine below_succ.2 ⟨_, _, find_eq hD (e _ (.inr rfl)), ?_⟩
    split_ifs with k'
    · rw [tree_below hD k _ (fun y hy => e y (.inl (.inl hy))) n k', getD_take ds k']
    · rw [tree_below hD k _ (fun y hy => e y (.inl (.inr hy))) _ (by rw [pow_succ] at hn; omega), getD_drop,
        Nat.add_sub_cancel' (by omega)]
theorem below_low : ∀ {k d n a l r}, n < 2 ^ (k + 1) → below D k d (n / 2) = some a → find D a = some (.node l r) →
    below D (k + 1) d n = some (if n % 2 = 0 then l else r)
  | 0, d, n, a, l, r, hn, e, f => by
    obtain rfl : d = a := Option.some.inj e
    refine below_succ.2 ⟨l, r, f, ?_⟩
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals rfl
  | k + 1, d, n, a, l, r, hn, e, f => by
    obtain ⟨l', r', h1, h2⟩ := below_succ.1 e
    refine below_succ.2 ⟨l', r', h1, ?_⟩
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have e3 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by rw [pow_succ, e2]; omega
    split_ifs at h2 with k'
    · rw [if_pos (by omega)]
      exact below_low (by omega) h2 f
    · rw [if_neg (by omega), below_low (n := n - 2 ^ (k + 1)) (by omega) (by rwa [show (n - 2 ^ (k + 1)) / 2 = n / 2 - 2 ^ k by omega]) f,
        show (n - 2 ^ (k + 1)) % 2 = n % 2 by omega]
theorem climb_below (hD : Apart D) : ∀ (ws : List ℕ) (v n), (∀ y ∈ pathPts h v n ws, (y, h y) ∈ D) → n < 2 ^ ws.length →
    below D ws.length (climb (digs p h h) v n ws) n = some v
  | [], _, _, _, _ => rfl
  | w :: ws, v, n, e, hn => by
    simp only [pathPts, List.forall_mem_cons] at e
    rw [List.length_cons] at hn ⊢
    have ih := climb_below hD ws _ _ e.2 (by rw [pow_succ] at hn; omega)
    have f := find_eq hD e.1
    rw [climb]
    by_cases k : n % 2 = 0
    · simp only [if_pos k] at ih f ⊢
      simpa only [if_pos k, node_eq] using below_low hn ih f
    · simp only [if_neg k] at ih f ⊢
      simpa only [if_neg k, node_eq] using below_low hn ih f
end Gyre.Async.Hashed.Opening
