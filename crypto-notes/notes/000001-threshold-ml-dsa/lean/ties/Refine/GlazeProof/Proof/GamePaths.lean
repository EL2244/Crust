import Refine.GlazeProof.Statement.Game
import Refine.GlazeProof.Proof.Abs
/-! # One path for each opened position -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Setting}

theorem fixed_seq {α β : Type} (g : (z : Ora₃ Γ) → z.Ans) (p : Code₃ Γ α) (f : α → Code₃ Γ β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  show fixed g (p.bind f) = _
  induction p with
  | ret a => simp [Common.Prog.bind, Common.fixed]
  | draw p k ih => simp only [Common.Prog.bind, Common.fixed, ih, PMF.bind_bind]
  | ask z k ih => simp only [Common.Prog.bind, Common.fixed, ih]
theorem fixed_bind {α β : Type} (g : (z : Ora₃ Γ) → z.Ans) (p : Code₃ Γ α) (f : α → Code₃ Γ β) (a : α)
    (h : fixed g p = PMF.pure a) : fixed g (p >>= f) = fixed g (f a) := by
  rw [fixed_seq, h, PMF.pure_bind]
theorem fixed_each {α : Type} (g : (z : Ora₃ Γ) → z.Ans) (n : ℕ) (f : Fin n → Code₃ Γ α) (v : Fin n → α)
    (h : ∀ i, fixed g (f i) = PMF.pure (v i)) : fixed g (Common.each n f) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
  | succ n ih =>
    unfold Common.each
    rw [fixed_bind g _ _ _ (h 0), fixed_bind g _ _ _ (ih _ (fun i => v i.succ) fun i => h i.succ)]
    exact congrArg PMF.pure (Fin.cons_self_tail v)

/-- The root to which a leaf and its path lead, for a fixed function of nodes. -/
def rootOf {δ : Type} (N : δ → δ → δ) : ℕ → ℕ → δ → List δ → Option δ
  | 0, p, x, s => if p = 0 ∧ s = [] then some x else none
  | _ + 1, _, _, [] => none
  | d + 1, p, x, y :: s =>
    (rootOf N d (if p < 2 ^ d then p else p - 2 ^ d) x s).map fun z => if p < 2 ^ d then N z y else N y z

theorem fixed_climb (g : (z : Ora₃ Γ) → z.Ans) (d p : ℕ) (x : Seed) (s : List Seed) :
    fixed g (HashTree.climb (fun l r => ora₃ (.node l r)) d p x s) = PMF.pure (rootOf (fun l r => g (.node l r)) d p x s) := by
  induction d generalizing p s with
  | zero => rfl
  | succ d ih =>
    cases s with
    | nil => rfl
    | cons y s =>
      unfold HashTree.climb rootOf
      rw [fixed_bind g _ _ _ (ih _ _)]
      cases rootOf (fun l r => g (.node l r)) d (if p < 2 ^ d then p else p - 2 ^ d) x s with
      | none => rfl
      | some z => by_cases c : p < 2 ^ d <;> simp only [c, if_true, if_false] <;> rfl

/-- A path grows at its lower end. -/
theorem rootOf_below {δ : Type} (N : δ → δ → δ) (d p : ℕ) (x s z : δ) (path : List δ) (hp : p < 2 ^ (d + 1))
    (h : rootOf N d (p / 2) (if p % 2 = 0 then N x s else N s x) path = some z) : rootOf N (d + 1) p x (path ++ [s]) = some z := by
  induction d generalizing p path z with
  | zero =>
    unfold rootOf at h
    split at h
    · rename_i c
      obtain ⟨-, rfl⟩ := c
      obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
      all_goals simpa [rootOf] using h
    · cases h
  | succ d ih =>
    cases path with
    | nil => cases h
    | cons y t =>
      have e1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have e2 : 2 ^ (d + 1 + 1) = 4 * 2 ^ d := by ring
      rw [rootOf, Option.map_eq_some_iff] at h
      obtain ⟨u, h1, h2⟩ := h
      rw [List.cons_append, rootOf]
      by_cases c : p < 2 ^ (d + 1)
      · have c' : p / 2 < 2 ^ d := by omega
        rw [if_pos c'] at h1 h2
        simp only [if_pos c]
        rw [ih p u t c h1, Option.map_some, h2]
      · have c' : ¬ p / 2 < 2 ^ d := by omega
        rw [if_neg c'] at h1 h2
        simp only [if_neg c]
        rw [ih (p - 2 ^ (d + 1)) u t (by omega) (by
          rw [show (p - 2 ^ (d + 1)) / 2 = p / 2 - 2 ^ d by omega, show (p - 2 ^ (d + 1)) % 2 = p % 2 by omega]
          exact h1), Option.map_some, h2]

/-- One level, at rising places: the places above rise, and the parent of each known node and its sibling is known above. -/
theorem climb_parent (node : Bytes → Bytes → Bytes) (l : List (ℕ × Bytes)) (ns : List Bytes)
    (h0 : (l.map Prod.fst).Pairwise (· < ·)) (r : List (ℕ × Bytes) × List Bytes) (h : climb node l ns = some r) :
    (r.1.map Prod.fst).Pairwise (· < ·) ∧ (∀ z ∈ r.1, ∃ y ∈ l, z.1 = y.1 / 2) ∧ ∀ y ∈ l,
      (y.1 / 2, if y.1 % 2 = 0 then node y.2 (((beside l ns).lookup y.1).getD []) else node (((beside l ns).lookup y.1).getD []) y.2)
        ∈ r.1 := by
  fun_induction climb node l ns generalizing r with
  | case1 ns => cases h; simp
  | case2 i d => cases h
  | case3 i d s ns => cases h; simp [beside]
  | case4 i d j d' rest ns c ih =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at h0
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h0
    obtain ⟨k1, k2, k3⟩ := ih a4 u hu
    refine ⟨List.pairwise_cons.2 ⟨fun x hx => ?_, k1⟩, fun z hz => ?_, fun y hy => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy, e⟩ := k2 z hz
      have := a3 y hy
      dsimp only
      omega
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨_, .head _, rfl⟩
      · obtain ⟨y, hy, e⟩ := k2 z hz
        exact ⟨y, .tail _ (.tail _ hy), e⟩
    · rw [beside, if_pos c]
      rcases List.mem_cons.1 hy with rfl | hy
      · simp [c.1]
      rcases List.mem_cons.1 hy with rfl | hy
      · have n1 : (j == i) = false := by simp; omega
        have n2 : ¬ j % 2 = 0 := by omega
        have n3 : j / 2 = i / 2 := by omega
        simp [List.lookup_cons, n1, n2, n3]
      · have n1 : (y.1 == i) = false := by have := a2 y hy; simp; omega
        have n2 : (y.1 == j) = false := by have := a3 y hy; simp; omega
        simp only [List.lookup_cons, n1, n2]
        exact .tail _ (k3 y hy)
  | case5 i d j d' rest c => cases h
  | case6 i d j d' rest c s ns ih =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.map_cons, List.pairwise_cons] at h0
    obtain ⟨a1, a2⟩ := h0
    obtain ⟨k1, k2, k3⟩ := ih a2 u hu
    have lt : ∀ y ∈ (j, d') :: rest, i < y.1 := fun y hy => a1 _ (List.mem_map_of_mem hy)
    refine ⟨List.pairwise_cons.2 ⟨fun x hx => ?_, k1⟩, fun z hz => ?_, fun y hy => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy, e⟩ := k2 z hz
      have b1 := lt _ (.head _)
      have b2 : j ≤ y.1 := by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_rfl
        · exact ((List.pairwise_cons.1 a2).1 _ (List.mem_map_of_mem hy)).le
      dsimp only at b1 ⊢
      omega
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨_, .head _, rfl⟩
      · obtain ⟨y, hy, e⟩ := k2 z hz
        exact ⟨y, .tail _ hy, e⟩
    · rw [beside, if_neg c]
      rcases List.mem_cons.1 hy with rfl | hy
      · simp
      · have n1 : (y.1 == i) = false := by have := lt y hy; simp; omega
        simp only [List.lookup_cons, n1, List.tail_cons]
        exact .tail _ (k3 y hy)

theorem paths_up (N : Seed → Seed → Seed) (root : Bytes) (turns : List ℕ) (s : List (ℕ × Bytes) × List Bytes)
    (h0 : (s.1.map Prod.fst).Pairwise (· < ·))
    (h : turns.foldlM (fun s _ => climb (fun l r => List.ofFn (N (fix 48 l) (fix 48 r))) s.1 s.2) s = some ([(0, root)], [])) :
    ∀ y ∈ s.1, y.1 < 2 ^ turns.length → rootOf N turns.length y.1 (fix 48 y.2)
      ((pathOf (fun l r => List.ofFn (N (fix 48 l) (fix 48 r))) turns.length s y.1).map (fix 48)) = some (fix 48 root) := by
  induction turns generalizing s with
  | nil =>
    cases h
    intro y hy _
    obtain rfl := List.mem_singleton.1 hy
    rfl
  | cons a turns ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k1, -, k3⟩ := climb_parent _ _ _ h0 u hu
    intro y hy lt
    rw [List.length_cons] at lt ⊢
    have e := ih u k1 h _ (k3 y hy) (by rw [pow_succ] at lt; dsimp only; omega)
    rw [pathOf, hu, Option.getD_some, List.map_append, List.map_singleton]
    refine rootOf_below N _ _ _ _ _ _ lt ?_
    rw [← e, apply_ite (fix 48), fix_ofFn, fix_ofFn]

/-- Shared nodes that lead to the root give the path of each leaf. -/
theorem pathOf_climbs (g : (z : Ora₃ Γ) → z.Ans) (leaves : List (ℕ × Bytes)) (nodes : List Bytes) (root : Bytes)
    (h0 : (leaves.map Prod.fst).Pairwise (· < ·)) (h1 : ∀ y ∈ leaves, y.1 < 2 ^ 13)
    (h : LeadsTo (fun l r => List.ofFn (g (.node (fix 48 l) (fix 48 r)))) leaves nodes root) :
    ∀ y ∈ leaves, Common.fixed g (HashTree.climb (fun l r => ora₃ (.node l r)) 13 y.1 (fix 48 y.2)
      ((pathOf (fun l r => List.ofFn (g (.node (fix 48 l) (fix 48 r)))) 13 (leaves, nodes) y.1).map (fix 48))) =
      PMF.pure (some (fix 48 root)) := fun y hy => by
  have := paths_up (fun l r => g (.node l r)) root (List.range 13) (leaves, nodes) h0 h y hy
  rw [List.length_range] at this
  rw [fixed_climb, this (h1 y hy)]

theorem climb_congr (node node' : Bytes → Bytes → Bytes) (hl : ∀ l r, (node l r).length = 48)
    (e : ∀ l r, l.length = 48 → r.length = 48 → node l r = node' l r) (l : List (ℕ × Bytes)) (ns : List Bytes)
    (h1 : ∀ y ∈ l, y.2.length = 48) (h2 : ∀ d ∈ ns, d.length = 48) (r : List (ℕ × Bytes) × List Bytes) (h : climb node l ns = some r) :
    climb node' l ns = some r ∧ (∀ y ∈ r.1, y.2.length = 48) ∧ ∀ d ∈ r.2, d.length = 48 := by
  have join : ∀ (i : ℕ) (d s : Bytes), (if i % 2 = 0 then node d s else node s d).length = 48 := fun i d s => by
    split <;> exact hl _ _
  fun_induction climb node l ns generalizing r with
  | case1 ns => cases h; exact ⟨rfl, by simp, h2⟩
  | case2 i d => cases h
  | case3 i d s ns =>
    cases h
    have a := h1 _ (.head _)
    have b := h2 _ (.head _)
    exact ⟨by rw [climb, e d s a b, e s d b a], by simpa using join i d s, fun x hx => h2 x (.tail _ hx)⟩
  | case4 i d j d' rest ns c ih =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨k1, k2, k3⟩ := ih (fun y hy => h1 y (.tail _ (.tail _ hy))) h2 u hu
    refine ⟨?_, List.forall_mem_cons.2 ⟨hl _ _, k2⟩, k3⟩
    rw [climb.eq_def]
    simp only [if_pos c, k1, Option.map_some, e d d' (h1 _ (.head _)) (h1 _ (.tail _ (.head _)))]
  | case5 i d j d' rest c => cases h
  | case6 i d j d' rest c s ns ih =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨k1, k2, k3⟩ := ih (fun y hy => h1 y (.tail _ hy)) (fun x hx => h2 x (.tail _ hx)) u hu
    have a := h1 _ (.head _)
    have b := h2 _ (.head _)
    refine ⟨?_, List.forall_mem_cons.2 ⟨join i d s, k2⟩, k3⟩
    rw [climb.eq_def]
    simp only [if_neg c, k1, Option.map_some, e d s a b, e s d b a]
/-- Two hashes of nodes that agree on digests of 48 bytes lead to the same roots. -/
theorem leadsTo_congr (node node' : Bytes → Bytes → Bytes) (hl : ∀ l r, (node l r).length = 48)
    (e : ∀ l r, l.length = 48 → r.length = 48 → node l r = node' l r) (leaves : List (ℕ × Bytes)) (nodes : List Bytes) (root : Bytes)
    (h1 : ∀ y ∈ leaves, y.2.length = 48) (h2 : ∀ d ∈ nodes, d.length = 48) (h : LeadsTo node leaves nodes root) :
    LeadsTo node' leaves nodes root := by
  unfold LeadsTo at h ⊢
  generalize List.range 13 = turns at h ⊢
  induction turns generalizing leaves nodes with
  | nil => exact h
  | cons a turns ih =>
    rw [List.foldlM_cons] at h ⊢
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k1, k2, k3⟩ := climb_congr node node' hl e _ _ h1 h2 u hu
    exact Option.bind_eq_some_iff.2 ⟨u, k1, ih u.1 u.2 k2 k3 h⟩

end Refine.Glaze.Argument
