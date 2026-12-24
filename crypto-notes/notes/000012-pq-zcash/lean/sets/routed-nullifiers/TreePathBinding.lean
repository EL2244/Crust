import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Linarith
/-! Merkle paths bind (Lemma 4): a path that verifies opens the honest leaf, or else contains an input
that collides with the honest tree's input under the same tweak. -/
namespace Path
variable {B N : Type} {a : Nat}

/-- A full tree of arity `a`. One hash `Th` serves leaves and inner nodes, and `enc` packs a node's children.
`Th` is any function of level, index and input; the trees of the text are the case that ignores the index. -/
structure Tree (B N : Type) (a : Nat) where
  Th : Nat → Nat → B → N
  enc : (Fin a → N) → B
  leaf : Nat → B

/-- Honest input block at (level, index). -/
def Tree.blk (T : Tree B N a) : Nat → Nat → B
  | 0, i => T.leaf i
  | l + 1, i => T.enc (fun j => T.Th l (a * i + j) (T.blk l (a * i + j)))
def Tree.node (T : Tree B N a) (l i : Nat) : N := T.Th l i (T.blk l i)

/-- The circuit: at level l with value x at index i, one witness per level. Levels below D check
that x is child i % a and hash; levels from D on pass through. At the end the level must have
reached D, the index must be 0 and the value the root. -/
def ver (T : Tree B N a) (ha : 0 < a) (D : Nat) (root : N) :
    Nat → Nat → N → List (Fin a → N) → Prop
  | l, i, x, [] => D ≤ l ∧ i = 0 ∧ x = root
  | l, i, x, c :: r =>
      if l < D then c ⟨i % a, Nat.mod_lt _ ha⟩ = x ∧
        ver T ha D root (l + 1) (i / a) (T.Th (l + 1) (i / a) (T.enc c)) r
      else ver T ha D root (l + 1) i x r

def SecondPre (T : Tree B N a) (l i : Nat) (m : B) : Prop := m ≠ T.blk l i ∧ T.Th l i m = T.node l i

theorem pass (T : Tree B N a) (ha D root) : ∀ r l i x, D ≤ l → ver T ha D root l i x r →
    i = 0 ∧ x = root
  | [], _, _, _, _, h => h.2
  | _ :: r, l, i, x, hl, h => by
      simp only [ver, if_neg (Nat.not_lt.2 hl)] at h
      exact pass T ha D root r _ i x (by omega) h

theorem climb (T : Tree B N a) (ha D) (hi : Function.Injective T.enc) :
    ∀ r l i x, l ≤ D → ver T ha D (T.node D 0) l i x r →
    i < a ^ (D - l) ∧ (x = T.node l i ∨
      ∃ c ∈ r, ∃ l' i', l < l' ∧ l' ≤ D ∧ i' < a ^ (D - l') ∧ SecondPre T l' i' (T.enc c))
  | [], l, i, x, hl, h => by
      obtain ⟨h1, rfl, rfl⟩ := h
      obtain rfl : l = D := by omega
      exact ⟨by simp, Or.inl rfl⟩
  | c :: r, l, i, x, hl, h => by
      by_cases hd : l < D
      · simp only [ver, if_pos hd] at h
        obtain ⟨hb, ih⟩ := climb T ha D hi r _ _ _ hd h.2
        refine ⟨?_, ?_⟩
        · have e : D - l = D - (l + 1) + 1 := by omega
          rw [e, pow_succ]; exact (Nat.div_lt_iff_lt_mul ha).1 hb
        · rcases ih with e | ⟨c', hc, l', i', h1, h2⟩
          · by_cases hm : T.enc c = T.blk (l + 1) (i / a)
            · left
              have := congrFun (hi hm) ⟨i % a, Nat.mod_lt _ ha⟩
              rw [h.1] at this
              simpa only [Nat.div_add_mod, Tree.node] using this
            · exact Or.inr ⟨c, List.mem_cons_self, l + 1, i / a, by omega, hd, hb, hm, e⟩
          · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc, l', i', by omega, h2⟩
      · obtain rfl : l = D := by omega
        obtain ⟨rfl, rfl⟩ := pass T ha l _ _ _ _ _ le_rfl h
        exact ⟨by simp, Or.inl rfl⟩

/-- Main statement: the index is in range, and the opened block is the honest leaf block or else the opened block or one of the witness blocks is a second preimage at a position of the honest tree. -/
theorem false_path (T : Tree B N a) (ha D) (hi : Function.Injective T.enc) (i m r)
    (h : ver T ha D (T.node D 0) 0 i (T.Th 0 i m) r) :
    i < a ^ D ∧ (m = T.leaf i ∨
      ∃ l' i' m', l' ≤ D ∧ i' < a ^ (D - l') ∧ m' ∈ m :: r.map T.enc ∧ SecondPre T l' i' m') := by
  obtain ⟨hb, hc⟩ := climb T ha D hi r 0 i _ (Nat.zero_le _) h
  refine ⟨hb, ?_⟩
  rcases hc with e | ⟨c, hc, l', i', -, h2, h3, h4⟩
  · by_cases hm : m = T.leaf i
    · exact Or.inl hm
    · exact Or.inr ⟨0, i, m, Nat.zero_le _, hb, List.mem_cons_self, hm, e⟩
  · exact Or.inr ⟨l', i', _, h2, h3, List.mem_cons_of_mem _ (List.mem_map_of_mem hc), h4⟩

/-- Honest witness: n levels starting at (l, i). -/
def wit (T : Tree B N a) : Nat → Nat → Nat → List (Fin a → N)
  | 0, _, _ => []
  | n + 1, l, i => (fun j => T.node l (a * (i / a) + j)) :: wit T n (l + 1) (i / a)

theorem pass' (T : Tree B N a) (ha D root) : ∀ r l, D ≤ l → ver T ha D root l 0 root r
  | [], _, hl => ⟨hl, rfl, rfl⟩
  | _ :: r, l, hl => by
      simp only [ver, if_neg (Nat.not_lt.2 hl)]; exact pass' T ha D root r _ (by omega)

theorem complete (T : Tree B N a) (ha D) : ∀ n l i, l ≤ D → D ≤ l + n → i < a ^ (D - l) →
    ver T ha D (T.node D 0) l i (T.node l i) (wit T n l i)
  | n, l, i, h1, h2, h3 => by
    by_cases hd : l < D
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [wit, ver, if_pos hd, Nat.div_add_mod, true_and]
      have e : D - l = D - (l + 1) + 1 := by omega
      rw [e, pow_succ] at h3
      exact complete T ha D n (l + 1) (i / a) hd (by omega) ((Nat.div_lt_iff_lt_mul ha).2 h3)
    · obtain rfl : l = D := by omega
      obtain rfl : i = 0 := by simpa using h3
      exact pass' T ha l _ _ _ le_rfl
#print axioms false_path
#print axioms complete
end Path
