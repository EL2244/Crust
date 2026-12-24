import LedgerRules.TwoLaneStamp
import TowerBytes.BoundedTop
/-! The bounded top, stated directly: what a compact proof owes (HasB, unfolded). The check is stamp / topClosed on stmU. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
/-- the table, filled to m entries with its first -/
def fillT (m : ℕ) (t : List W4) : List W4 := t ++ (replicate (m - t.length) (t.take 1)).flatten
theorem fillT_mem {m t c a} (z : 0 < c) (h : a ∈ (fillT m t).take c) : a ∈ t.take c := by
  rw [fillT, take_append] at h
  exact (mem_append.1 h).elim id fun h => have ⟨_, x, y⟩ := mem_flatten.1 (mem_of_mem_take h); take_subset_take_left _ z ((mem_replicate.1 x).2 ▸ y)
/-- cells with a count of anchors each; bounds and mark follow the table, filled to m = 2^la -/
def stmM (m : ℕ) (q : List ((W4 × W4 × W4) × ℕ) × List W4) : StmTop W4 := ⟨q.1.map (·.1), fillT m q.2 ++ (packU (q.1.map (·.2 - 1)) ++ [TL.mark]).map decW⟩
def stmU := stmM 8192
theorem two_at {α β} {f g : α → β} : ∀ {l : List α} {c}, c ∈ l → ∃ j, l[j]? = some c ∧ (l.flatMap fun c => [f c, g c])[2 * j]? = some (f c) ∧ (l.flatMap fun c => [f c, g c])[2 * j + 1]? = some (g c)
  | _, _, .head _ => ⟨0, rfl, rfl, rfl⟩
  | _, _, .tail _ m => have ⟨j, a⟩ := two_at m; ⟨j + 1, a⟩
theorem hasM {J : Im} {I : Inst} {e q M} {x : ℕ × ByteArray} (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (t : J.h = pq (I.cv DomainTagNumber.it)) (p : J.top x.1 = true) (z : ∀ c ∈ q.1, 0 < c.2) (o : J.claim e (ob J (stmM M q) x)) :
    ∀ c ∈ q.1, ln e false (encW c.1.2.2) ∧ ∃ a ∈ q.2.take c.2, ln e true (encW (I.o.H DomainTagNumber.it [c.1.1, a])) := fun c m => by
  have w : ob J (stmM M q) x = (x.1, (tailU ((fillT M q.2).map encW) (q.1.map (·.2 - 1))).length, (q.1.flatMap fun c => [encW c.1.1, encW c.1.2.2]) ++ tailU ((fillT M q.2).map encW) (q.1.map (·.2 - 1)), x.2) := by
    simp only [ob, p, if_true, stmM, StmTop.list, tailU, map_append, length_append, length_map, map_map, flatMap_map, map_flatMap, map_cons, map_nil, length_cons, show encW ∘ decW = id from rfl, map_id]; rfl
  obtain ⟨j, u, a, b⟩ := two_at (f := fun c : (W4 × W4 × W4) × ℕ => encW c.1.1) (g := fun c => encW c.1.2.2) m
  rw [w] at o
  obtain ⟨_, i, y, h, v⟩ := Im.claim_bound o p (by simp [length_flatMap, mul_comm]) a
  rw [show (q.1.map (·.2 - 1)).getD j 0 + 1 = c.2 by have := z c m; simp [u]; omega, ← map_take] at i
  obtain ⟨A, k, rfl⟩ := mem_map.1 i
  have l := (List.getElem?_eq_some_iff.1 b).1
  exact ⟨by simpa [ln] using o (2 * j + 1) (by simpa only [length_append, Nat.add_sub_cancel] using l) _ ((getElem?_append_left l).trans b), A, fillT_mem (z c m) k, hsh_it n (t ▸ h) ▸ v⟩
theorem hasU {J : Im} {I : Inst} {e q} {x : ℕ × ByteArray} (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (t : J.h = pq (I.cv DomainTagNumber.it)) (p : J.top x.1 = true) (z : ∀ c ∈ q.1, 0 < c.2) (o : J.claim e (ob J (stmU q) x)) :
    ∀ c ∈ q.1, ln e false (encW c.1.2.2) ∧ ∃ a ∈ q.2.take c.2, ln e true (encW (I.o.H DomainTagNumber.it [c.1.1, a])) := hasM n t p z o
#print axioms hasU
end CompiledCircuits
