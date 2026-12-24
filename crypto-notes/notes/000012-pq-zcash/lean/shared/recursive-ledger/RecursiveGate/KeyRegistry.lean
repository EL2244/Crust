import RecursiveGate.InterfaceRegistry
import RecursiveGate.Shape
/-! The registry of a key: block file, rows and circuit files as hashed, shapes read off the hashed words. -/
namespace RecursiveGate
open RecursiveVerifier RecursiveVerifier.ProductDecider LedgerRules.BackendDecider LedgerRules.ChainCircuits
def memo {α β} [DecidableEq α] (t : List (α × β)) (f : α → β) (a : α) : β := match t.find? (·.1 = a) with | some y => y.2 | none => f a
theorem memo_eq {α β} [DecidableEq α] (l : List α) (f : α → β) : memo (l.map fun a => (a, f a)) f = f := funext fun a => by
  unfold memo; split; swap; rfl
  next y e => obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e); exact congrArg f (by simpa using List.find?_some e)
variable (key : W4) (k : ByteArray) (S : Array Sp) (kids : ℕ → List (List ℕ))
def rgOf : Rg := Rg.of key k S kids shOf
/-- The test of R.Ok; the hashed constants are those of the wide verifier -/
def okR : Bool := let l := (S.toList.map (·.e)).eraseDups; let t := l.map fun a => (a, shOf a); let u := l.map fun a => (a, shB a)
  okB key k S kids (memo t shOf) (memo u shB) && (cst k).toList.map (·.toBitVec) = Rn 4 rvK ++ Rn 4 thK
variable {key k S kids} {s : Sp} (h : okR key k S kids = true)
local notation "R" => rgOf key k S kids
include h
theorem okR_b : okB key k S kids shOf shB = true := by simpa only [memo_eq] using (Bool.and_eq_true_iff.1 h).1
theorem okR_ok : (R).Ok := okB_ok (okR_b h) fun _ t => (shB_ok t).2.1
theorem okR_sz {i} (m : i ∈ (R).ids) : Sz ((R).sh i) := by obtain ⟨s, n, rfl⟩ := ids_mem.1 m; have a := (okB_id (okR_b h) n).1; exact (show (R).sh s.id = _ from a.2.1) ▸ (shB_ok a.2.2.2.2.2).2.2
/-- what the check of a narrow object needs -/
theorem okR_root (m : s ∈ S) (n : s.wide = false) : s.id ∈ (R).ids ∧ ((R).C s.id = s.b ∧ (R).ib s.id = s.ib ∧ (R).nb s.id = dimB S s.ib) ∧ (∀ j < 2 ^ s.ib, ∃ zb nb, nb ≤ dimB S s.ib ∧ cOkF (files S j) zb nb = true) ∧
    ∃ N, (R).sh s.id = .inl N ∧ NodeText.Fit N ∧ NodeText.sp N (s.e[6]! / 2 ^ 32) = spOf s.e ∧ cOkF (files S s.id) N.zb N.nb = true := by
  obtain ⟨a, b, -⟩ := okB_id (okR_b h) m; have i := ids_mem (key := key) (k := k) (kids := kids) (sh := shOf).2 ⟨s, m, rfl⟩; have z := okR_sz h i; have e := (shOf_s s.e).2.1; have c := b.1
  refine ⟨i, ⟨a.1, a.2.2.1, a.2.2.2.1⟩, files_ok (okB_sp (okR_b h)).1 _, ?_⟩
  obtain ⟨N, u⟩ := Sum.isLeft_iff.1 (Sum.not_isRight.1 (by rw [a.2.2.2.2.1, n]; nofun) : ((Rg.of key k S kids shOf).sh s.id).isLeft = true)
  rw [← a.2.1, u] at e; rw [Rg.s, u] at c; exact ⟨N, u, by rw [rgOf, u] at z; exact z, e, c⟩
#print axioms okR_ok
#print axioms okR_root
end RecursiveGate
