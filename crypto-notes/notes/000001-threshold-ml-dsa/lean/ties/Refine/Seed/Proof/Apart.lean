import Refine.Seed.Statement.Apart
import Refine.Seed.Proof.Hash

namespace Refine.Seed.Apart

open Aeneas Aeneas.Std Refine.Seed.Hash
open Refine.Mldsa (cshakeHead)

theorem name_mem (c : Call) : keysLabel c.name ∈ labels.drop 19 := by cases c <;> simp only [Call.name] <;> decide
theorem head_inj {l l' : Common.Bytes} {x y} (h : l ∈ labels) (h' : l' ∈ labels)
    (e : cshakeHead [] l ++ x = cshakeHead [] l' ++ y) : l = l' ∧ x = y := by
  obtain ⟨a, b⟩ := List.append_inj e ((separate.2.1 l h).trans (separate.2.1 l' h').symm)
  exact ⟨List.inj_on_of_nodup_map separate.1 h h' a, b⟩
theorem gives (c : Call) (h : c.Fits) : c.Gives (HK c.name c.input) := by
  cases c
  exacts [t_batch .., t_go .., t_read _, t_kleaf .., t_kroot .., t_shown .., t_tag _ _ _ _ _ _ h.2, t_mask .., t_reject ..]
theorem view_inj {a a' : B48} {u u' : Usize} {x x'} (h : u.val < 2 ^ 32) (h' : u'.val < 2 ^ 32)
    (e : viewIn a u x = viewIn a' u' x') : a = a' ∧ u = u' ∧ x = x' := by
  simpa using separate.2.2.2.2.2.2.2.2.2.2.2.1 (x₁ := (a, u, x)) (x₂ := (a', u', x')) h h' e
theorem injective : Set.InjOn Call.absorbed {c | c.Fits} := fun c h c' h' e => by
  obtain ⟨n, i⟩ := head_inj (List.mem_of_mem_drop (name_mem c)) (List.mem_of_mem_drop (name_mem c')) e
  cases c <;> cases c' <;> simp only [Call.name] at n <;> (try exact absurd n (by decide)) <;>
    simp only [Call.input] at i
  · simpa using separate.2.2.2.2.2.2.2.2.2.2.1 (x₁ := (_, _, _)) (x₂ := (_, _, _)) h h' i
  · obtain ⟨rfl, b⟩ := (arr_app ..).1 i; rw [sl_inj b]
  · rw [sl_inj i]
  · obtain ⟨rfl, rfl, b⟩ := view_inj h h' i; rw [sl_inj b]
  · simpa using separate.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a₁ := (_, _, _)) (a₂ := (_, _, _)) i
  · obtain ⟨rfl, b⟩ := (arr_app ..).1 i; rw [arr_inj b]
  · simpa using separate.2.2.2.2.2.2.2.2.2.2.2.2.1 (x₁ := (_, _, _, _, _, _)) (x₂ := (_, _, _, _, _, _)) h h' i
  · obtain ⟨rfl, b⟩ := (arr_app ..).1 i; rw [sl_inj b]
  · obtain ⟨rfl, rfl, b⟩ := view_inj h h' i; rw [sl_inj b]
theorem claim : Claim := ⟨gives, injective, fun l hl x c e => by
  obtain ⟨rfl, -⟩ := head_inj (List.mem_of_mem_take hl) (List.mem_of_mem_drop (name_mem c)) e
  exact List.disjoint_take_drop (List.Nodup.of_map _ separate.1) le_rfl hl (name_mem c)⟩

end Refine.Seed.Apart
