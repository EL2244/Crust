import Gyre.Async.Proof.Model.BasicGroup
import Gyre.Async.Statement.Game.Calls
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {σ σ' : State ℕ (V L)}

theorem resolve_loc {τ : Place (V L) → V L} {o : Out ℕ (V L)} {b : Act ℕ (V L)} {pid : ℕ} {bl : Local ℕ (V L)}
    (h : resolve τ o σ b = some (.loc pid bl)) :
    (∀ s st salts, bl ≠ .arith (.mulSend s st salts)) ∧ (∀ s j, bl ≠ .out (.give s j)) ∧
      ∀ s b0 ks N, bl = .deal (.deal s b0 ks N) → b0 = 1 ∧
        ∃ y, (σ.running pid).bind (·.joinedAt s) = some y ∧ ks = keys τ s 1 y.1 := by
  unfold resolve at h
  split at h
  · split_ifs at h
    cases h
  · split_ifs at h with hb
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    refine ⟨nofun, nofun, fun s b0 ks N e => ?_⟩
    cases e
    exact ⟨hb, y, hy, by rw [hb]⟩
  · cases h
    exact ⟨nofun, nofun, nofun⟩
  · cases h
  · cases h
  · rename_i h1 h2 h3 h4 h5
    cases h
    exact ⟨fun s st salts e => h5 _ _ _ _ (by rw [e]), fun s j e => h4 _ _ (by rw [e]),
      fun s b0 ks N e => (h2 _ _ _ _ _ (by rw [e])).elim⟩

theorem joinedAt_mem {x : Proc ℕ (V L)} {s : Sid ℕ (V L)} {y} (h : x.joinedAt s = some y) : .joined s y.1 y.2 ∈ x.mem := by
  obtain ⟨z, hz, e⟩ := List.exists_of_findSome?_eq_some h
  split at e
  · split_ifs at e with hs
    cases e
    exact hs ▸ hz
  · cases e

section General
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {x : Proc P A} {r : Res P A}
theorem origin {σ σ' : State P A} {b : Act P A} (hs : c.step .none b σ = some σ') {i x' y} (hi : σ'.procs[i]? = some x')
    (hy : y ∈ x'.mem) (hk : Basic.factKind y ≠ 7 ∧ Basic.factKind y ≠ 19 ∧ Basic.factKind y < 200) :
    (∃ x, σ.procs[i]? = some x ∧ y ∈ x.mem) ∨ (∃ t, b = .approve i t ∧ y = .ok t) ∨
      ∃ x bl r, σ.running i = some x ∧ b = .loc i bl ∧ c.act .none (c.auth σ) x bl = some r ∧ y ∈ r.facts := by
  rcases Basic.mem_origin hs hi hy with h | ⟨x, fs, hx, hA, hm⟩
  · exact Or.inl h
  · cases b with
    | approve p t =>
      obtain ⟨rfl, -, rfl⟩ := hA
      exact Or.inr (Or.inl ⟨t, rfl, List.mem_singleton.1 hm⟩)
    | loc p bl =>
      obtain ⟨rfl, r, hr, rfl⟩ := hA
      exact Or.inr (Or.inr ⟨x, bl, r, hx, rfl, hr, hm⟩)
    | arrive p idx =>
      obtain ⟨-, m, -, -, rfl⟩ := hA
      have := Basic.take_kinds _ hm
      omega
    | inject p q m =>
      obtain ⟨-, -, rfl⟩ := hA
      have := Basic.take_kinds _ hm
      omega
    | _ => exact hA.elim
end General

end Gyre.Async.Base
