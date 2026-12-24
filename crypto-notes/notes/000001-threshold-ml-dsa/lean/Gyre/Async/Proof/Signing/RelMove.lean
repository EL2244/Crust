import Gyre.Async.Proof.Signing.ActsDeal
import Gyre.Async.Proof.Signing.Run
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {σ σ' σf : State ℕ (V L)}

def startOf : Fact ℕ (V L) → Option (Sid ℕ (V L) × ℕ) := fun | .used s (.w r) .. => some (s, r) | _ => none
theorem tried_eq (σ : State ℕ (V L)) : tried σ = (σ.procs.flatMap (·.mem.filterMap startOf)).dedup := rfl
theorem startOf_some {y : Fact ℕ (V L)} {s r} (h : startOf y = some (s, r)) : ∃ run pub, y = .used s (.w r) run pub := by
  cases y with
  | used s' st run pub =>
    cases st <;> cases h
    exact ⟨run, pub, rfl⟩
  | _ => cases h
theorem mem_tried {s r} : (s, r) ∈ tried σ ↔ ∃ run pub, σ.Had (.used s (.w r) run pub) := by
  rw [tried_eq, List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
    obtain ⟨run, pub, rfl⟩ := startOf_some e
    exact ⟨run, pub, x, hx, hy⟩
  · rintro ⟨run, pub, x, hx, hy⟩
    exact ⟨x, hx, List.mem_filterMap.2 ⟨_, hy, rfl⟩⟩
theorem tried_nodup (σ : State ℕ (V L)) : (tried σ).Nodup := List.nodup_dedup _
theorem tried_same (h : ∀ y, y ∈ tried σ' ↔ y ∈ tried σ) : (tried σ').length = (tried σ).length :=
  ((List.perm_ext_iff_of_nodup (tried_nodup σ') (tried_nodup σ)).2 h).length_eq
theorem tried_new {z} (hz : z ∉ tried σ) (h : ∀ y, y ∈ tried σ' ↔ y = z ∨ y ∈ tried σ) :
    (tried σ').length = (tried σ).length + 1 :=
  ((List.perm_ext_iff_of_nodup (tried_nodup σ') (List.nodup_cons.2 ⟨hz, tried_nodup σ⟩)).2
    fun y => (h y).trans List.mem_cons.symm).length_eq

theorem resolve_some {τ : Place (V L) → V L} {o} {a b : Act ℕ (V L)} (h : resolve τ o σ a = some b) :
    (∀ pid y, b = .loc pid y → Both.Runs y) ∧ (b = a ∨ ∃ pid s ks ks' N,
      a = .loc pid (.deal (.deal s 1 ks N)) ∧ b = .loc pid (.deal (.deal s 1 ks' N))) := by
  unfold resolve at h
  split at h
  · split at h <;> cases h
    exact ⟨fun _ _ e => (nomatch e), .inl rfl⟩
  · split at h
    · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
      subst_vars
      exact ⟨fun _ _ e => by cases e; rfl, .inr ⟨_, _, _, _, _, rfl, rfl⟩⟩
    · cases h
  · cases h
    exact ⟨fun _ _ e => by cases e; trivial, .inl rfl⟩
  · cases h
  · cases h
  · cases h
    rename_i h1 h2 h3 h4 h5
    refine ⟨fun pid y e => ?_, .inl rfl⟩
    subst e
    cases y with
    | deal d => cases d <;> first | trivial | exact (h2 _ _ _ _ _ rfl).elim
    | arith d => cases d <;> first | trivial | exact (h5 _ _ _ _ rfl).elim
    | out d => exact (h4 _ _ rfl).elim
    | _ => trivial

def flagsOf : Local ℕ (V L) → Faults | .join _ => .only .joinAnyShare | _ => .none
theorem step_loc_eq (c : Ctx Fq (V L) ℕ) (pid : ℕ) (b : Local ℕ (V L)) (σ : State ℕ (V L)) : c.step .none (.loc pid b) σ =
    (σ.running pid).bind fun x => (c.act .none (c.auth σ) x b).map (σ.add pid x) := rfl

end Gyre.Async.Base
