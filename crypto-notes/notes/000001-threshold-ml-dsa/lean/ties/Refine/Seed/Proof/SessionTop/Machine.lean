import Refine.Seed.Proof.SessionTop.Machine.Code

/-! # SessionTop: CodeIsMachine -/

noncomputable section
namespace Refine.Seed.SessionTop.Proof

open Aeneas Aeneas.Std varve Classical Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open Refine.Seed.Session.Proof
attribute [local irreducible] rising ofBlock toBlock List.ofFn lastingRing vec

namespace Machine
variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} {y : CDraws st G}

open _root_.Seed.Session.Real in
theorem step_mem (σ : State (secured y.1.1) Dig) (k : Call (frame st G) Dig) (h : ¬ KCall.Bare (.game k)) :
    (step (y.1.2.to _) σ _root_.Seed.Session.Frame.Safe (k.to _)).mem = σ.mem := by
  cases k <;> first | rfl | exact absurd trivial h | skip
  rename_i x
  cases x <;> rfl

/-- A call that is no round leaves the members as they are. -/
theorem step_other (W : World y) (c : CCall st G) (h : ∀ π b, c ≠ .round π b) :
    (W.step c).ghost.σ.mem = W.ghost.σ.mem ∧ (W.step c).ghost.spent = W.ghost.spent ∧ (W.step c).code = W.code ∧
      (W.ghost.met → (W.step c).ghost.met) := by
  cases c
  · rename_i k
    cases k <;> first | exact ⟨rfl, rfl, rfl, id⟩ | skip
    rename_i k
    unfold World.step moved
    dsimp only
    split_ifs with a
    · exact ⟨rfl, rfl, rfl, id⟩
    · exact ⟨step_mem _ k a, rfl, rfl, id⟩
  · exact absurd rfl (h _ _)
  · unfold World.step moved
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl, rfl, .inl⟩
  all_goals exact ⟨rfl, rfl, rfl, id⟩

variable (ok : Ok st G) (apart : Apart st G (vkOf y))
include ok apart

theorem step_round (W : World y) (π b) (h : ¬ (W.step (.round π b)).ghost.met) : ¬ W.ghost.met ∧ ((∀ ρ, Keeps W ρ) →
    (∀ real, W.reply real (.round π b) = machine W real (.round π b)) ∧ ∀ ρ, Keeps (W.step (.round π b)) ρ) := by
  have spec := fun k nm => round_spec ok apart W b (π := π) k nm
  unfold World.step moved at h
  unfold World.reply machine answer asked Keeps World.step moved Open
  dsimp only at h ⊢
  generalize outcome (keysOf G y.2.1) y.1.2 y.2.2 π W.ghost (Rust.nats b.val) = out at h spec ⊢
  rcases out with _ | ⟨e, s⟩ | ⟨m, p⟩ <;> dsimp only at h spec ⊢
  · exact ⟨h, fun k => ⟨fun _ => if_neg (by simp), by rw [if_neg (by simp)]; exact k⟩⟩
  · refine ⟨fun a => h (.inl a), fun k => ?_⟩
    obtain ⟨o, h1, h2, h3⟩ := spec (k π) fun a => h (.inr a)
    simp only [Bool.false_eq_true, not_false_eq_true, if_true, show run π W b = some o from h1]
    refine ⟨fun _ => congrArg some h2, fun ρ => ⟨(k ρ).1, fun c => ?_⟩⟩
    by_cases a : ρ = π
    · subst a
      rw [Function.update_self]
      refine ⟨nofun, fun r hr => ?_⟩
      cases hr
      exact h3 fun a => c (by rw [if_pos a]; exact Finset.mem_insert_self ..)
    · rw [Function.update_of_ne a]
      refine (k ρ).2 fun d => c ?_
      split_ifs
      · exact Finset.mem_insert_of_mem d
      · exact d
  · refine ⟨fun a => h (.inl a), fun k => ?_⟩
    obtain ⟨g, o, h1, h2, h3⟩ := spec (k π) fun a => h (.inr a)
    simp only [Bool.false_eq_true, not_false_eq_true, if_true, show run π W b = some o from h1]
    refine ⟨fun _ => congrArg some h2, fun ρ => ?_⟩
    by_cases a : ρ = π
    · subst a
      rw [Function.update_self, Function.update_self]
      refine ⟨g, fun _ => ⟨nofun, fun r hr => ?_⟩⟩
      cases hr
      exact h3
    · rw [Function.update_of_ne a, Function.update_of_ne a]
      exact k ρ

theorem keeps (cs) : ¬ (worldOf y cs).ghost.met → ∀ ρ, Keeps (worldOf y cs) ρ := by
  induction cs with
  | nil => exact fun _ _ => ⟨good_start, fun _ => ⟨fun _ => rfl, fun r h => (Option.not_mem_none r h).elim⟩⟩
  | cons c cs ih =>
    intro h ρ
    by_cases a : ∃ π b, c = .round π b
    · obtain ⟨π, b, rfl⟩ := a
      obtain ⟨h1, h2⟩ := step_round ok apart (worldOf y cs) π b h
      exact (h2 (ih h1)).2 ρ
    · obtain ⟨h1, h2, h3, h4⟩ := step_other (worldOf y cs) c fun π b e => a ⟨π, b, e⟩
      have := ih (mt h4 h) ρ
      show Keeps ((worldOf y cs).step c) ρ
      unfold Keeps at this ⊢
      rwa [h1, h2, h3]

end Machine

open Machine in
theorem code_is_machine : CodeIsMachine := by
  intro Pr _ st G ok y cs apart
  refine ⟨fun real c h => ?_, fun h π hπ r hr => ((keeps ok apart cs h π).2 hπ).2 r hr, fun δ b => ?_⟩
  · cases c <;> first | rfl | skip
    obtain ⟨h1, h2⟩ := step_round ok apart (worldOf y cs) _ _ h
    exact (h2 (keeps ok apart cs h1)).1 real
  · obtain ⟨a, e, h⟩ := ran_of ((@tells (G.ext (testing G y.2.2)) (testing G y.2.2) (setupOf y)
      (ok.2.2.2.2.1 _ (like_testing y)) ok.2.1 (keys_ok ok y)).2.1 (digArr δ) b)
    rw [Refine.Seed.Proof.Games.dig_digArr] at h
    rw [e]
    exact congrArg some (Bool.eq_iff_iff.2 (h.trans decide_eq_true_iff.symm))

end Refine.Seed.SessionTop.Proof
