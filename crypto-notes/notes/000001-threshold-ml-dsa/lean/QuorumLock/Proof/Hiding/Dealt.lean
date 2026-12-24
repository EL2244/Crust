import QuorumLock.Proof.Hiding.Kernel
import QuorumLock.Proof.Hiding.Bound
/-! # Drawing the polynomials when a slot is dealt -/
open Finset
open scoped BigOperators ENNReal Classical
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

theorem Phi_zero (ψ : P.Known) : P.Phi ψ 0 = ψ := by funext k a b; simp [Params.Phi]

variable (H : P.Slot × P.Msg → Fin P.K → P.F) (T : P.Input → P.Salt × P.Payload) (seed : P.Honest → P.Seed)

noncomputable def dealtRun : Alg (DealtQuery P) (Answer P) Bool → State P → ℝ≥0∞
  | .ret b, _ => ind (b = true)
  | .ask (.inr (s, Ψ)) k, st =>
    if st.ψ s = none then Ex (unif {Φ : Polys P // Same Ψ Φ}) fun Φ =>
      dealtRun (k {}) { st with ψ := Function.update st.ψ s (some (asFunctions Φ.1)) }
    else dealtRun (k {}) st
  | .ask (.inl (.deal _ _)) k, st => dealtRun (k {}) st
  | .ask (.inl q) k, st => dealtRun (k (World.step ⟨0, H, T, seed⟩ st q).1) (World.step ⟨0, H, T, seed⟩ st q).2

noncomputable def treeDealt (B : Alg (DealtQuery P) (Answer P) Bool) : ℝ≥0∞ :=
  Ex (unif (P.Slot × P.Msg → Fin P.K → P.F)) fun H => Ex (unif (P.Input → P.Salt × P.Payload)) fun T =>
    Ex (unif (P.Honest → P.Seed)) fun seed => dealtRun H T seed B {}

def undeal : Alg (DealtQuery P) (Answer P) Bool → Alg (Query P) (Answer P) Bool
  | .ret b => .ret b
  | .ask (.inr (s, Ψ)) k => .ask (.deal s (asFunctions Ψ)) fun a => undeal (k a)
  | .ask (.inl (.deal _ _)) k => undeal (k {})
  | .ask (.inl q) k => .ask q fun a => undeal (k a)

noncomputable def owS (st : State P) (φ0 φ : P.Slot → P.Free) : P.Slot → P.Free := fun s => if st.ψ s = none then φ s else φ0 s
def lz (φ0 : P.Slot → P.Free) (st : State P) : State P := { st with ψ := fun s => (st.ψ s).map fun ψ => P.Phi ψ (φ0 s) }

theorem combined_lz (ψ : P.Known) (u : P.Free) (h : Fin P.K → P.F) : P.combined (P.Phi ψ u) 0 h = P.combined ψ u h := by
  funext a b; simp only [Params.combined, Phi_zero]
theorem val_lz (ψ : P.Known) (u : P.Free) (h : Fin P.K → P.F) (i : P.Party) (k : P.Kind) :
    P.val (P.Phi ψ u) 0 h i k = P.val ψ u h i k := by
  rcases k with j | k <;> simp only [Params.val, combined_lz]

theorem step_lz (φ0 φ : P.Slot → P.Free) (st : State P) (q : Query P) (hq : ∀ s ψ, q ≠ .deal s ψ) :
    World.step ⟨0, H, T, seed⟩ (lz φ0 st) q = ((World.step ⟨owS st φ0 φ, H, T, seed⟩ st q).1,
      lz φ0 (World.step ⟨0, H, T, seed⟩ st q).2) ∧
    (World.step ⟨owS st φ0 φ, H, T, seed⟩ st q).2 = (World.step ⟨0, H, T, seed⟩ st q).2 ∧
    (World.step ⟨0, H, T, seed⟩ st q).2.ψ = st.ψ := by
  cases q with
  | deal s ψ => exact absurd rfl (hq s ψ)
  | lock s i g p =>
    cases h1 : st.ψ s <;> cases h2 : st.voted s i <;>
      simp [World.step, lz, h1, h2, owS, World.hashed, World.salt, val_lz, combined_lz]
  | tag s i j =>
    cases h1 : st.ψ s <;> cases h2 : st.voted s i <;>
      simp [World.step, lz, h1, h2, owS, World.hashed, World.salt, val_lz]
  | _ => exact ⟨rfl, rfl, rfl⟩

variable (hn : 3 * P.f + 1 ≤ P.N) (hg : P.g ≤ P.f)
include hn hg

theorem lazy_run : ∀ (B : Alg (DealtQuery P) (Answer P) Bool) (st : State P) (φ0 : P.Slot → P.Free),
    (Ex (unif (P.Slot → P.Free)) fun φ => ind (runWith (World.step ⟨owS st φ0 φ, H, T, seed⟩) (undeal B) st = true)) =
      dealtRun H T seed B (lz φ0 st)
  | .ret b, st, φ0 => by simp [undeal, runWith, dealtRun]
  | .ask (.inr (s, Ψ)) k, st, φ0 => by
    by_cases h : st.ψ s = none
    · have h' : (lz φ0 st).ψ s = none := by simp [lz, h]
      simp only [undeal, runWith, World.step, dealtRun, if_pos h, if_pos h']
      rw [kernel_uniform hn hg Ψ (fun Φ => dealtRun H T seed (k {}) { lz φ0 st with ψ := Function.update (lz φ0 st).ψ s (some Φ) }),
        Ex_ufun_update s]
      refine Ex_congr _ fun u => ?_
      have e1 : ∀ φ, owS st φ0 (Function.update φ s u) =
          owS { st with ψ := Function.update st.ψ s (some (asFunctions Ψ)) } (Function.update φ0 s u) φ := fun φ => by
        funext s'
        by_cases e : s' = s
        · subst e; simp [owS, h]
        · simp [owS, e]
      simp only [e1]
      rw [lazy_run (k {}) _ (Function.update φ0 s u)]
      congr 1
      simp only [lz]
      congr 1
      funext s'
      by_cases e : s' = s
      · subst e; simp
      · simp [e]
    · have h' : ¬ (lz φ0 st).ψ s = none := by simpa [lz] using h
      simp only [undeal, runWith, World.step, dealtRun, if_neg h, if_neg h']
      exact lazy_run (k {}) st φ0
  | .ask (.inl q) k, st, φ0 => by
    by_cases hq : ∀ s ψ, q ≠ .deal s ψ
    · have e1 : undeal (.ask (.inl q) k) = .ask q fun a => undeal (k a) := by
        cases q <;> first | rfl | exact absurd rfl (hq _ _)
      have e2 : ∀ σ, dealtRun H T seed (.ask (.inl q) k) σ =
          dealtRun H T seed (k (World.step ⟨0, H, T, seed⟩ σ q).1) (World.step ⟨0, H, T, seed⟩ σ q).2 := by
        intro σ; cases q <;> first | rfl | exact absurd rfl (hq _ _)
      rw [e1, e2, (step_lz H T seed φ0 φ0 st q hq).1, ← lazy_run]
      refine Ex_congr _ fun φ => ?_
      obtain ⟨a1, a2, a3⟩ := step_lz H T seed φ0 φ st q hq
      have a4 := congrArg Prod.fst ((step_lz H T seed φ0 φ0 st q hq).1.symm.trans a1)
      have a5 : owS (World.step ⟨0, H, T, seed⟩ st q).2 φ0 φ = owS st φ0 φ := by unfold owS; rw [a3]
      simp only [runWith, a2, a5]
      simp only at a4
      rw [a4]
    · push Not at hq
      obtain ⟨s, ψ, rfl⟩ := hq
      exact lazy_run (k {}) st φ0

theorem treeDealt_eq (B : Alg (DealtQuery P) (Answer P) Bool) : treeDealt B = treeReal (undeal B) := by
  unfold treeDealt treeReal
  rw [Ex_comm (unif (P.Slot → P.Free))]
  refine Ex_congr _ fun H => ?_
  rw [Ex_comm (unif (P.Slot → P.Free))]
  refine Ex_congr _ fun T => ?_
  rw [Ex_comm (unif (P.Slot → P.Free))]
  refine Ex_congr _ fun seed => ?_
  exact (lazy_run H T seed hn hg B {} 0).symm

omit hn hg in
theorem undeal_bound (p : Query P → Prop) (hp : ∀ s ψ, ¬ p (.deal s ψ)) :
    ∀ (B : Alg (DealtQuery P) (Answer P) Bool) (Q : ℕ), B.Bound (Sum.elim p fun _ => False) Q → (undeal B).Bound p Q
  | .ret _, _, _ => Alg.bound_ret _ _ _
  | .ask (.inr (s, Ψ)) k, Q, hb =>
    Alg.bound_ask_not (hp _ _) fun a => undeal_bound p hp _ Q ((Alg.bound_ask.1 hb).2 (fun h => h) a)
  | .ask (.inl q) k, Q, hb => by
    rw [Alg.bound_ask] at hb
    cases q with
    | deal s ψ => exact undeal_bound p hp (k {}) Q (hb.2 (hp s ψ) _)
    | _ =>
      exact Alg.bound_ask.2 ⟨fun h => (hb.1 h).imp fun m h' => ⟨h'.1, fun a => undeal_bound p hp _ _ (h'.2 a)⟩,
        fun h a => undeal_bound p hp _ _ (hb.2 h a)⟩

end QuorumLock
