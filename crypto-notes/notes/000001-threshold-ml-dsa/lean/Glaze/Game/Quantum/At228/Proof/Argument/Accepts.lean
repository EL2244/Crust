import Glaze.Game.Quantum.At228.Proof.Argument.Sides
import Glaze.Game.Quantum.At228.Proof.Argument.HidesTools
import Glaze.Game.Quantum.At228.Proof.Argument.Pens
/-! # Commit, prove and check with random oracles -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (calls_each calls_grow lazy_le_of_support proves tries_fail)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Argument.Honest
open Common hiding Vec
open Common.Hop Common.Threshold Function Classical
open scoped ENNReal
variable {Γ : Setting} {α β : Type}
attribute [local irreducible] HashTree.grow HashTree.climb each work

def isFinish : Ora₃ Γ → Bool | .finish .. => true | _ => false
/-- From each table with no answer of `finish`, the mean of `φ` is at most `ε`. -/
def Rarely (ε : ℝ≥0∞) (p : Code₃ Γ α) (φ : α → ℝ≥0∞) : Prop :=
  ∀ T : Table₃ Γ, (∀ z, isFinish z → T z = none) → mean (lazy Ora₃.law p T) φ ≤ ε
variable {ε : ℝ≥0∞} {φ : β → ℝ≥0∞}

theorem Rarely.after {p : Code₃ Γ α} {f : α → Code₃ Γ β} (c : p.Calls isFinish 0) (h : ∀ a, Rarely ε (f a) φ) : Rarely ε (p >>= f) φ := by
  induction p with
  | ret a => exact h a
  | draw μ k ih => exact fun T hT => (mean_bind ..).trans_le (mean_le _ fun b _ => ih b (c b) T hT)
  | ask z k ih =>
    intro T hT
    have nf : isFinish z = false := by
      by_contra e
      simp [Prog.Calls, eq_true_of_ne_false e] at c
    have ck (v) : (k v).Calls isFinish 0 := by simp only [Prog.Calls, nf] at c; simpa using c.2 v
    show mean (lazy _ (Prog.ask z fun v => k v >>= f) T) φ ≤ ε
    rw [lazy]
    cases T z with
    | some v => exact ih v (ck v) T hT
    | none =>
      refine (mean_bind ..).trans_le (mean_le _ fun v _ => ih v (ck v) _ fun y hy => ?_)
      rw [update_of_ne (by rintro rfl; simp [nf] at hy)]; exact hT y hy
theorem lazy_then (p : Code₃ Γ α) (f : α → β) (T) : mean (lazy Ora₃.law (p >>= fun a => pure (f a)) T) φ = mean (lazy Ora₃.law p T) (φ ∘ f) := by
  induction p generalizing T with
  | ret a => exact (mean_pure (f a) φ).trans (mean_pure a (φ ∘ f)).symm
  | draw μ k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b T).trans (mean_bind ..).symm)
  | ask z k ih =>
    show mean (lazy _ (Prog.ask z fun v => k v >>= _) T) φ = _
    rw [lazy, lazy]
    cases T z with
    | some v => exact ih v T
    | none => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b _).trans (mean_bind ..).symm)
theorem Rarely.then {p : Code₃ Γ α} {f : α → β} (h : Rarely ε p (φ ∘ f)) : Rarely ε (p >>= fun a => pure (f a)) φ :=
  fun T hT => (lazy_then ..).trans_le (h T hT)

theorem quiet {z : Ora₃ Γ} (h : isFinish z = false) : (ora₃ z).Calls isFinish 0 := by simp [ora₃, call, Prog.Calls, h]
theorem quiet_sample (p : PMF α) : (sample p : Code₃ Γ α).Calls isFinish 0 := fun _ => trivial
theorem quiet_each {n : ℕ} {f : Fin n → Code₃ Γ α} (h : ∀ j, (f j).Calls isFinish 0) : (each n f).Calls isFinish 0 := by
  simpa using calls_each (a := fun _ => 0) h
theorem quiet_bind {p : Code₃ Γ α} {f : α → Code₃ Γ β} (h : p.Calls isFinish 0) (h' : ∀ a, (f a).Calls isFinish 0) :
    (p >>= f).Calls isFinish 0 := h.bind (b := 0) h'
theorem quiet_pure (a : α) : (pure a : Code₃ Γ α).Calls isFinish 0 := trivial
theorem quiet_commit (id i B e) : (commitPool (Γ := Γ) id i B e).Calls isFinish 0 := by
  unfold commitPool
  refine quiet_bind (quiet_each fun _ => quiet_bind (quiet_sample _) fun x => quiet_bind ?_ fun _ => quiet_pure _) fun _ =>
    quiet_bind (quiet_each fun _ => quiet_bind (quiet_sample _) fun _ => quiet_bind (quiet rfl) fun _ => quiet_pure _) fun _ =>
      quiet_bind (calls_grow (fun l r => quiet (z := .tree l r) rfl) _ _) fun _ => quiet_pure _
  unfold Sealed.commit front
  exact quiet_bind (quiet_each fun _ => quiet rfl) fun _ => quiet_bind (calls_grow (fun l r => quiet (z := .node l r) rfl) _ _) fun _ =>
    quiet_bind (quiet rfl) fun _ => quiet_bind (quiet rfl) fun _ => quiet_pure _

theorem prove_rarely (x : Sealed) (f : Front) (b : Name Γ) (s leaf w) :
    Rarely ((4095 / 4096) ^ 2 ^ 20) (x.prove f b s leaf w) fun π => ind (∀ p, π.shown p = none) := by
  unfold Sealed.prove
  refine .after (quiet rfl) fun γ => .after (quiet rfl) fun e => .after (quiet_sample _) fun n T hT => ?_
  refine (lazy_then ..).trans_le (le_trans (mean_mono _ fun y _ => ind_mono fun h => ?_) (work_fails _ _ _ _ n T fun m _ => hT _ rfl))
  obtain ⟨a, S⟩ := y
  exact Finset.eq_empty_of_forall_notMem fun p hp => by simpa [hp] using h p

instance (z : Ora₃ Γ) : Finite z.Ans := by cases z <;> infer_instance

theorem accepts_of (hC : Complete) : Accepts := by
  intro Γ id i B e s r row tame hter lt same proves
  have one := lazy_le_of_support Ora₃.law (do
      let m ← commitPool id i B e
      (← m.prove id i s r).elim (pure False) fun o => o.check (id, i, m.tree.top) B s.shown)
    (do let m ← commitPool id i B e; m.prove id i s r) (fun a => ind ¬ a) (fun o => ind (∃ o' ∈ o, ∀ p, o'.proof.shown p = none)) fun g sup => by
      simp only [Witness.fixed_bind, mean_bind]
      refine mean_mono _ fun m hm => mean_mono _ fun o ho => ?_
      obtain ⟨o', rfl, h⟩ := hC Γ g id i B e s r row sup tame hter lt same proves m hm o ho
      by_cases c : ∃ p, o'.proof.shown p ≠ none
      · rw [Option.elim_some, h c]
        exact le_of_eq_of_le ((mean_pure ..).trans (ind_neg fun n => n trivial)) zero_le
      · rw [ind_pos ⟨o', rfl, by simpa using c⟩]; exact mean_ind_le_one _ _
  have two : Rarely ((4095 / 4096) ^ 2 ^ 20) (do let m ← commitPool id i B e; m.prove id i s r)
      fun o => ind (∃ o' ∈ o, ∀ p, o'.proof.shown p = none) := by
    refine .after (quiet_commit _ _ _ _) fun m => ?_
    unfold Made.prove
    dsimp only
    split_ifs
    · cases m.block (s.n / Γ.ρ.K) with
      | none => exact fun _ _ => le_of_eq_of_le ((mean_pure ..).trans (ind_neg (by simp))) zero_le
      | some z =>
        refine .then fun T hT => le_trans (mean_mono _ fun π _ => ?_) (prove_rarely _ _ _ _ _ _ T hT)
        refine ind_mono fun h => ?_
        obtain ⟨_, e, h⟩ := h
        cases e; exact h
    · exact fun _ _ => le_of_eq_of_le ((mean_pure ..).trans (ind_neg (by simp))) zero_le
  have bound := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by simp))) (one.trans (two _ fun _ _ => rfl))
  rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at bound
  have sum := congrArg ENNReal.toReal (mean_ind_add_not (lazy Ora₃.law (do
      let m ← commitPool id i B e
      (← m.prove id i s r).elim (pure False) fun o => o.check (id, i, m.tree.top) B s.shown) fun _ => none) fun a => a)
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at sum
  unfold Env.Pr
  rw [Env.law_random, ← mean_ind_true]
  exact le_of_le_of_eq (sub_le_sub_left (bound.trans tries_fail) 1) (eq_sub_of_add_eq sum).symm

end Glaze.Game.At228.Argument.Honest
