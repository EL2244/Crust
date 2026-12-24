import Ogive.Proof.Plan.CoreParts
import Common.Tools.Calls
/-! # The calls of the hash by the simulator and by both reductions -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
variable {ρ : Row} {M : Model ρ}

section General
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem calls_leaves {p : Prog Q R α} {f : α → Prog Q R β} {E : α → Prop} {n m : ℕ} (h : Law.Calls o p n) (l : Leaves E p)
    (h' : ∀ a, E a → Law.Calls o (f a) m) : Law.Calls o (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact Law.calls_mono (h' a l) (Nat.le_add_left _ _)
  | draw q k ih => exact fun b hb => ih b (h b hb) (l b)
  | ask x k ih =>
    refine ⟨h.1.trans (Nat.le_add_right _ _), fun r => Law.calls_mono (ih r (h.2 r) (l r)) ?_⟩
    have := h.1; omega
/-- A host that pays its own calls from a budget on its state. -/
theorem calls_budget (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (Φ : σ → ℕ)
    (step : ∀ x s, ∃ c ≤ Φ s, Law.Calls o' (h x s) ((o x).toNat + c) ∧ Leaves (fun y => Φ y.2 + c ≤ Φ s) (h x s))
    {f : α × σ → Prog Q' R' β} {m : ℕ} (hf : ∀ y, Law.Calls o' (f y) m) (p : Prog Q R α) (n : ℕ) (s : σ) (hp : Law.Calls o p n) :
    Law.Calls o' (p.serve h s >>= f) (n + Φ s + m) := by
  induction p generalizing n s with
  | ret a => exact Law.calls_mono (hf (a, s)) (Nat.le_add_left _ _)
  | draw q k ih => exact fun b hb => ih b n s (hp b hb)
  | ask x k ih =>
    obtain ⟨c, le, calls, keeps⟩ := step x s
    have e : (Prog.ask x k).serve h s >>= f = h x s >>= fun r => (k r.1).serve h r.2 >>= f := Law.bind_assoc ..
    rw [e]
    refine Law.calls_mono (calls_leaves (m := n - (o x).toNat + (Φ s - c) + m) calls keeps fun y hy =>
      Law.calls_mono (ih y.1 _ y.2 (hp.2 y.1)) (by omega)) ?_
    have := hp.1; omega
end General

theorem one_call (y : Bytes) : (call y : P Out).Calls (fun _ => true) 1 := Prog.Calls.call_one y
theorem calls_challenges (o : Fin 8 → Out) :
    (each 8 fun j => sampleInBall <$> call (take 48 (o j)) : P _).Calls (fun _ => true) 8 :=
  Prog.Calls.each (a := 1) fun _ => (one_call _).map
section
variable (A : Mat) (r : M.Rest) (star : Vec 6 Fq) (k : M.Kind) (x : M.Known) (off : ρ.Wrap)
theorem calls_again (u : Vec 5 ℤ) (n : ℕ) : (Sim.again A call r star k x off u n).Calls (fun _ => true) (9 * n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Sim.again]
    refine Prog.Calls.sample_bind fun y => Prog.Calls.bind_le (b := 8 + 9 * n) (one_call _) (fun c => ?_) (by omega)
    refine Prog.Calls.sample_bind fun v => Prog.Calls.sample_bind fun z => ?_
    cases z with
    | none => trivial
    | some z =>
      refine Prog.Calls.sample_bind fun o => Prog.Calls.bind (calls_challenges _) fun cs => Prog.Calls.sample_bind fun b => ?_
      exact Prog.Calls.ite (Prog.Calls.pure _ _) ih
theorem calls_plan : (Sim.plan A call r star k x off).Calls (fun _ => true) (8 + 9 * M.trials) := by
  rw [Sim.plan]
  refine Prog.Calls.sample_bind fun v => Prog.Calls.sample_bind fun o => Prog.Calls.sample_bind fun u => ?_
  cases u with
  | none => trivial
  | some u =>
    refine Prog.Calls.bind (Prog.Calls.bind_le (b := 0) (calls_challenges o) (fun _ => Prog.Calls.pure _ _) le_rfl) fun p =>
      Prog.Calls.sample_bind fun b => ?_
    exact Prog.Calls.ite (calls_again A r star k x off u _) (Prog.Calls.pure _ _)
end
theorem calls_read (σ : Sim.State M) (y : Bytes) : (Sim.read call σ y).Calls (fun _ => true) 1 := by
  unfold Sim.read; cases σ.written y
  · exact one_call y
  · trivial

/-- The attempt waits for its completion. -/
def waits : M.Kind × M.Known × Sim.Stage M → Bool | (_, _, .tossed) => true | _ => false
/-- The attempts that may still be completed. -/
def unplanned (σ : Sim.State M) : ℕ := σ.attempts.countP waits + (M.cap - σ.attempts.length)
theorem countP_set' {β : Type} (E : β → Bool) {l : List β} {j : ℕ} {a : β} (h : l[j]? = some a) (b : β) :
    (l.set j b).countP E + (E a).toNat = l.countP E + (E b).toNat := by
  induction l generalizing j with
  | nil => cases h
  | cons c l ih =>
    cases j with
    | zero => cases h; simp only [List.set_cons_zero, List.countP_cons]; cases E a <;> cases E b <;> simp
    | succ j => have := ih (j := j) h; simp only [List.set_cons_succ, List.countP_cons]; omega
theorem unplanned_set {σ σ' : Sim.State M} {j : ℕ} {a b} (h : σ.attempts[j]? = some a) (e : σ'.attempts = σ.attempts.set j b)
    (hb : waits b = false) : unplanned σ' + (waits a).toNat = unplanned σ := by
  have := countP_set' waits h b
  simp only [unplanned, e, List.length_set, hb, Bool.toNat_false] at this ⊢; omega
theorem answer_budget (A : Mat) (img : M.Rest → Vec 6 Fq) (c : Call M) (σ : Sim.State M) :
    ∃ n ≤ (8 + 9 * M.trials) * unplanned σ, Law.Calls (fun _ => true) (Sim.answer A call img c σ) (c.isHash.toNat + n) ∧
      Leaves (fun y => (8 + 9 * M.trials) * unplanned y.2 + n ≤ (8 + 9 * M.trials) * unplanned σ) (Sim.answer A call img c σ) := by
  cases c with
  | hash y => exact ⟨0, Nat.zero_le _, (calls_read σ y).map.law, leaves_map _ fun _ => le_rfl⟩
  | deal r =>
    refine ⟨0, Nat.zero_le _, trivial, ?_⟩
    rw [Sim.answer]; split_ifs <;> exact le_rfl
  | toss k =>
    rw [Sim.answer]; split_ifs with h
    · refine ⟨0, Nat.zero_le _, (Prog.Calls.sample _ _).map.law, leaves_map _ fun x => Nat.mul_le_mul_left _ ?_⟩
      have := h.2
      simp only [unplanned, List.countP_append, List.countP_singleton, waits, List.length_append, List.length_singleton, if_true]; omega
    · exact ⟨0, Nat.zero_le _, trivial, le_rfl⟩
  | complete j off =>
    rw [Sim.answer]; split
    · rename_i r star k x _ h
      have fall {σ' : Sim.State M} {b} (e : σ'.attempts = σ.attempts.set j b) (hb : waits b = false) :
          (8 + 9 * M.trials) * unplanned σ' + (8 + 9 * M.trials) ≤ (8 + 9 * M.trials) * unplanned σ := by
        rw [← unplanned_set h e hb]; exact le_rfl
      refine ⟨8 + 9 * M.trials, (Nat.le_add_left _ _).trans (fall (σ' := { σ with attempts := _ }) (b := (k, x, .placed none)) rfl rfl),
        Law.calls_mono (calls_plan A r star k x off).map.law (Nat.le_add_left _ _), leaves_map _ fun p => ?_⟩
      cases p <;> exact fall rfl rfl
    · exact ⟨0, Nat.zero_le _, trivial, le_rfl⟩
  | place j mu =>
    refine ⟨0, Nat.zero_le _, trivial, ?_⟩
    rw [Sim.answer]; split
    · rename_i k x p h
      split_ifs
      · exact Nat.mul_le_mul_left _ (Nat.le.intro (unplanned_set h rfl rfl))
      · exact le_rfl
    · exact le_rfl
  | release j => exact ⟨0, Nat.zero_le _, trivial, le_rfl⟩
theorem calls_forged (σ : Sim.State M) (pk : PK) (placed : List Bytes) (o : Bytes × Sig) :
    (forged (Sim.read call σ) pk placed o).Calls (fun _ => true) 6 :=
  Prog.Calls.bind_le (Prog.Calls.accepts (calls_read σ) _ _ _ _)
    (fun _ => Prog.Calls.bind (Prog.Calls.digest (calls_read σ) _ _) fun _ => Prog.Calls.pure _ 0) le_rfl
theorem calls : Calls := by
  intro ρ M B n h a t
  have start : unplanned (Sim.start : Sim.State M) = M.cap := by simp [unplanned, Sim.start]
  rw [← start]
  refine ⟨calls_budget _ (fun σ => (8 + 9 * M.trials) * unplanned σ) (answer_budget a.2 _) (fun y => ?_) (B a) n _ (h a),
    calls_budget _ (fun σ => (8 + 9 * M.trials) * unplanned σ) (answer_budget a.2 _) (fun y => ?_) (B a) n _ (h a)⟩
  · obtain ⟨o, σ⟩ := y
    dsimp only
    cases σ.key
    · trivial
    · exact (calls_forged σ _ _ o).map.law
  · exact ((Prog.Calls.recompute (calls_read y.2) _ _ _).map.mono (by norm_num)).law
end Ogive.Core

namespace Ogive
open Common
theorem Three.hosts_core (Γ : Setting) (B : Core.Caller (Three.model Γ)) (Qh : ℕ) (h : ∀ a, Law.Calls Core.Call.isHash (B a) Qh) (a t) :
    Law.Calls (fun _ => true) (Core.toKey B a t) (Qh + 2 ^ 24 * Γ.Qa + 8) ∧
      Law.Calls (fun _ => true) (Core.toTarget B a t) (Qh + 2 ^ 24 * Γ.Qa + 8) := by
  have l : Qh + (8 + 9 * (Three.model Γ).trials) * (Three.model Γ).cap + 6 ≤ Qh + 2 ^ 24 * Γ.Qa + 8 := by
    show Qh + (8 + 9 * 2 ^ 20) * Γ.Qa + 6 ≤ _
    omega
  exact (Core.calls _ _ B Qh h a t).imp (Law.calls_mono · l) (Law.calls_mono · l)
theorem Pairs.hosts_core (slots : Bool) (Γ : Setting) (B : Core.Caller (Pairs.model slots Γ)) (Qh : ℕ)
    (h : ∀ a, Law.Calls Core.Call.isHash (B a) Qh) (a t) :
    Law.Calls (fun _ => true) (Core.toKey B a t) (Qh + 2 ^ 16 * Γ.Qa + 8) ∧
      Law.Calls (fun _ => true) (Core.toTarget B a t) (Qh + 2 ^ 16 * Γ.Qa + 8) := by
  have l : Qh + (8 + 9 * (Pairs.model slots Γ).trials) * (Pairs.model slots Γ).cap + 6 ≤ Qh + 2 ^ 16 * Γ.Qa + 8 := by
    show Qh + (8 + 9 * 2 ^ 12) * Γ.Qa + 6 ≤ _
    omega
  exact (Core.calls _ _ B Qh h a t).imp (Law.calls_mono · l) (Law.calls_mono · l)
end Ogive
