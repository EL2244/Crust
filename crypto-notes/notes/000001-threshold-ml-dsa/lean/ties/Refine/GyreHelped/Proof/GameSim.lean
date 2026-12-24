import Refine.GyreHelped.Statement.Game
import GyreHelped.Proof.Layer.Fill
import Common.Tools.Coupled
import Common.Tools.Prog
/-! # Two programs side by side, and the pads of pairs -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-- Programs that call nothing. -/
abbrev Pg := Prog Empty fun _ => Unit
variable {α β α' β' σ τ : Type}

theorem law_seq (p : Pg α) (f : α → Pg β) : Env.closed.law (p >>= f) = (Env.closed.law p).bind fun a => Env.closed.law (f a) := by
  induction p using Prog.induction_do with
  | hp a => simp [Env.law_pure]
  | hs γ l k ih => simp only [LawfulMonad.bind_assoc, Env.law_sample_seq, ih, PMF.bind_bind]
  | hc x k ih => exact x.elim

/-- The results of `p` and `p'` can be drawn together so that `Rel` holds. -/
def Sim (Rel : α → β → Prop) (p : Pg α) (p' : Pg β) : Prop := Coupled Rel 1 0 (Env.closed.law p) (Env.closed.law p')
namespace Sim
variable {Rel : α → β → Prop}
theorem pure {a : α} {b : β} (r : Rel a b) : Sim Rel (Pure.pure a) (Pure.pure b) := by
  unfold Sim; rw [Env.law_pure, Env.law_pure]; exact .pure r
theorem bind {Rel₂ : α' → β' → Prop} {p : Pg α} {p' : Pg β} {f : α → Pg α'} {f' : β → Pg β'} (c : Sim Rel p p')
    (c₂ : ∀ a b, Rel a b → Sim Rel₂ (f a) (f' b)) : Sim Rel₂ (p >>= f) (p' >>= f') := by
  unfold Sim; rw [law_seq, law_seq]; simpa using Coupled.bind c c₂
theorem refl (p : Pg α) : Sim Eq p p := Coupled.refl _
theorem same {Rel₂ : α' → β' → Prop} (p : Pg α) {f : α → Pg α'} {f' : α → Pg β'} (c : ∀ a, Sim Rel₂ (f a) (f' a)) :
    Sim Rel₂ (p >>= f) (p >>= f') := (refl p).bind fun a _ e => e ▸ c a
theorem image (l : PMF α) (g : α → β) : Sim (fun a b => b = g a) (sample l) (sample (l.map g)) := by
  unfold Sim; rw [Env.law_sample, Env.law_sample]
  refine .of_joint (l.map fun a => (a, g a)) (by rw [PMF.map_comp]; exact PMF.map_id l) (by rw [PMF.map_comp]; rfl) fun c hc => ?_
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
  rfl
theorem of_forall {a : α} (p' : Pg β) (h : ∀ b, Rel a b) : Sim Rel (Pure.pure a) p' := fun F F' h1 hF => by
  rw [Env.law_pure, mean_pure, one_mul, add_zero]
  exact le_mean _ fun b _ => hF a b (h b)
theorem serve {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Pg (R x × σ)} {h' : (x : Q) → τ → Pg (R x × τ)} {Inv : σ → τ → Prop}
    (hh : ∀ x s t, Inv s t → Sim (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t)) (p : Prog Q R α) {s t} (hs : Inv s t) :
    Sim (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (p.serve h s) (p.serve h' t) := by
  induction p generalizing s t with
  | ret a => exact pure ⟨rfl, hs⟩
  | draw l k ih => exact same (sample l) fun b => ih b hs
  | ask x k ih => exact (hh x s t hs).bind fun r r' e => by have := ih r.1 e.2; rwa [e.1] at this ⊢
theorem pr {p p' : Pg Prop} (c : Sim (· → ·) p p') : Env.closed.Pr p ≤ Env.closed.Pr p' := by
  have := c ind ind (fun _ => ind_le_one _) fun a b i => ind_mono i
  rw [one_mul, add_zero, mean_ind_true, mean_ind_true] at this
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) this
end Sim

/-! ## Pads from pairs -/
variable {N : ℕ} {Γ : Type} [AddCommGroup Γ]

/-- The pad of each party of `P`: the values of its pairs, added toward higher numbers and subtracted toward lower ones. -/
def padsOf (P : Finset (Fin N)) : Pairs N Γ →+ (Fin N → Γ) where
  toFun u j := if j ∈ P then (∑ i ∈ P, if j < i then u j i else 0) - ∑ i ∈ P, if i < j then u i j else 0 else 0
  map_zero' := by funext j; simp
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, ite_add_zero, sum_add_distrib]
    split_ifs
    · abel
    · simp
theorem padsOf_apply (P : Finset (Fin N)) (u : Pairs N Γ) (j) : padsOf P u j =
    if j ∈ P then (∑ i ∈ P, if j < i then u j i else 0) - ∑ i ∈ P, if i < j then u i j else 0 else 0 := rfl

theorem padsOf_range {P : Finset (Fin N)} (hP : P.Nonempty) : (padsOf (Γ := Γ) P).range = Layer.zeroSum Γ P := by
  ext p
  rw [Layer.mem_zeroSum]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun j hj => by rw [padsOf_apply, if_neg hj], ?_⟩
    rw [sum_congr rfl fun j hj => (padsOf_apply P u j).trans (if_pos hj), sum_sub_distrib, sum_comm, sub_self]
  · rintro ⟨h0, hs⟩
    set m := P.min' hP with hm
    have mem : m ∈ P := min'_mem P hP
    refine ⟨fun a b => if a = m then -p b else 0, funext fun j => ?_⟩
    rw [padsOf_apply]
    by_cases hj : j ∈ P
    · rw [if_pos hj]
      by_cases e : j = m
      · subst e
        rw [sum_eq_zero (f := fun i => if i < m then _ else 0) fun i hi => if_neg (not_lt.2 (min'_le P i hi)), sub_zero,
          ← add_sum_erase _ _ mem, if_neg (lt_irrefl _), zero_add,
          sum_congr rfl fun i hi => if_pos (lt_of_le_of_ne (min'_le P i (mem_of_mem_erase hi)) (ne_of_mem_erase hi).symm)]
        rw [← add_sum_erase _ _ mem] at hs
        simp only [if_true, sum_neg_distrib]
        exact (eq_neg_of_add_eq_zero_left hs).symm
      · have lt : m < j := lt_of_le_of_ne (min'_le P j hj) (Ne.symm e)
        rw [sum_eq_zero fun i _ => by simp [e], sum_eq_single m (fun i _ hi => by simp [hi]) (fun t => absurd mem t)]
        simp [lt]
    · rw [if_neg hj, h0 j hj]

theorem padsOf_law [Fintype Γ] {P : Finset (Fin N)} (hP : P.Nonempty) :
    (unif (Pairs N Γ)).map (padsOf P) = Layer.fill P 0 := by
  rw [Layer.map_unif_range _ _ (padsOf_range hP), Layer.fill_eq hP (v := 0) (fun _ _ => rfl) (by simp)]
  simp

/-- A value read from the pad of `j`, as the crate sums it. -/
theorem padsOf_read {P : Finset (Fin N)} {j} (hj : j ∈ P) (u : Pairs N Γ) (ev : Γ →+ Fq) :
    ∑ i ∈ P.erase j, (if j < i then 1 else -1) * ev (u (min j i) (max j i)) = ev (padsOf P u j) := by
  rw [padsOf_apply, if_pos hj, ← sum_sub_distrib, map_sum, ← add_sum_erase _ _ hj]
  simp only [lt_irrefl, if_false, sub_self, map_zero, zero_add]
  refine sum_congr rfl fun i hi => ?_
  rcases lt_or_gt_of_ne (ne_of_mem_erase hi) with c | c
  · simp [c, c.le, not_lt.2 c.le]
  · simp [c, c.le, not_lt.2 c.le]

/-- The model's table of pads is the image of the table of pairs, for the signers `S n` of the attempt at each key. -/
def Tabs {K : Type} (C : Finset (Fin N)) (S : ℕ → Option (Finset (Fin N))) (at' : K → ℕ) (tab : K → Option (Pairs N Γ))
    (pads : K → Option (Fin N → Γ)) : Prop :=
  ∀ k, match tab k with
    | none => pads k = none
    | some u => ∃ T, S (at' k) = some T ∧ pads k = some (padsOf (T \ C) u)
theorem Tabs.mono {K : Type} {C : Finset (Fin N)} {S S' at'} {tab : K → Option (Pairs N Γ)} {pads} (h : Tabs C S at' tab pads)
    (e : ∀ n T, S n = some T → S' n = some T) : Tabs C S' at' tab pads := fun k => by
  have := h k
  split at this
  · exact this
  · obtain ⟨T, h1, h2⟩ := this
    exact ⟨T, e _ _ h1, h2⟩
theorem Tabs.draw [Fintype Γ] {K : Type} {C : Finset (Fin N)} {S at'} {tab : K → Option (Pairs N Γ)} {pads}
    (h : Tabs C S at' tab pads) {k T} (hT : S (at' k) = some T) (hP : (T \ C).Nonempty) :
    Sim (fun r r' => r'.1 = padsOf (T \ C) r.1 ∧ Tabs C S at' r.2 r'.2) (drawAt tab k) (Layer.padAt (T \ C) pads k) := by
  have := h k
  unfold drawAt Layer.padAt
  split at this
  · rename_i e
    simp only [e, this, ← padsOf_law hP]
    refine (Sim.image _ _).bind fun u p e' => .pure ⟨e', fun k' => ?_⟩
    by_cases c : k' = k
    · subst c; simp only [update_self]; exact ⟨T, hT, by rw [e']⟩
    · simp only [update_of_ne c]; exact h k'
  · rename_i u e
    obtain ⟨T', h1, h2⟩ := this
    obtain rfl : T' = T := Option.some.inj (h1.symm.trans hT)
    simp only [e, h2]
    exact .pure ⟨rfl, h⟩
theorem drawAt_eq {Q K : Type} {R : Q → Type} (tab : K → Option (Fin 640 → Fq)) (k : K) :
    (drawAt tab k : Prog Q R _) = Layer.oracleAt tab k := by
  unfold drawAt Layer.oracleAt
  cases tab k <;> rfl
end Refine.GyreHelped
