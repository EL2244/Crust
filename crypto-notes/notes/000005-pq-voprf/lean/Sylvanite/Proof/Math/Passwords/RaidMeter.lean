import Sylvanite.Spec.Passwords.RaidQuota
import Sylvanite.Proof.Math.Passwords.MeterHarden
import Sylvanite.Spec.Passwords.HardenRaid
/-!
In any interval of time the service answers at most the allowance under each tag: the invariant `Site.Kept` holds
after every step and gives `Site.Metered`, whence `quota_holds`.
-/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Model Sylvanite.Comp Harden
variable [Channel]
variable {K St SK : Type} (shape : Bytes → Option Shape) {r : Rate × Rate} {f : Bytes → Block}

/-- A bucket that is full again at `x` can have given `c` units in `[t₀, t₁]`. -/
def Gave (ρ : Rate) (t₀ t₁ x c : ℕ) : Prop :=
  t₀ + c * ρ.every ≤ max x t₀ ∧ t₀ + c * ρ.every ≤ t₁ + ρ.burst * ρ.every

theorem Gave.charge {ρ : Rate} {t₀ t₁ x c n now k : ℕ} (h : Gave ρ t₀ t₁ x c) (hs : t₁ + ρ.burst * ρ.every < 2 ^ 64 - 1)
    (z : (ρ.charge x n now).2 = 0) (hk : k ≤ if t₀ ≤ now ∧ now ≤ t₁ then n else 0) :
    Gave ρ t₀ t₁ (ρ.charge x n now).1 (c + k) := by
  have a := Nat.mul_le_mul_right ρ.every hk
  obtain ⟨h₁, h₂⟩ := h
  split_ifs at a hk with e
  · have := Rate.charge_exact (by omega) z
    constructor <;> rw [add_mul] <;> omega
  · obtain rfl : k = 0 := by omega
    refine ⟨?_, h₂⟩
    simp only [Rate.charge, sat, add_zero]; omega

def cnt (f : Bytes → Block) (calls : List (Ask × ℕ)) (id : Bytes) (t₀ t₁ : ℕ) : ℕ :=
  calls.countP fun c => bucket f c.1.2.1 = id ∧ t₀ ≤ c.2 ∧ c.2 ≤ t₁

def Site.Kept (r : Rate × Rate) (f : Bytes → Block) (s : Site K St SK) : Prop :=
  s.calls.map Prod.fst = s.asked ∧ ∀ t₀ t₁, Window r t₀ t₁ → ∀ id,
    Gave r.1 t₀ t₁ (s.quota id).1 (cnt f s.calls id t₀ t₁) ∧ Gave r.2 t₀ t₁ (s.quota id).2 (cnt f s.calls id t₀ t₁)

theorem send_kept {s : Site K St SK} (h : s.Kept r f) (t m n) :
    Under f (fun o => o.2.Kept r f) (s.send shape r t m n) := by
  refine SP.bind (m := 0) (P := fun o => ∃ tg, Charged r (bucket f tg) tg n.now s.quota s.asked
    (o.1.toOption.elim s.quota (·.2.2)) o.2) ?_ fun o ⟨tg, c⟩ => ?_
  · exact Logs'.quiet (P := fun o l => ∃ tg, Charged r (bucket f tg) tg n.now s.quota s.asked
        (o.toOption.elim s.quota (·.2.2)) l) (.lift _) (fun _ => ⟨[], .inl ⟨rfl, rfl⟩⟩) fun _ _ =>
      .quiet (.lift _) (fun _ => ⟨[], .inl ⟨rfl, rfl⟩⟩) fun tg _ =>
        (evaluate_run (u := id) _ _ _ _ _ _ _ _ _ _ _ monotone_id fun _ _ => le_rfl).mono fun _ _ c => ⟨tg, c⟩
  have : Site.Kept r f { s with
      asked := o.2, quota := o.1.toOption.elim s.quota (·.2.2)
      calls := (o.2.take (o.2.length - s.asked.length)).map (·, n.now) ++ s.calls } := by
    rcases c with ⟨e, e'⟩ | ⟨Δ, k, new, e, ht, le, c, e'⟩ <;> rw [e, e']
    · simpa using h
    simp only [List.length_append, Nat.add_sub_cancel, List.take_left']
    refine ⟨by simp [h.1, Function.comp_def], fun t₀ t₁ w i => ?_⟩
    obtain ⟨a, b⟩ := h.2 t₀ t₁ w i
    simp only [cnt, List.countP_append, List.countP_map] at a b ⊢
    rw [add_comm]
    by_cases hi : i = bucket f tg
    · subst hi
      obtain ⟨rfl, x, y⟩ := charge_eq_ok c
      have hk : Δ.countP ((fun c : Ask × ℕ => decide (bucket f c.1.2.1 = bucket f tg ∧ t₀ ≤ c.2 ∧ c.2 ≤ t₁)) ∘
          (·, n.now)) ≤ if t₀ ≤ n.now ∧ n.now ≤ t₁ then k else 0 := by
        split_ifs with z
        · exact List.countP_le_length.trans le
        · exact (List.countP_eq_zero.2 fun a _ => by simp [z]).le
      simp only [Function.update_self]
      exact ⟨a.charge w.s₁ x hk, b.charge w.s₂ y hk⟩
    · rw [List.countP_eq_zero (l := Δ).2 fun a ha => by simp [ht a ha, Ne.symm hi]]
      simp only [Function.update_of_ne hi, add_zero]
      exact ⟨a, b⟩
  rcases o with ⟨_ | _, _⟩ <;> exact this

theorem begin_kept {s : Site K St SK} (h : s.Kept r f) (c first) : Under f (fun o => o.2.Kept r f) (s.begin c first) :=
  SP.bind (Under.any f _) fun o _ => by rcases o with _ | ⟨_, _, _⟩ <;> exact h

theorem finish_kept {s : Site K St SK} (h : s.Kept r f) (j x y) : Under f (fun o => o.2.Kept r f) (s.finish j x y) := by
  obtain ⟨_, _, _, _ | _ | _⟩ := j <;> exact SP.map (Under.any f _) fun _ _ => h

theorem step_kept {s : Site K St SK} (h : s.Kept r f) (b q) :
    Under f (fun o => o.2.Kept r f) (Site.step shape r b q s) := by
  cases q <;> simp only [Site.step]
  case key =>
    refine SP.bind (Under.any f _) fun o _ => ?_
    rcases o with _ | ⟨_, _, _⟩
    · exact h
    exact SP.bind (Under.any f _) fun o _ => h
  case load => exact SP.map (Under.any f _) fun _ _ => h
  case corrupt i =>
    cases s.secrets[i]?
    · exact h
    · exact SP.map (Under.any f _) fun _ _ => h
  case draw => exact SP.ite (fun _ => h) fun _ => SP.map (Under.any f _) fun _ _ => h
  case send => exact send_kept shape h ..
  case again i _ =>
    cases s.made[i]?
    · exact h
    · exact begin_kept h ..
  case deliver i _ =>
    rcases s.jobs[i]?.join with _ | j
    · exact h
    refine SP.bind (m := 0) (send_kept shape h ..) fun ⟨x, s'⟩ h' => ?_
    cases x
    · exact h'
    · exact SP.map (finish_kept (s := s'.close i) h' ..) fun _ e => e
  case reply i _ =>
    rcases s.jobs[i]?.join with _ | j
    · exact h
    exact .ite (fun _ => SP.map (finish_kept (s := s.close i) h ..) fun _ e => e) fun _ => h
  case steal i => cases s.made[i]? <;> exact h
  all_goals exact begin_kept h ..

/-- The log of times is that of the evaluations, and no tag gets more than its allowance in any interval. -/
theorem Site.Kept.metered {s : Site K St SK} (h : s.Kept r f) : s.Metered r := ⟨h.1, fun t₀ t₁ w t => by
  obtain ⟨a, b⟩ := h.2 t₀ t₁ w (bucket f t)
  refine le_trans (List.countP_mono_left fun a _ ha => by simp_all) (?_ : cnt f s.calls (bucket f t) t₀ t₁ ≤ _)
  exact le_min (units_le (x := 0) w.e₁ w.le (.inr (by simpa using a.2))) (units_le (x := 0) w.e₂ w.le (.inr (by simpa using b.2)))⟩

/-- **Quota.** The raid always ends within the quota. -/
theorem quota_holds {Leak α} (S : Scheme Bytes H Leak) (hard) {M : Model Bytes H} {good} (hM : M.Pointwise good) (b)
    (A : Adv M Leak Op Op.Ans α) : (raid shape r b fun (_ : α) s => ¬ s.Metered r).play S hard A true = 0 := by
  refine Game.never S hard hM (g := raid ..) (fun _ => True) (Site.Kept r) (fun f => ?_)
    (fun f q s _ h => step_kept shape h b q) (fun _ _ _ h => h) (fun f _ s h => @decide_eq_false _ (Classical.propDecidable _) (not_not.2 h.metered))
    ((Cost.zero A).mono_weight (by rintro (_ | _ | _) <;> simp))
  exact ⟨rfl, fun t₀ t₁ w id => by have := w.le; simp [Gave, cnt]; omega⟩

end Sylvanite.Pw.Raid
