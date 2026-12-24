import Common.Tools.Law
import Common.Tools.Prog
/-! # Costs of programs under a host that counts its calls -/
noncomputable section
namespace Graupel.Outside.Phases
open Classical Finset Function Common
open scoped ENNReal
variable {Q σ α β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (cnt : σ → ℕ)

/-- In the mean, w times the count at the end plus φ of the result is at most w times the count at the start plus c. -/
def Costs (w : ℝ≥0∞) (X : Prog Q R α) (φ : α → ℝ≥0∞) (c : ℝ≥0∞) : Prop :=
  ∀ s, mean (lawWith h X s) (fun r => w * cnt r.2 + φ r.1) ≤ w * cnt s + c
/-- The chance of P is at most ε times the mean number of calls. -/
def Wald (ε : ℝ≥0∞) (X : Prog Q R α) (P : α → Prop) : Prop :=
  ∀ s, mean (lawWith h X s) (fun r => ind (P r.1)) + ε * cnt s ≤ mean (lawWith h X s) fun r => ε * cnt r.2
/-- The program makes exactly c calls. -/
def Exact (X : Prog Q R α) (c : ℕ) : Prop := ∀ s, ∀ r ∈ (lawWith h X s).support, cnt r.2 = cnt s + c
variable {h cnt} {w : ℝ≥0∞}

namespace Costs
theorem ret {a : α} {φ : α → ℝ≥0∞} {c : ℝ≥0∞} (e : φ a ≤ c) : Costs h cnt w (pure a) φ c := fun s => by
  rw [mean_lawWith_pure]; gcongr
theorem mono {X : Prog Q R α} {φ φ' : α → ℝ≥0∞} {c c' : ℝ≥0∞} (k : Costs h cnt w X φ c) (e : ∀ a, φ' a ≤ φ a)
    (e' : c ≤ c') : Costs h cnt w X φ' c' := fun s =>
  (mean_mono _ fun r _ => by gcongr; exact e r.1).trans ((k s).trans (by gcongr))
theorem bind {X : Prog Q R α} {f : α → Prog Q R β} {φ : α → ℝ≥0∞} {ψ : β → ℝ≥0∞} {c : ℝ≥0∞}
    (k : Costs h cnt w X φ c) (k' : ∀ a, Costs h cnt w (f a) ψ (φ a)) : Costs h cnt w (X >>= f) ψ c := fun s => by
  rw [mean_lawWith_seq]
  exact (mean_mono _ fun r _ => k' r.1 r.2).trans (k s)
theorem map {X : Prog Q R α} {f : α → β} {ψ : β → ℝ≥0∞} {c : ℝ≥0∞} (k : Costs h cnt w X (fun a => ψ (f a)) c) :
    Costs h cnt w (f <$> X) ψ c := fun s => by
  rw [mean_lawWith_map]; exact k s
theorem add {X : Prog Q R α} {φ : α → ℝ≥0∞} {c : ℝ≥0∞} (k : Costs h cnt w X φ c) (d : ℝ≥0∞) :
    Costs h cnt w X (fun a => d + φ a) (d + c) := fun s => by
  have e (r : α × σ) : w * cnt r.2 + (d + φ r.1) = w * cnt r.2 + φ r.1 + d := by ring
  simp only [e, mean_add_const]
  calc _ ≤ w * cnt s + c + d := by gcongr; exact k s
    _ = _ := by ring
theorem smul {X : Prog Q R α} {φ : α → ℝ≥0∞} {c : ℝ≥0∞} (k : Costs h cnt 0 X φ c) (d : ℝ≥0∞) :
    Costs h cnt 0 X (fun a => d * φ a) (d * c) := fun s => by
  have := k s
  simp only [zero_mul, zero_add] at this ⊢
  rw [mean_mul]; gcongr
theorem each_sum {k : ℕ} {f : Fin k → Prog Q R α} {φ : Fin k → α → ℝ≥0∞} {c : Fin k → ℝ≥0∞}
    (hf : ∀ j, Costs h cnt w (f j) (φ j) (c j)) :
    Costs h cnt w (each k f) (fun v => ∑ j, φ j (v j)) (∑ j, c j) := by
  induction k with
  | zero => exact ret (by simp)
  | succ k ih =>
    rw [each_succ, Fin.sum_univ_succ, add_comm (c 0)]
    refine ((hf 0).add _).bind fun a => ?_
    rw [add_comm _ (φ 0 a)]
    refine ((ih fun j => hf j.succ).add (φ 0 a)).bind fun v => ret ?_
    simp [Fin.sum_univ_succ]
theorem each_prod {k : ℕ} {X : Prog Q R α} {φ : α → ℝ≥0∞} {c : ℝ≥0∞} (hX : Costs h cnt 0 X φ c) :
    Costs h cnt 0 (each k fun _ => X) (fun v => ∏ j, φ (v j)) (c ^ k) := by
  induction k with
  | zero => exact ret (by simp)
  | succ k ih =>
    rw [each_succ, pow_succ]
    refine (hX.smul _).bind fun a => ?_
    rw [mul_comm]
    refine (ih.smul (φ a)).bind fun v => ret ?_
    simp [Fin.prod_univ_succ]
end Costs

namespace Wald
variable {ε : ℝ≥0∞}
theorem ret {a : α} {P : α → Prop} (e : ¬ P a) : Wald h cnt ε (pure a) P := fun s => by
  simp only [mean_lawWith_pure, ind_neg e, zero_add, le_refl]
theorem bind {X : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P'' : β → Prop}
    (k : Wald h cnt ε X P) (k' : ∀ a, Wald h cnt ε (f a) fun b => P'' b ∧ ¬ P a) : Wald h cnt ε (X >>= f) P'' := fun s => by
  simp only [mean_lawWith_seq]
  calc mean (lawWith h X s) (fun r => mean (lawWith h (f r.1) r.2) fun y => ind (P'' y.1)) + ε * cnt s
      ≤ mean (lawWith h X s) (fun r => mean (lawWith h (f r.1) r.2) (fun y => ind (P'' y.1 ∧ ¬ P r.1)) + ind (P r.1)) +
          ε * cnt s := by
        gcongr
        refine mean_mono _ fun r _ => ?_
        rw [← mean_add_const]
        refine mean_mono _ fun y _ => (ind_mono fun e => ?_).trans (ind_or_le _ _)
        by_cases e' : P r.1
        · exact .inr e'
        · exact .inl ⟨e, e'⟩
    _ ≤ mean (lawWith h X s) (fun r => mean (lawWith h (f r.1) r.2) (fun y => ind (P'' y.1 ∧ ¬ P r.1))) +
          mean (lawWith h X s) fun r => ε * cnt r.2 := by
        rw [mean_add, add_assoc]; gcongr; exact k s
    _ ≤ _ := by rw [← mean_add]; exact mean_mono _ fun r _ => k' r.1 r.2
theorem mono {X : Prog Q R α} {P P' : α → Prop} (k : Wald h cnt ε X P) (e : ∀ a, P' a → P a) : Wald h cnt ε X P' :=
  fun s => le_trans (by gcongr; exact mean_mono _ fun r _ => ind_mono (e r.1)) (k s)
theorem each {k : ℕ} {f : Fin k → Prog Q R α} {P : Fin k → α → Prop} (hf : ∀ j, Wald h cnt ε (f j) (P j)) :
    Wald h cnt ε (each k f) fun v => ∃ j, P j (v j) := by
  induction k with
  | zero => exact ret (by simp)
  | succ k ih =>
    rw [each_succ]
    refine (hf 0).bind fun a => ?_
    refine (ih fun j => hf j.succ).bind fun v => ret ?_
    rintro ⟨⟨⟨j, hj⟩, h0⟩, h1⟩
    cases j using Fin.cases with
    | zero => exact h0 hj
    | succ j => exact h1 ⟨j, hj⟩
end Wald

namespace Exact
theorem ret {a : α} : Exact h cnt (pure a) 0 := fun s r hr => by rw [mem_lawWith_pure.1 hr]; rfl
theorem bind {X : Prog Q R α} {f : α → Prog Q R β} {c c' : ℕ} (k : Exact h cnt X c) (k' : ∀ a, Exact h cnt (f a) c') :
    Exact h cnt (X >>= f) (c + c') := fun s r hr => by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  rw [k' _ _ r hr, k s y hy, add_assoc]
theorem map {X : Prog Q R α} {f : α → β} {c : ℕ} (k : Exact h cnt X c) : Exact h cnt (f <$> X) c := fun s r hr => by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  exact k s y hy
theorem each {k c : ℕ} {f : Fin k → Prog Q R α} (hf : ∀ j, Exact h cnt (f j) c) : Exact h cnt (each k f) (k * c) := by
  induction k with
  | zero => rw [zero_mul]; exact ret
  | succ k ih =>
    rw [each_succ, show (k + 1) * c = c + (k * c + 0) by ring]
    exact (hf 0).bind fun a => (ih fun j => hf j.succ).bind fun v => ret
end Exact
end Graupel.Outside.Phases
