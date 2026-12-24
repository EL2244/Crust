import Aggregate.Outer.Proof.Chains.Law
import Aggregate.Outer.Proof.Classical
import Aggregate.Outer.Statement.Compile
import Aggregate.Proof.Quantum
open Compressed

/-!
# A quantum program with coins, against the compressed oracle, does no better than a program with no coins
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Outer
open Classical Aggregate.Iop.Oracle Aggregate.Iop.Chains Aggregate.Bridge Function
open scoped ENNReal
variable {C V W α β : Type} {K : ℕ} [Fintype C] [Fintype V] [Nonempty V] [AddCommGroup V] [Fintype W]

abbrev QClosed (C V W : Type) [Fintype C] [Fintype V] [AddCommGroup V] [Fintype W] (K : ℕ) :=
  Quantum.Program C V W K Empty fun _ => Unit

theorem measuredFrom_nonneg (E : DB C V → DB C V → Prop) (P : Prog C V W K) :
    ∀ Ψ R, 0 ≤ measuredFrom E P Ψ R := by
  induction P with
  | stop => exact fun Ψ R => Finset.sum_nonneg fun D _ => by split_ifs; exacts [mass_nonneg _, le_rfl]
  | call c k ih => exact fun Ψ R => Finset.sum_nonneg fun v _ => ih v _ _
  | layer l k ih => exact fun Ψ R => ih _ _
  | act m op k ih => exact fun Ψ R => Finset.sum_nonneg fun o _ => ih o _ _

/-- A mean is at most one of its values on the support. -/
theorem exists_ge_support {β : Type} (μ : PMF β) (f : β → ℝ≥0∞) (hf : ∀ b, f b ≤ 1) :
    ∃ b ∈ μ.support, ∑' b, μ b * f b ≤ f b := by
  obtain ⟨b₀, h₀⟩ := μ.support_nonempty
  obtain ⟨b, hb⟩ := exists_ge μ (fun b => if μ b = 0 then f b₀ else f b) fun b => by split_ifs <;> exact hf _
  have e : ∑' b, μ b * f b = ∑' b, μ b * if μ b = 0 then f b₀ else f b := tsum_congr fun b => by
    split_ifs with h <;> simp [h]
  by_cases h : μ b = 0
  · exact ⟨b₀, h₀, e.trans_le (hb.trans_eq (if_pos h))⟩
  · exact ⟨b, h, e.trans_le (hb.trans_eq (if_neg h))⟩

theorem derandomizeQ (E : DB C V → DB C V → Prop) (f : β × DB C V × DB C V → Prop) (t : QClosed C V W K β) :
    ∀ (q d n : ℕ) (Ψ : Quantum.Joint C V W K) (R : DB C V), t.Caps (·.isRight) ⊤ q d n → Quantum.Held R Ψ →
    Common.Leaves (fun x => DB.Within x.2.1 x.2.2 → f x → E x.2.1 x.2.2) (Quantum.recorded t Ψ R) →
    ∃ P : Prog C V W K, P.Caps q d n ∧
      ENNReal.ofReal (Quantum.total Ψ) * wp (Quantum.recorded t Ψ R) (fun x => ind (f x)) ≤
        ENNReal.ofReal (measuredFrom E P Ψ R) := by
  induction t with
  | ret a =>
    refine fun q d n Ψ R _ hH hL => ⟨.stop, trivial, ?_⟩
    have h0 := measuredFrom_held (.stop : Prog C V W K) Ψ R hH
    simp only [measuredFrom] at h0 ⊢
    rw [Finset.sum_eq_zero_iff_of_nonneg fun D _ => by split_ifs; exacts [le_rfl, mass_nonneg _]] at h0
    rw [show Quantum.total Ψ = ∑ D : DB C V, mass fun z => ∑ h, toDB R D h * Ψ h z from (sum_mass_toDB R Ψ).symm,
      ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun D => if E R D then _ else 0)
        fun D _ => by split_ifs; exacts [mass_nonneg _, le_rfl]]
    refine (Quantum.weighted_tsum (fun D : DB C V => mass fun z => ∑ h, toDB R D h * Ψ h z) (fun _ => mass_nonneg _)
      fun D => ind (f (a, R, D))).trans_le (Finset.sum_le_sum fun D _ => ?_)
    by_cases hE : E R D
    · rw [if_pos hE]
      exact mul_le_of_le_one_right' (ind_le_one _)
    · by_cases hw : R.Within D
      · rw [ind_false fun h => hE (hL D hw h), mul_zero]
        exact zero_le
      · have := h0 D (Finset.mem_univ _)
        rw [if_pos hw] at this
        rw [this, ENNReal.ofReal_zero, zero_mul]
        exact zero_le
  | draw μ k ih =>
    intro q d n Ψ R hc hH hL
    obtain ⟨b, hs, hb⟩ := exists_ge_support μ (fun b => wp (Quantum.recorded (k b) Ψ R) fun x => ind (f x))
      fun b => wp_le_one _ fun _ => ind_le_one _
    obtain ⟨P, h1, h2⟩ := ih b q d n Ψ R (hc b hs) hH (hL b)
    exact ⟨P, h1, (mul_le_mul_right hb _).trans h2⟩
  | ask x k ih =>
    intro q d n Ψ R hc hH hL
    rcases x with x | c
    · exact x.elim
    cases hR : R c with
    | some v =>
      simp only [Quantum.recorded, hR, Option.elim_some] at hL ⊢
      obtain ⟨P, h1, h2⟩ := ih v q d (n - 1) Ψ R (hc.2 v) hH hL
      refine ⟨.call c fun _ => P, ⟨hc.1, fun _ => h1⟩, h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun u => measuredFrom E P
        (fun h => if h c = u then Ψ h else 0) (R.put c u)) (fun u _ => measuredFrom_nonneg _ _ _ _) (Finset.mem_univ v))
      rw [put_same hR]
      congr 1
      funext h
      by_cases h0 : Ψ h = 0
      · simp [h0]
      · rw [if_pos (hH h h0 c v hR)]
    | none =>
      simp only [Quantum.recorded, hR, Option.elim_none] at hL ⊢
      choose P h1 h2 using fun v => ih v q d (n - 1) _ _ (hc.2 v) (Quantum.held_put hH c v) (hL v)
      refine ⟨.call c P, ⟨hc.1, h1⟩, ?_⟩
      rw [wp_draw, ← Quantum.total_split Ψ c, Quantum.weighted_tsum _ fun _ => Quantum.total_nonneg _, measuredFrom,
        ENNReal.ofReal_sum_of_nonneg fun v _ => measuredFrom_nonneg _ _ _ _]
      exact Finset.sum_le_sum fun v _ => h2 v
  | act m op k ih =>
    intro q d n Ψ R hc hH hL
    choose P h1 h2 using fun o => ih o q d n _ R (hc.2 o) (Quantum.held_act hH (op o)) (hL o)
    refine ⟨.act (m + 1) op P, ⟨by convert hc.1, h1⟩, ?_⟩
    rw [Quantum.recorded, wp_draw, ← Quantum.total_act hc.1 Ψ, Quantum.weighted_tsum _ fun _ => Quantum.total_nonneg _,
      measuredFrom, ENNReal.ofReal_sum_of_nonneg fun v _ => measuredFrom_nonneg _ _ _ _]
    exact Finset.sum_le_sum fun o _ => h2 o
  | layer l g k ih =>
    intro q d n Ψ R hc hH hL
    obtain ⟨P, h1, h2⟩ := ih _ _ n _ R hc.2.2.2 (Quantum.held_shift hH l) hL
    rw [Quantum.total_shift] at h2
    exact ⟨.layer l P, ⟨hc.2.1, hc.2.2.1, h1⟩, h2⟩

theorem leaves_tail (a : α) (p : Common.Prog C (fun _ => V) β) : ∀ (Ψ : Quantum.Joint C V W K) (R : DB C V),
    Common.Leaves (fun x => x.1.1 = a ∧ Ends x.2.1 p x.1.2 ∧ R.Within x.2.1) (Quantum.recorded
      (_root_.Quantum.after (p.via Quantum.query) fun b => .ret (a, b) : QClosed C V W K (α × β)) Ψ R) := by
  induction p with
  | ret b => exact fun Ψ R D => ⟨rfl, rfl, fun _ _ h => h⟩
  | draw μ k ih => exact fun Ψ R b => leaves_mono (ih b Ψ R) fun x ⟨h1, h2, h3⟩ => ⟨h1, ⟨b, h2⟩, h3⟩
  | ask c k ih =>
    intro Ψ R
    simp only [Common.Prog.via, Quantum.query, call_bind, _root_.Quantum.after, Quantum.recorded] at ih ⊢
    cases hR : R c with
    | some v => exact leaves_mono (ih v Ψ R) fun x ⟨h1, h2, h3⟩ => ⟨h1, ⟨v, h3 _ _ hR, h2⟩, h3⟩
    | none =>
      exact fun v => leaves_mono (ih v _ (R.put c v)) fun x ⟨h1, h2, h3⟩ =>
        ⟨h1, ⟨v, h3 _ _ (Bridge.put_self R c v), h2⟩, fun c' u hu => h3 _ _ (within_put hR v _ _ hu)⟩

theorem leaves_andThen (fin : α → Common.Prog C (fun _ => V) β) (t : QClosed C V W K α) :
    ∀ Ψ R, Common.Leaves (fun x => Ends x.2.1 (fin x.1.1) x.1.2) (Quantum.recorded (Quantum.andThen fin t) Ψ R) := by
  induction t with
  | ret a => exact fun Ψ R => leaves_mono (leaves_tail a (fin a) Ψ R) fun x ⟨h1, h2, _⟩ => h1 ▸ h2
  | draw μ k ih => exact fun Ψ R b => ih b Ψ R
  | ask x k ih =>
    intro Ψ R
    rcases x with x | c
    · exact x.elim
    simp only [Quantum.andThen, Quantum.recorded]
    cases R c with
    | some v => exact ih v Ψ R
    | none => exact fun v => ih v _ _
  | act m op k ih => exact fun Ψ R o => ih o _ R
  | layer l g k ih => exact fun Ψ R => ih _ R

theorem caps_tail (a : α) (p : Common.Prog C (fun _ => V) β) (q d : ℕ) : ∀ m, p.Calls (fun _ => true) m →
    (_root_.Quantum.after (p.via Quantum.query) fun b => .ret (a, b) : QClosed C V W K (α × β)).Caps (·.isRight) ⊤ q d m := by
  induction p with
  | ret b => exact fun _ _ => trivial
  | draw μ k ih => exact fun m h b _ => ih b m (h b)
  | ask c k ih => exact fun m h => ⟨h.1, fun v => ih v _ (h.2 v)⟩

theorem caps_andThen {fin : α → Common.Prog C (fun _ => V) β} {c : ℕ} (hf : ∀ a, (fin a).Calls (fun _ => true) c)
    (t : QClosed C V W K α) : ∀ q d n, t.Caps (·.isRight) ⊤ q d n →
      (Quantum.andThen fin t).Caps (·.isRight) ⊤ q d (n + c) := by
  induction t with
  | ret a => exact fun q d n _ => caps_tail a _ q d _ (Aggregate.calls_mono (hf a) (Nat.le_add_left _ _))
  | draw μ k ih => exact fun q d n h b hb => ih b q d n (h b hb)
  | ask x k ih =>
    refine fun q d n h => ⟨h.1.trans (Nat.le_add_right _ _), fun v => ?_⟩
    rw [Nat.sub_add_comm h.1]
    exact ih v q d _ (h.2 v)
  | act m op k ih => exact fun q d n h => ⟨h.1, fun o => ih o q d n (h.2 o)⟩
  | layer l g k ih => exact fun q d n h => ⟨h.1, h.2.1, h.2.2.1, ih _ _ n h.2.2.2⟩

end Aggregate.Outer
