import SeedEngine.Keyed.Statement.Prf
import Common.Tools.Same
/-! A program that calls a function on keys and labels rarely meets a uniform key. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical
open scoped ENNReal
variable {C L N K α σ : Type} {RC : C → Type} {Y : L → Type} [Fintype K] [Nonempty K] [Fintype N]

/-- The function with the answers g at the labels of keys in S, under the keys k. -/
def planted (F : K → (l : L) → Y l) (key : L → N) (S : Finset N) (k : N → K) (g : (l : L) → Y l) : K → (l : L) → Y l :=
  fun κ l => if key l ∈ S ∧ κ = k (key l) then g l else F κ l

/-- One entry of uniform keys meets a fixed value with chance one over the number of keys. -/
theorem mean_key (a : N) (κ : K) : mean (unif (N → K)) (fun k => ind (κ = k a)) ≤ 1 / Fintype.card K := by
  let e : Equiv.Perm (K × (N → K)) :=
    ⟨fun z => (z.2 a, update z.2 a z.1), fun z => (z.2 a, update z.2 a z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => ind (κ = z.1)
  simp only [mean_unif_prod, mean_const, e, Equiv.coe_fn_mk] at h
  rw [h]
  simp only [eq_comm (a := κ), mean_ind_eq, unif_apply, one_div, le_refl]

/-- The bound on a set of keys that no earlier call has met. -/
theorem guess_on (F : K → (l : L) → Y l) (key : L → N) (S : Finset N) (g : (l : L) → Y l) (h : (c : C) → σ → PMF (RC c × σ))
    {A : Prog (C ⊕ K × L) (Two RC fun y => Y y.2) α} {n : ℕ} (hn : A.Calls Sum.isRight n) (s : σ) {φ : α × σ → ℝ≥0∞}
    (hφ : ∀ r, φ r ≤ 1) (B : (N → K) → Prop) :
    mean (unif (N → K)) (fun k => ind (B k) *
        mean (lawWith h (A.via (answering fun y : K × L => planted F key S k g y.1 y.2)) s) φ) ≤
      mean (unif (N → K)) (fun k => ind (B k)) * mean (lawWith h (A.via (answering fun y : K × L => F y.1 y.2)) s) φ +
        n / Fintype.card K := by
  induction A using Prog.induction_do generalizing n s B with
  | hp a =>
    simp only [via_pure, mean_lawWith_pure, mean_mul_const]
    exact le_self_add
  | hs β p f ih =>
    simp only [via_bind, via_sample, mean_lawWith_sample_seq, ← mean_mul]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun b _ => by simpa only [mean_mul] using ih b (hn b) s B
  | hc x f ih =>
    rcases x with c | ⟨κ, l⟩
    · simp only [via_bind, via_call, answering, mean_lawWith_call_seq, ← mean_mul]
      rw [mean_comm, ← mean_add_const]
      exact mean_mono _ fun r _ => by simpa only [mean_mul] using ih (n := n) r.1 (hn.2 r.1) r.2 B
    · simp only [via_bind, via_call, answering, pure_bind]
      obtain ⟨h₁, h₂⟩ := hn
      simp only [Sum.isRight_inr, Bool.toNat_true] at h₁ h₂
      have step := ih (F κ l) (h₂ _) s fun k => B k ∧ ¬ κ = k (key l)
      have split : ((n : ℝ≥0∞) / Fintype.card K) = ((n - 1 : ℕ) : ℝ≥0∞) / Fintype.card K + 1 / Fintype.card K := by
        rw [← ENNReal.add_div, ← Nat.cast_succ, show (n - 1).succ = n by omega]
      rw [split, ← add_assoc]
      refine le_trans ?_ (add_le_add (step.trans (add_le_add_left (mul_le_mul_left
        (mean_ind_mono _ fun k _ hk => hk.1) _) _)) (mean_key (key l) κ))
      rw [← mean_add]
      refine mean_mono _ fun k _ => ?_
      by_cases hk : κ = k (key l)
      · rw [ind_pos hk]
        refine le_add_left ?_
        exact mul_le_one' (ind_le_one _) (mean_le_one _ hφ)
      · rw [planted, if_neg fun e => hk e.2, ind_congr (and_iff_left hk)]
        exact le_self_add

/-- Each call meets the planted points with chance one over the number of keys. -/
theorem guess (F : K → (l : L) → Y l) (key : L → N) (S : Finset N) (g : (l : L) → Y l) (h : (c : C) → σ → PMF (RC c × σ))
    {A : Prog (C ⊕ K × L) (Two RC fun y => Y y.2) α} {n : ℕ} (hn : A.Calls Sum.isRight n) (s : σ) {φ : α × σ → ℝ≥0∞}
    (hφ : ∀ r, φ r ≤ 1) :
    mean (unif (N → K)) (fun k => mean (lawWith h (A.via (answering fun y : K × L => planted F key S k g y.1 y.2)) s) φ) ≤
      mean (lawWith h (A.via (answering fun y : K × L => F y.1 y.2)) s) φ + n / Fintype.card K := by
  simpa only [ind_true, one_mul, mean_const] using guess_on F key S g h hn s hφ fun _ => True

omit [Fintype K] [Nonempty K] [Fintype N] in
/-- A uniform function with uniform answers planted under any keys is uniform, and it holds these answers. -/
theorem mean_planted [Fintype L] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [i : Fintype ((l : L) → Y l)]
    [i' : Fintype (K → (l : L) → Y l)] (key : L → N) (S : Finset N) (k : N → K) (φ : (K → (l : L) → Y l) → ℝ≥0∞) :
    mean (unif (K → (l : L) → Y l)) φ =
      mean (unif (K → (l : L) → Y l)) fun F => mean (unif ((l : L) → Y l)) fun g => φ (planted F key S k g) := by
  let swap (z : (K → (l : L) → Y l) × ((l : L) → Y l)) : (K → (l : L) → Y l) × ((l : L) → Y l) :=
    (planted z.1 key S k z.2, fun l => if key l ∈ S then z.1 (k (key l)) l else z.2 l)
  have inv : Involutive swap := fun z => by
    refine Prod.ext ?_ ?_
    · funext κ l
      by_cases e : key l ∈ S ∧ κ = k (key l)
      · simp [swap, planted, e.1, e.2]
      · simp only [swap, planted, if_neg e]
    · funext l
      by_cases e : key l ∈ S <;> simp [swap, planted, e]
  have h := mean_unif_equiv inv.toPerm fun z => φ z.1
  simp only [mean_unif_prod, mean_const, Involutive.coe_toPerm] at h
  exact h.symm

end SeedEngine.Keyed.Proof
