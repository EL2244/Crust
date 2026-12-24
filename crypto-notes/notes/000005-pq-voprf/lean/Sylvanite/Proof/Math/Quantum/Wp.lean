import Sylvanite.Spec.Lemmas.Math.Quantum.Wp
import Sylvanite.Proof.Math.Quantum.Rt
/-! The calculus of Kraus programs. -/
open ENNReal
namespace Sylvanite.Quantum
variable {B : Type} [Fintype B] {α β X σ : Type} {RX : X → Type}

section
omit [Fintype B]

/-! ### `Always` and `wp` -/

@[simp] theorem always_pure (a : α) (P) (ψ : Vec B) : Always (.pure a) P ψ ↔ P a ψ := Iff.rfl
theorem Always.and {m : KProg B α} {P P' : α → Vec B → Prop} {ψ} (h : Always m P ψ)
    (h' : Always m P' ψ) : Always m (fun a φ => P a φ ∧ P' a φ) ψ := by
  induction m generalizing ψ with
  | pure a => exact ⟨h, h'⟩
  | query i k ih => exact fun j => ih j (h j) (h' j)
  | sample p k ih => exact fun b hb => ih b (h b hb) (h' b hb)
theorem always_coin (p : PMF α) (P) (ψ : Vec B) :
    Always (Comp.coin p) P ψ ↔ ∀ a ∈ p.support, P a ψ := Iff.rfl
/-- An invariant indexed by the weight spent holds after a simulated run of a computation of bounded cost. -/
theorem Always.sim_cost {h : ∀ x, σ → KProg B (RX x × σ)} {Inv : ℕ → σ → Vec B → Prop} {w : X → ℕ}
    (mono : ∀ t t' s ψ, t ≤ t' → Inv t s ψ → Inv t' s ψ)
    (inv : ∀ t x s ψ, Inv t s ψ → Always (h x s) (fun o => Inv (t + w x) o.2) ψ)
    {c : Comp X RX α} {n : ℕ} (hc : c.Cost w n) {t s ψ} (h0 : Inv t s ψ) :
    Always (c.sim h s) (fun o => Inv (t + n) o.2) ψ := by
  induction hc generalizing t s ψ with
  | pure a n => exact mono _ _ _ _ (Nat.le_add_right ..) h0
  | query x k n _ ih =>
    exact (always_bind ..).2 ((inv t x s ψ h0).mono fun o φ ho => add_assoc t _ _ ▸ ih _ ho)
  | sample p k n _ ih => exact fun b _ => ih b h0

theorem wp_tsum {ι : Type} (m : KProg B α) (f : ι → α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun a φ => ∑' i, f i a φ) ψ = ∑' i, wp m (f i) ψ := by
  induction m generalizing ψ with
  | pure a => rfl
  | query i k ih =>
    simp only [wp_query, ih]
    rw [← tsum_fintype (L := .unconditional _), ENNReal.tsum_comm]; simp only [tsum_fintype]
  | sample p k ih =>
    simp only [wp_sample, ih, Ex, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem wp_sum {ι : Type} [Fintype ι] (m : KProg B α) (f : ι → α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun a φ => ∑ i, f i a φ) ψ = ∑ i, wp m (f i) ψ := by
  simpa only [tsum_fintype] using wp_tsum m f ψ
theorem wp_Ex (m : KProg B α) (p : PMF β) (f : β → α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun a φ => Ex p fun b => f b a φ) ψ = Ex p fun b => wp m (f b) ψ := by
  simp only [Ex, wp_tsum, wp_const_mul]

theorem rt_wp_le₃ {m : KProg B α} {f g e e' : α → Vec B → ℝ≥0∞} {ψ}
    (h : Always m (fun a φ => rt (f a φ) ≤ rt (g a φ) + rt (e a φ) + rt (e' a φ)) ψ) :
    rt (wp m f ψ) ≤ rt (wp m g ψ) + rt (wp m e ψ) + rt (wp m e' ψ) := by
  refine (rt_wp_le (g := fun a φ => (rt (g a φ) + rt (e a φ)) ^ 2) (e := e')
    (h.mono fun a φ h => by rwa [rt_of_sq])).trans ?_
  gcongr
  exact rt_wp_le (.of_forall _ (fun a φ => (rt_of_sq _).le) _)

end

theorem Eff.ne_top {f : Vec B → ℝ≥0∞} (h : Eff f) (ψ) : f ψ ≠ ∞ :=
  ne_top_of_le_ne_top (nsq_ne_top ψ) (h.le ψ)
end Sylvanite.Quantum
