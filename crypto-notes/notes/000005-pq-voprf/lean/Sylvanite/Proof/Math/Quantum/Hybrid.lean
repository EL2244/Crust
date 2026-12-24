import Sylvanite.Spec.Lemmas.Math.Quantum.Hybrid
import Sylvanite.Proof.Math.Quantum.Wp
/-! Deviations in amplitude and the hybrid lemmas. -/
open ENNReal
namespace Sylvanite.Quantum
variable {B : Type} [Fintype B] {α β X σ : Type} {RX : X → Type}

namespace Dev
variable {m m' m'' : KProg B α} {ψ : Vec B} {d d' : ℝ≥0∞}

theorem refl (m : KProg B α) (ψ d) : Dev m m ψ d := fun _ _ => le_self_add
theorem of_le (h : ∀ f : α → Vec B → ℝ≥0∞, (∀ a, Eff (f a)) → wp m f ψ ≤ wp m' f ψ) (d) :
    Dev m m' ψ d := fun f hf => (rt_mono (h f hf)).trans le_self_add
theorem bind_left (h : Dev m m' ψ d) {k : α → KProg B β} (hk : ∀ a, Sub (k a)) :
    Dev (m >>= k) (m' >>= k) ψ d := fun f hf => by
  rw [wp_bind, wp_bind]; exact h _ fun a => Eff.wp (hk a) hf
theorem map (h : Dev m m' ψ d) (g : α → β) : Dev (g <$> m) (g <$> m') ψ d :=
  h.bind_left fun _ => .pure _
/-- A deviation of `d` at `φ` gives a deviation at `ψ` of `d` plus twice the distance from `ψ` to `φ`. -/
theorem of_near (hm : Sub m) (hm' : Sub m') {φ : Vec B} (h : Dev m m' φ d) :
    Dev m m' ψ (d + 2 * rt (nsq (ψ - φ))) := fun f hf => by
  have h1 := (Eff.wp hm hf).lip_sub ψ φ
  have h2 := (Eff.wp hm' hf).lip_sub φ ψ
  rw [← neg_sub, nsq_neg] at h2
  calc _ ≤ _ := h1
    _ ≤ (rt (wp m' f ψ) + rt (nsq (ψ - φ)) + d) + rt (nsq (ψ - φ)) := by
        gcongr; exact (h f hf).trans (by gcongr)
    _ = _ := by ring
theorem apply (K K' : Lin B) (ψ) : Dev (apply K) (apply K') ψ (rt (nsq (K ψ - K' ψ))) :=
  fun f hf => by rw [wp_apply, wp_apply]; exact (hf ()).lip_sub _ _
end Dev

variable {h h' : ∀ x, σ → KProg B (RX x × σ)}

theorem rt_step {e t : ℝ≥0∞} {w n : ℕ} (he : w = 0 → e = 0) :
    rt e + rt (n * t) ≤ rt ((w + n : ℕ) * (e + t)) := by
  rw [Nat.cast_add]
  refine le_trans ?_ (rt_mul_add_le _ _ _ _)
  gcongr
  rcases Nat.eq_zero_or_pos w with h0 | h0
  · simp [he h0]
  · exact rt_mono (le_mul_of_one_le_left' (by exact_mod_cast h0))

/-- The hybrid lemma with two kinds of deviation, of which a path meets at most `n₁` and `n₂`.
The squared deviations are summed along the run of `h'`. Both directions. -/
theorem hybrid_tot₂ (hh : ∀ x s, Sub (h x s)) (Inv : σ → Vec B → Prop) (w₁ w₂ : X → ℕ)
    (e₁ e₂ : X → σ → Vec B → ℝ≥0∞) (he₁ : ∀ x s ψ, w₁ x = 0 → e₁ x s ψ = 0)
    (he₂ : ∀ x s ψ, w₂ x = 0 → e₂ x s ψ = 0)
    (inv : ∀ x s ψ, Inv s ψ → Always (h' x s) (fun o => Inv o.2) ψ)
    {c : Comp X RX α} {n₁ n₂ : ℕ} (h₁ : c.Cost w₁ n₁) (h₂ : c.Cost w₂ n₂)
    {f : α × σ → Vec B → ℝ≥0∞} (hf : ∀ a, Eff (f a)) {s ψ} (h0 : Inv s ψ) :
    ((∀ x s ψ, Inv s ψ → Dev (h x s) (h' x s) ψ (rt (e₁ x s ψ) + rt (e₂ x s ψ))) →
      rt (wp (c.sim h s) f ψ) ≤ rt (wp (c.sim h' s) f ψ) + rt (n₁ * tot h' e₁ c s ψ) +
        rt (n₂ * tot h' e₂ c s ψ)) ∧
    ((∀ x s ψ, Inv s ψ → Dev (h' x s) (h x s) ψ (rt (e₁ x s ψ) + rt (e₂ x s ψ))) →
      rt (wp (c.sim h' s) f ψ) ≤ rt (wp (c.sim h s) f ψ) + rt (n₁ * tot h' e₁ c s ψ) +
        rt (n₂ * tot h' e₂ c s ψ)) := by
  induction c generalizing n₁ n₂ s ψ with
  | pure a => exact ⟨fun _ => le_self_add.trans le_self_add, fun _ => le_self_add.trans le_self_add⟩
  | sample p k ih =>
    have three : ∀ {F G E E' : _ → ℝ≥0∞}, (∀ b, rt (F b) ≤ rt (G b) + rt (n₁ * E b) + rt (n₂ * E' b)) →
        rt (Ex p F) ≤ rt (Ex p G) + rt (n₁ * Ex p E) + rt (n₂ * Ex p E') := fun {F G E E'} H => by
      rw [← ex_const_mul, ← ex_const_mul]
      exact rt_wp_le₃ (B := B) (m := Comp.coin p) (f := fun b _ => F b) (g := fun b _ => G b)
        (e := fun b _ => n₁ * E b) (e' := fun b _ => n₂ * E' b) (ψ := ψ) fun b _ => H b
    exact ⟨fun d => three fun b => (ih b (cost_of_sample h₁ b) (cost_of_sample h₂ b) h0).1 d,
      fun d => three fun b => (ih b (cost_of_sample h₁ b) (cost_of_sample h₂ b) h0).2 d⟩
  | query x k ih =>
    obtain ⟨m₁, rfl, k₁⟩ := cost_of_query h₁
    obtain ⟨m₂, rfl, k₂⟩ := cost_of_query h₂
    have hE : ∀ o : RX x × σ, Eff (wp ((k o.1).sim h o.2) f) := fun o => .wp (.sim hh _ _) hf
    have s₁ := rt_step (t := wp (h' x s) (fun o φ => tot h' e₁ (k o.1) o.2 φ) ψ) (n := m₁)
      (he₁ x s ψ)
    have s₂ := rt_step (t := wp (h' x s) (fun o φ => tot h' e₂ (k o.1) o.2 φ) ψ) (n := m₂)
      (he₂ x s ψ)
    simp only [wp_sim_query, tot]
    refine ⟨fun d => ?_, fun d => ?_⟩
    · have a := rt_wp_le₃ ((inv x s ψ h0).mono fun o φ ho => (ih o.1 (k₁ _) (k₂ _) ho).1 d)
      rw [wp_const_mul, wp_const_mul] at a
      refine (d x s ψ h0 _ hE).trans ((add_le_add_left a _).trans ?_)
      refine le_of_eq_of_le ?_ (add_le_add (add_le_add_right s₁ _) s₂); ring
    · have a := rt_wp_le₃ ((inv x s ψ h0).mono fun o φ ho => (ih o.1 (k₁ _) (k₂ _) ho).2 d)
      rw [wp_const_mul, wp_const_mul] at a
      refine a.trans ((add_le_add_left (add_le_add_left (d x s ψ h0 _ hE) _) _).trans ?_)
      refine le_of_eq_of_le ?_ (add_le_add (add_le_add_right s₁ _) s₂); ring

/-- The hybrid lemma. The handlers differ at most `n` times on a path; the squared deviations are
summed along the run of `h'`. Both directions. -/
theorem hybrid_tot (hh : ∀ x s, Sub (h x s)) (Inv : σ → Vec B → Prop) (w : X → ℕ)
    (e : X → σ → Vec B → ℝ≥0∞) (he : ∀ x s ψ, w x = 0 → e x s ψ = 0)
    (inv : ∀ x s ψ, Inv s ψ → Always (h' x s) (fun o => Inv o.2) ψ)
    {c : Comp X RX α} {n : ℕ} (hc : c.Cost w n) {f : α × σ → Vec B → ℝ≥0∞} (hf : ∀ a, Eff (f a))
    {s ψ} (h0 : Inv s ψ) :
    ((∀ x s ψ, Inv s ψ → Dev (h x s) (h' x s) ψ (rt (e x s ψ))) →
      rt (wp (c.sim h s) f ψ) ≤ rt (wp (c.sim h' s) f ψ) + rt (n * tot h' e c s ψ)) ∧
    ((∀ x s ψ, Inv s ψ → Dev (h' x s) (h x s) ψ (rt (e x s ψ))) →
      rt (wp (c.sim h' s) f ψ) ≤ rt (wp (c.sim h s) f ψ) + rt (n * tot h' e c s ψ)) := by
  simpa using hybrid_tot₂ hh Inv w (fun _ => 0) e (fun _ _ _ => 0) he (fun _ _ _ _ => rfl) inv hc
    (Comp.Cost.zero c) hf h0

/-- The hybrid lemma with worst-case deviations of two kinds, and an invariant indexed by the
weight `w` spent so far. -/
theorem hybrid_budget (hh : ∀ x s, Sub (h x s)) (hh' : ∀ x s, Sub (h' x s))
    (Inv : ℕ → σ → Vec B → Prop) (w w₁ w₂ : X → ℕ) (d₁ d₂ : ℝ≥0∞) (T₀ : ℕ)
    (inv : ∀ t x s ψ, t + w x ≤ T₀ → Inv t s ψ → Always (h' x s) (fun o => Inv (t + w x) o.2) ψ)
    {c : Comp X RX α} {T n₁ n₂ : ℕ} (hc : c.Cost w T) (h₁ : c.Cost w₁ n₁) (h₂ : c.Cost w₂ n₂)
    {f : α × σ → Vec B → ℝ≥0∞} (hf : ∀ a, Eff (f a)) {t s ψ} (ht : t + T ≤ T₀) (h0 : Inv t s ψ) :
    ((∀ t x s ψ, t + w x ≤ T₀ → Inv t s ψ →
        Dev (h x s) (h' x s) ψ ((w₁ x * d₁ + w₂ x * d₂) * rt (nsq ψ))) →
      rt (wp (c.sim h s) f ψ) ≤ rt (wp (c.sim h' s) f ψ) + (n₁ * d₁ + n₂ * d₂) * rt (nsq ψ)) ∧
    ((∀ t x s ψ, t + w x ≤ T₀ → Inv t s ψ →
        Dev (h' x s) (h x s) ψ ((w₁ x * d₁ + w₂ x * d₂) * rt (nsq ψ))) →
      rt (wp (c.sim h' s) f ψ) ≤ rt (wp (c.sim h s) f ψ) + (n₁ * d₁ + n₂ * d₂) * rt (nsq ψ)) := by
  induction c generalizing T n₁ n₂ t s ψ with
  | pure a => exact ⟨fun _ => le_self_add, fun _ => le_self_add⟩
  | sample p k ih =>
    have := fun b => ih b (cost_of_sample hc b) (cost_of_sample h₁ b) (cost_of_sample h₂ b) ht h0
    exact ⟨fun d => rt_Ex_le_add p fun b _ => (this b).1 d,
      fun d => rt_Ex_le_add p fun b _ => (this b).2 d⟩
  | query x k ih =>
    obtain ⟨T', rfl, k₀⟩ := cost_of_query hc
    obtain ⟨m₁, rfl, k₁⟩ := cost_of_query h₁
    obtain ⟨m₂, rfl, k₂⟩ := cost_of_query h₂
    have hE : ∀ o : RX x × σ, Eff (wp ((k o.1).sim h o.2) f) := fun o => .wp (.sim hh _ _) hf
    have ht' : t + w x ≤ T₀ := by omega
    have := fun (o : RX x × σ) φ (ho : Inv (t + w x) o.2 φ) =>
      ih o.1 (k₀ _) (k₁ _) (k₂ _) (by omega) ho
    simp only [wp_sim_query]
    refine ⟨fun d => ?_, fun d => ?_⟩
    · have a := rt_wp_le_mul (hh' x s) ((inv t x s ψ ht' h0).mono fun o φ ho => (this o φ ho).1 d)
      refine (d t x s ψ ht' h0 _ hE).trans ((add_le_add_left a _).trans_eq ?_)
      push_cast; ring
    · have a := rt_wp_le_mul (hh' x s) ((inv t x s ψ ht' h0).mono fun o φ ho => (this o φ ho).2 d)
      refine a.trans ((add_le_add_left (d t x s ψ ht' h0 _ hE) _).trans_eq ?_)
      push_cast; ring

/-- A potential bounds the sum of the deviations. -/
theorem tot_le (hh : ∀ x s, Sub (h x s)) (Inv : σ → Vec B → Prop) (w : X → ℕ) (a : ℝ≥0∞)
    (e : X → σ → Vec B → ℝ≥0∞) (Φ : σ → Vec B → ℝ≥0∞)
    (step : ∀ x s ψ, Inv s ψ → Always (h x s) (fun o => Inv o.2) ψ ∧
      e x s ψ + wp (h x s) (fun o => Φ o.2) ψ ≤ Φ s ψ + w x * a * nsq ψ)
    {c : Comp X RX α} {n : ℕ} (hc : c.Cost w n) {s ψ} (h0 : Inv s ψ) :
    tot h e c s ψ ≤ Φ s ψ + n * a * nsq ψ := by
  induction hc generalizing s ψ with
  | pure a n => exact zero_le
  | sample p k n _ ih => exact ex_le_of_le p fun b _ => ih b h0
  | query x k n _ ih =>
    obtain ⟨i, st⟩ := step x s ψ h0
    have a1 := wp_mono_always (i.mono fun o φ ho => ih o.1 ho)
    rw [wp_add] at a1
    calc tot h e (.query x k) s ψ
        ≤ e x s ψ + (wp (h x s) (fun o => Φ o.2) ψ + n * a * nsq ψ) :=
          add_le_add_right (a1.trans (add_le_add_right (wp_mul_nsq_le (hh x s) _ ψ) _)) _
      _ ≤ Φ s ψ + w x * a * nsq ψ + n * a * nsq ψ := by rw [← add_assoc]; gcongr
      _ = _ := by push_cast; ring

/-- A worst-case bound on each deviation bounds their sum. -/
theorem tot_le_mul (hh : ∀ x s, Sub (h x s)) (Inv : σ → Vec B → Prop) (w : X → ℕ) (a : ℝ≥0∞)
    (e : X → σ → Vec B → ℝ≥0∞)
    (step : ∀ x s ψ, Inv s ψ → Always (h x s) (fun o => Inv o.2) ψ ∧ e x s ψ ≤ w x * a * nsq ψ)
    {c : Comp X RX α} {n : ℕ} (hc : c.Cost w n) {s ψ} (h0 : Inv s ψ) :
    tot h e c s ψ ≤ n * a * nsq ψ := by
  simpa using tot_le hh Inv w a e (fun _ _ => 0) (by simpa using step) hc h0

section
omit [Fintype B]

theorem tot_const_mul (a : ℝ≥0∞) (e : X → σ → Vec B → ℝ≥0∞) (c : Comp X RX α) (s ψ) :
    tot h (fun x s ψ => a * e x s ψ) c s ψ = a * tot h e c s ψ := by
  induction c generalizing s ψ with
  | pure a => simp [tot]
  | sample p k ih => simp only [tot, ih, mul_left_comm _ a, ENNReal.tsum_mul_left]
  | query x k ih => simp only [tot, ih, wp_const_mul, mul_add]

theorem tot_bind (e : X → σ → Vec B → ℝ≥0∞) (c : Comp X RX α) (k : α → Comp X RX β) (s ψ) :
    tot h e (c >>= k) s ψ =
      tot h e c s ψ + wp (c.sim h s) (fun o φ => tot h e (k o.1) o.2 φ) ψ := by
  induction c generalizing s ψ with
  | pure a => simp [tot]
  | sample p k' ih =>
    simp only [Comp.sample_bind, tot, ih, mul_add, ENNReal.tsum_add, wp_sim_sample, Ex]
  | query x k' ih => simp only [Comp.query_bind, tot, ih, wp_add, wp_sim_query, add_assoc]

end

end Sylvanite.Quantum
