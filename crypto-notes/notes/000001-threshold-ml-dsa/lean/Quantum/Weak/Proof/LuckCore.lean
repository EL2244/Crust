import Quantum.Weak.Proof.LuckBase
/-! # The search under weak tests: the induction on the adversary's tree -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M M_op M_shift M_measure measure measure_keeps pr ind part_eq wsum_sum)
open scoped ENNReal
variable {Q G α β γ σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)

/-- The tested run under h and the untested run under h₀, which agree off hit: the weight of the first, scaled by
(1 - w²)/2, is at most their distance plus 2 (1 + w)/(1 - w) times the weight of the second. -/
theorem luck_core {h h₀ : (x : Q) → σ → Prog G RG (R x × σ)} {hit halt : σ → Q → Prop} (ag : ∀ s x, ¬ hit s x → h₀ x s = h x s)
    (hh : ∀ s x, hit s x → halt s x)
    {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) {t : Tree S Q R α} {o c q d n} (ht : t.Caps c (Law.Plain o · 1) q d n) (u v : S.Basis → ℂ) (s e) :
    .ofReal ((1 - w ^ 2) / 2) * wt E val h hit halt w t v s e ≤
      .ofReal (mass (v - u)) + .ofReal (2 * (1 + w) / (1 - w)) * wt E val h₀ hit halt 1 t u s e := by
  have c1 : 0 ≤ (1 - w ^ 2) / 2 := by nlinarith
  have c2 : 0 ≤ 2 * (1 + w) / (1 - w) := div_nonneg (by linarith) (by linarith)
  induction t generalizing q d n u v s e with
  | ret a => simp [wt]
  | draw p k ih =>
    simp only [wt, ← wsum_mul]
    rw [← psum_const p (.ofReal (mass (v - u))), ← wsum_add]
    exact wsum_le fun y hy => ih y (ht y hy) u v s e
  | ask x k ih =>
    by_cases a : halt s x
    · simp [wt, a]
    · simp only [wt, a, if_false]
      have b : ¬ hit s x := fun b => a (hh s x b)
      rw [ag s x b, ← wsum_mul, ← wsum_mul, ← psum_const (lawWith E (h x s) e) (.ofReal (mass (v - u))), ← wsum_add]
      exact wsum_le fun r _ => ih r.1.1 (ht.2 r.1.1) u v r.1.2 r.2
  | act m op k ih =>
    simp only [wt, Finset.mul_sum]
    have := ofReal_op ht.1 zero_le_one v u
    simp only [one_mul] at this
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      have := ih i (ht.2 i) (op i *ᵥ u) (op i *ᵥ v) s e
      rwa [show op i *ᵥ v - op i *ᵥ u = op i *ᵥ (v - u) from (mulVec_sub _ _ _).symm] at this ⊢
  | layer l f k ih =>
    simp only [wt, scale_one]
    rw [mul_add, mul_add]
    set P : (Fin S.K → S.X) → Prop := fun y => ∃ i ∈ l, Asks (hit s) (f (y i))
    have same : ∀ y, ¬ P y → ∀ i ∈ l, adds val h f s e (y i) = adds val h₀ f s e (y i) := fun y hy i hi => by
      simp only [adds, serve_congr (fun x hx => ag s x hx) (ht.1 (y i)) fun a => hy ⟨i, hi, a⟩]
    have gap := layer_gap h0 h1 P l (adds val h f s e) (adds val h₀ f s e) same u v
    have ihk := ih ht.2.2.2 (shift l (adds val h₀ f s e) u) (shift l (adds val h f s e) (scale w (Meets (hit s) l f) v)) s e
    have gE : ENNReal.ofReal (mass (shift l (adds val h f s e) (scale w (Meets (hit s) l f) v) - shift l (adds val h₀ f s e) u)) +
        .ofReal ((1 - w ^ 2) / 2) * M (cut (Meets (hit s) l f) v) ≤
        .ofReal (mass (v - u)) + .ofReal (2 * (1 + w) / (1 - w)) * M (cut (Meets (hit s) l f) u) := by
      simp only [M]
      rw [← ENNReal.ofReal_mul c1, ← ENNReal.ofReal_mul c2, ← ENNReal.ofReal_add (mass_nonneg _) (mul_nonneg c1 (mass_nonneg _)),
        ← ENNReal.ofReal_add (mass_nonneg _) (mul_nonneg c2 (mass_nonneg _))]
      exact ENNReal.ofReal_le_ofReal gap
    calc .ofReal ((1 - w ^ 2) / 2) * M (cut (Meets (hit s) l f) v) +
          .ofReal ((1 - w ^ 2) / 2) * wt E val h hit halt w k (shift l (adds val h f s e) (scale w (Meets (hit s) l f) v)) s e
        ≤ .ofReal ((1 - w ^ 2) / 2) * M (cut (Meets (hit s) l f) v) +
          (.ofReal (mass (shift l (adds val h f s e) (scale w (Meets (hit s) l f) v) - shift l (adds val h₀ f s e) u)) +
            .ofReal (2 * (1 + w) / (1 - w)) * wt E val h₀ hit halt 1 k (shift l (adds val h₀ f s e) u) s e) := add_le_add le_rfl ihk
      _ ≤ _ := by
        rw [← add_assoc, add_comm (ENNReal.ofReal ((1 - w ^ 2) / 2) * _), ← add_assoc]
        exact add_le_add gE le_rfl

variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β)
theorem caps_weak (hit stop : σ → Q → Prop) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {t : Tree S Q R α} {c ok ok' q d n}
    (ht : t.Caps c ok q d n) (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (s) :
    (weak h fin hit stop w t s).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n with
  | ret a => exact caps_after_none fun _ => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    rw [weak]; split_ifs
    · trivial
    · trivial
    · exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih =>
    refine ⟨trial_keeps h0 h1 _, fun i => ?_⟩
    match i with
    | 0 => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
    | 1 => trivial
theorem caps_sample (hit stop : σ → Q → Prop) {t : Tree S Q R α} {c ok ok' q d n} (ht : t.Caps c ok q d n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (s i) : (sample h hit stop t s i).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n i with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s i
  | ask x k ih =>
    rw [sample]; split_ifs
    · trivial
    · exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2 i
  | act m op k ih => exact ⟨ht.1, fun j => ih j (ht.2 j) s i⟩
  | layer l f k ih =>
    rw [sample]; split
    · exact ⟨measure_keeps, fun _ => trivial⟩
    · exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s _⟩

theorem fm_sample_layer (hit stop : σ → Q → Prop) (l f) (k : Tree S Q R α) (s i ψ e) (mine : σ → Q → Prop) :
    fm E val (sample h hit stop (.layer l f k) s (i + 1)) (met mine) ψ e =
      fm E val (sample h hit stop k s i) (met mine) (shift l (adds val h f s e) ψ) e := by
  rw [sample, if_neg (Nat.succ_ne_zero i)]; rfl
/-- The weight of the untested run is at most the sum over layers of the chance that the measured inputs meet the set. -/
theorem wt_le_sample (hit stop : σ → Q → Prop) {T : Tree S Q R α} {c ok q d n} (hc : T.Caps c ok q d n) (ψ s e) :
    wt E val h hit (fun s x => hit s x ∨ stop s x) 1 T ψ s e ≤
      ∑ i ∈ Finset.range d, fm E val (sample h hit stop T s i) (met hit) ψ e := by
  induction T generalizing q d n ψ s e with
  | ret a => exact zero_le
  | draw p k ih => simp only [wt, sample, fm_draw, ← wsum_sum]; exact wsum_le fun y hy => ih y (hc y hy) ψ s e
  | ask x k ih =>
    by_cases r : hit s x ∨ stop s x
    · simp [wt, r]
    · simp only [wt, sample, r, if_false, fm_after, ← wsum_sum]
      exact wsum_le fun y _ => ih _ (hc.2 _) ψ _ _
  | act m op k ih => simp only [wt, sample, fm_act]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun o _ => ih o (hc.2 o) _ s e
  | layer l f k ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc.2.2.1
    rw [Finset.sum_range_succ', wt, add_comm, scale_one]
    refine add_le_add ((ih hc.2.2.2 _ s e).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))) ?_
    · rw [fm_sample_layer]
    · rw [M, mass_cut, ← part_eq]
      simp only [sample, if_true, fm_act, fm_ret, M_measure, Textbook.part, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ (Fintype.equivFin S.Basis z).castSucc))
      by_cases hz : Meets (hit s) l f z
      · obtain ⟨u, hu, x, k', e', hx⟩ := id hz
        rw [met, ind, if_pos hz, ind, if_pos ⟨_, rfl, x, ⟨z, rfl, u, hu, x, k', e', rfl⟩, hx⟩, ind, if_pos rfl, one_mul, one_mul]
      · rw [ind, if_neg hz, zero_mul]; exact zero_le

theorem fm_weak_layer {w : ℝ} (hw : w ^ 2 ≤ 1) (hit stop : σ → Q → Prop) (l f) (k : Tree S Q R α) (s φ ψ e) :
    fm E val (weak h fin hit stop w (.layer l f k) s) φ ψ e =
      fm E val (weak h fin hit stop w k s) φ (shift l (adds val h f s e) (scale w (Meets (hit s) l f) ψ)) e +
      φ (.found true) * (.ofReal (1 - w ^ 2) * M (cut (Meets (hit s) l f) ψ)) := by
  rw [weak, fm_act, Fin.sum_univ_two, trial_zero, fm_ret, M_trial_one w hw]; rfl
/-- Classical finds of the tested run under h against those of the untested run under h₀, at any pass w. -/
theorem calls_core {h₀ : (x : Q) → σ → Prog G RG (R x × σ)} {hit stop : σ → Q → Prop} (ag : ∀ s x, ¬ hit s x → h₀ x s = h x s)
    {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {τ : ℝ} (hτ : 0 < τ) (t : Tree S Q R α) :
    ∀ {c o q d n} (u v : S.Basis → ℂ) (s e) (x : ℝ), 0 < x → t.Caps c (Law.Plain o · 1) q d n →
    fm E val (weak h fin hit stop w t s) (isFound false) v e ≤
      .ofReal (1 + τ) * fm E val (weak h₀ fin hit stop 1 t s) (isFound false) u e +
      .ofReal (1 + 1 / τ) * (.ofReal ((x + d) / x * mass (v - u)) +
        .ofReal (4 * (x + d)) * wt E val h₀ hit (fun s x => hit s x ∨ stop s x) 1 t u s e) := by
  have hw : w ^ 2 ≤ 1 := by nlinarith
  induction t with
  | ret a =>
    intro c o q d n u v s e x hx _
    simp [weak, fm_after, fm_ret]
  | draw p k ih =>
    intro c o q d n u v s e x hx hc
    simp only [weak, wt, fm_draw]
    rw [← psum_const p (ENNReal.ofReal ((x + d) / x * mass (v - u)))]
    simp only [← wsum_mul, ← wsum_add]
    exact wsum_le fun y hy => ih y u v s e x hx (hc y hy)
  | ask y k ih =>
    intro c o q d n u v s e x hx hc
    by_cases a : hit s y
    · simp only [weak, wt, a, if_true, true_or, fm_ret, isFound_found, if_true, one_mul, mul_zero, add_zero]
      refine (linear_M u v hτ).trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
      have f := far v u hx d 0
      rw [add_zero] at f
      unfold M at f ⊢
      rwa [mass_sub_comm u v]
    · by_cases b : stop s y
      · simp [weak, a, b, fm_ret]
      · simp only [weak, wt, a, b, if_false, or_self, fm_after, ag s y a]
        set p := lawWith E (h y s) e
        rw [← psum_const p (ENNReal.ofReal ((x + d) / x * mass (v - u)))]
        simp only [← wsum_mul, ← wsum_add]
        exact wsum_le fun r _ => ih _ u v _ _ x hx (hc.2 _)
  | act m op k ih =>
    intro c o q d n u v s e x hx hc
    have p : 0 ≤ (x + d) / x := by positivity
    simp only [weak, wt, fm_act]
    calc _ ≤ ∑ i, (.ofReal (1 + τ) * fm E val (weak h₀ fin hit stop 1 (k i) s) (isFound false) (op i *ᵥ u) e +
          .ofReal (1 + 1 / τ) * (.ofReal ((x + d) / x * mass (op i *ᵥ v - op i *ᵥ u)) +
            .ofReal (4 * (x + d)) * wt E val h₀ hit (fun s x => hit s x ∨ stop s x) 1 (k i) (op i *ᵥ u) s e)) :=
          Finset.sum_le_sum fun i _ => by
            have := ih i (op i *ᵥ u) (op i *ᵥ v) s e x hx (hc.2 i); exact this
      _ = _ := by rw [ofReal_op hc.1 p v u]; simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  | layer l f k ih =>
    intro c o q d n u v s e x hx hc
    set P : (Fin S.K → S.X) → Prop := fun y => ∃ i ∈ l, Asks (hit s) (f (y i))
    have same : ∀ y, ¬ P y → ∀ i ∈ l, adds val h f s e (y i) = adds val h₀ f s e (y i) := fun y hy i hi => by
      simp only [adds, serve_congr (fun x hx => ag s x hx) (hc.1 (y i)) fun a => hy ⟨i, hi, a⟩]
    have key := ih (shift l (adds val h₀ f s e) u) (shift l (adds val h f s e) (scale w (Meets (hit s) l f) v)) s e (x + 1)
      (by linarith) hc.2.2.2
    have hd : x + 1 + ((d - 1 : ℕ) : ℝ) = x + d := by rw [Nat.cast_sub hc.2.2.1]; push_cast; ring
    rw [hd] at key
    have st := step_dist h0 h1 P l (adds val h f s e) (adds val h₀ f s e) same u v hx (D := x + d) (by positivity)
    rw [fm_weak_layer E val h fin hw, fm_weak_layer E val h₀ fin (by norm_num), wt, scale_one]
    simp only [isFound_found, Bool.true_eq_false, if_false, zero_mul, add_zero]
    refine key.trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
    have hA : 0 ≤ mass (cut (Meets (hit s) l f) u) := mass_nonneg _
    calc ENNReal.ofReal ((x + d) / (x + 1) * mass (shift l (adds val h f s e) (scale w (Meets (hit s) l f) v) -
            shift l (adds val h₀ f s e) u)) +
          .ofReal (4 * (x + d)) * wt E val h₀ hit (fun s x => hit s x ∨ stop s x) 1 k
            (shift l (adds val h₀ f s e) u) s e
        ≤ .ofReal ((x + d) / x * mass (v - u) + 4 * (x + d) * mass (cut (Meets (hit s) l f) u)) +
          .ofReal (4 * (x + d)) * wt E val h₀ hit (fun s x => hit s x ∨ stop s x) 1 k (shift l (adds val h₀ f s e) u) s e := by
          exact add_le_add (ENNReal.ofReal_le_ofReal st) le_rfl
      _ = _ := by
          have p1 : 0 ≤ (x + d) / x * mass (v - u) := mul_nonneg (by positivity) (mass_nonneg _)
          have p2 : 0 ≤ 4 * (x + d) * mass (cut (Meets (hit s) l f) u) := mul_nonneg (by positivity) hA
          rw [ENNReal.ofReal_add p1 p2, ENNReal.ofReal_mul (p := 4 * (x + d)) (by positivity), mul_add (ENNReal.ofReal (4 * (x + d))),
            add_assoc]; rfl
end Quantum.Weak
