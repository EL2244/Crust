import Adaptive.Tables.Proof.Tally
import Adaptive.Tables.Statement.Pick
import Quantum.Weak.Proof.LuckTwo
/-! # The weight of queries that name one secret, on runs with weak tests -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Matrix Reset
open Textbook (M)
open Weak (scale wt2 cnt2 of_leaves')
open scoped ENNReal
variable {Q G α β σ ε κ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V) (h : (x : Q) → σ → Prog G RG (R x × σ))
/-- The squared amplitudes of queries in layers (b = true) or of classical calls, each as often as cnt says. -/
def tal (b : Bool) (cnt : σ → Q → ℕ) (L C : σ → Q → Prop) (w : ℝ) : Tree S Q R α → (S.Basis → ℂ) → σ → ε → ℝ≥0∞
  | .ret _, _, _, _ => 0
  | .draw p k, ψ, s, e => ∑' y, p y * tal b cnt L C w (k y) ψ s e
  | .ask x k, ψ, s, e => (if b then 0 else cnt s x * M ψ) +
      if C s x then 0 else ∑' r, lawWith E (h x s) e r * tal b cnt L C w (k r.1.1) ψ r.1.2 r.2
  | .act _ op k, ψ, s, e => ∑ o, tal b cnt L C w (k o) (op o *ᵥ ψ) s e
  | .layer l f k, ψ, s, e => (if b then load (cnt s) l f ψ else 0) +
      tal b cnt L C w k (shift l (adds val h f s e) (scale w (Meets (L s) l f) ψ)) s e
variable {o c : Q → Bool} {L C : σ → Q → Prop} {w : ℝ} {cnt : σ → Q → ℕ}

section
variable {ω : PMF κ} {W : κ → σ → Q → Prop} {μ : ℝ≥0∞} (hμ : ∀ s x, ∑' k, ω k * Textbook.ind (W · s x) k ≤ μ * cnt s x)
include hμ
theorem wt2_tal (t : Tree S Q R α) (ψ s e) : ∑' k, ω k * wt2 E val h (W k) L C w t ψ s e ≤ μ * tal E val h true cnt L C w t ψ s e := by
  induction t generalizing ψ s e with
  | ret a => simp [wt2]
  | draw p k ih => simp only [wt2, tal]; rw [wswap, ← wsum_mul]; exact wsum_le fun y _ => ih y ψ s e
  | ask x k ih =>
    simp only [wt2, tal, if_true, zero_add]; split_ifs
    · simp
    · rw [wswap, ← wsum_mul]; exact wsum_le fun r _ => ih _ ψ _ _
  | act m op k ih => simp only [wt2, tal]; rw [wsum_fin, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => ih i _ s e
  | layer l f k ih =>
    simp only [wt2, tal, if_true]; rw [wsum_add, mul_add]
    exact add_le_add (load_apart (hμ s) l f ψ) (ih _ s e)
theorem cnt2_tal (t : Tree S Q R α) (ψ s e) : ∑' k, ω k * cnt2 E val h (W k) L C w t ψ s e ≤ μ * tal E val h false cnt L C w t ψ s e := by
  induction t generalizing ψ s e with
  | ret a => simp [cnt2]
  | draw p k ih => simp only [cnt2, tal]; rw [wswap, ← wsum_mul]; exact wsum_le fun y _ => ih y ψ s e
  | ask x k ih =>
    simp only [cnt2, tal, Bool.false_eq_true, if_false]; rw [wsum_add, mul_add]
    refine add_le_add ?_ ?_
    · calc _ = (∑' k, ω k * Textbook.ind (W · s x) k) * M ψ := by
            rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun k => by unfold Textbook.ind; split_ifs <;> simp
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_left (hμ s x) _
    · split_ifs
      · simp
      · rw [wswap, ← wsum_mul]; exact wsum_le fun r _ => ih _ ψ _ _
  | act m op k ih => simp only [cnt2, tal]; rw [wsum_fin, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => ih i _ s e
  | layer l f k ih => simp only [cnt2, tal, Bool.false_eq_true, if_false, zero_add]; exact ih _ s e
end

/-- The number of queries of the kind b. -/
abbrev many (b : Bool) (q n : ℕ) : ℕ := if b then q else n
theorem tal_sum {ι : Type} [Fintype ι] {cnt : ι → σ → Q → ℕ} {C : ι → σ → Q → Prop} {I : σ → Prop} {B : ℕ} (b : Bool)
    (hI : ∀ s x, I s → Leaves (fun r => I r.2) (h x s)) (hb : ∀ s x, I s → ∑ i, cnt i s x ≤ B) (hz : ∀ i s x, ¬ c x → cnt i s x = 0)
    (h0 : 0 ≤ w) (h1 : w ≤ 1) {t : Tree S Q R α} {q d n} (hc : t.Caps c (Law.Plain o · 1) q d n) (ψ s e) (hs : I s) :
    ∑ i, tal E val h b (cnt i) L (C i) w t ψ s e ≤ B * many b q n * M ψ := by
  induction t generalizing q d n ψ s e with
  | ret a => simp [tal]
  | draw p k ih =>
    simp only [tal, ← wsum_fin]
    exact (wsum_le fun y hy => ih y (hc y hy) ψ s e hs).trans_eq (psum_const _ _)
  | ask x k ih =>
    have head : ∑ i, (if b then 0 else (cnt i s x : ℝ≥0∞) * M ψ) ≤ B * many b 0 (c x).toNat * M ψ := by
      cases b
      · simp only [Bool.false_eq_true, if_false, many]
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul]
        refine mul_le_mul_left (Nat.cast_le.2 ?_) _
        by_cases cx : c x
        · simpa [cx] using hb s x hs
        · simp [hz _ s x cx]
      · simp
    have tail : ∑ i, (if C i s x then 0 else ∑' r, lawWith E (h x s) e r * tal E val h b (cnt i) L (C i) w (k r.1.1) ψ r.1.2 r.2) ≤
        B * many b q (n - (c x).toNat) * M ψ := by
      refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ ∑' r, lawWith E (h x s) e r * tal E val h b (cnt i) L (C i) w (k r.1.1) ψ r.1.2 r.2)).trans ?_
      · split_ifs; exacts [zero_le, le_rfl]
      · rw [← wsum_fin]
        exact (wsum_le fun r hr => ih _ (hc.2 _) ψ _ _ (of_leaves' (hI s x hs) E e r hr)).trans_eq (psum_const _ _)
    simp only [tal, Finset.sum_add_distrib]
    refine (add_le_add head tail).trans (le_of_eq ?_)
    rw [← add_mul, ← mul_add, ← Nat.cast_add]
    cases b <;> simp [many, Nat.add_sub_cancel' hc.1]
  | act m op k ih =>
    simp only [tal]; rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun i _ => ih i (hc.2 i) _ s e hs).trans_eq (by rw [← Finset.mul_sum, Textbook.M_op hc.1])
  | layer l f k ih =>
    have tail := (ih hc.2.2.2 (shift l (adds val h f s e) (scale w (Meets (L s) l f) ψ)) s e hs).trans
      (mul_le_mul_right ((Textbook.M_shift _ _ _).trans_le (Weak.M_scale_le h0 h1 _ ψ)) _)
    have head : ∑ i, (if b then load (cnt i s) l f ψ else 0) ≤ B * many b l.card 0 * M ψ := by
      cases b
      · simp
      · exact load_sum (fun x => hb s x hs) l f ψ
    simp only [tal, Finset.sum_add_distrib]
    refine (add_le_add head tail).trans (le_of_eq ?_)
    rw [← add_mul, ← mul_add, ← Nat.cast_add]
    cases b <;> simp [many, Nat.add_sub_cancel' hc.2.1]
theorem leaves_true {γ : Type} (p : Prog G RG γ) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem tal_le {B : ℕ} (b : Bool) (hb : ∀ s x, cnt s x ≤ B) (hz : ∀ s x, ¬ c x → cnt s x = 0)
    (h0 : 0 ≤ w) (h1 : w ≤ 1) {t : Tree S Q R α} {q d n} (hc : t.Caps c (Law.Plain o · 1) q d n) (ψ s e) :
    tal E val h b cnt L C w t ψ s e ≤ B * many b q n * M ψ := by
  simpa using tal_sum E val h (ι := Unit) (cnt := fun _ => cnt) (C := fun _ => C) (I := fun _ => True) b
    (fun _ _ _ => leaves_true _) (fun s x _ => by simpa using hb s x) (fun _ => hz) h0 h1 hc ψ s e trivial
theorem tal_map (b : Bool) (φ : σ → σ) (hh : ∀ x s, h x (φ s) = Prod.map id φ <$> h x s) (hW : ∀ s x, cnt (φ s) x = cnt s x)
    (hL : ∀ s x, L (φ s) x ↔ L s x) (hC : ∀ s x, C (φ s) x ↔ C s x) (t : Tree S Q R α) (ψ s e) :
    tal E val h b cnt L C w t ψ (φ s) e = tal E val h b cnt L C w t ψ s e := by
  have ad (f : S.X → Prog Q R S.V) (s e) : adds val h f (φ s) e = adds val h f s e := funext fun x => by
    simp only [adds, serve_state (h' := h) (e := φ) (fun x u => hh x u), Law.map_eq]
    rw [Law.bind_assoc]; rfl
  induction t generalizing ψ s e with
  | ret a => rfl
  | draw p k ih => exact tsum_congr fun y => by rw [ih]
  | ask x k ih =>
    simp only [tal, hW, hC]
    congr 1; split_ifs; · rfl
    rw [hh, lawWith_map]
    change avg _ _ = avg _ _
    rw [Textbook.avg_map]
    exact congrArg _ (funext fun r => ih _ _ _ _)
  | act m op k ih => exact Finset.sum_congr rfl fun i _ => ih i _ s e
  | layer l f k ih =>
    simp only [tal, ad, show cnt (φ s) = cnt s from funext (hW s),
      show Meets (L (φ s)) l f = Meets (L s) l f from funext fun z => propext (meets_iff (hL s) l f z), ih]

theorem load_le {cnt : Q → ℕ} {B : ℕ} (hb : ∀ x, cnt x ≤ B) (l) (f : S.X → Prog Q R S.V) (ψ) : load cnt l f ψ ≤ B * l.card * M ψ := by
  simpa using load_sum (ι := Unit) (cnt := fun _ => cnt) (fun x => by simpa using hb x) l f ψ
theorem comb {hu hv tu tv B n₁ n₂ D Y X : ℝ≥0∞} (head : hu ≤ 2 * hv + B * n₁ * (2 * D)) (tail : tu ≤ 2 * tv + B * n₂ * Y)
    (hD : 2 * D ≤ X) (hY : Y ≤ X) : hu + tu ≤ 2 * (hv + tv) + B * (n₁ + n₂) * X :=
  calc _ ≤ (2 * hv + B * n₁ * X) + (2 * tv + B * n₂ * X) := add_le_add (head.trans (by gcongr)) (tail.trans (by gcongr))
    _ = _ := by ring
/-- The run that does not read W stays near the run that is tested on W and ends at a call in W. -/
theorem tal_near {h₀ : (x : Q) → σ → Prog G RG (R x × σ)} {W T T₂ C₀ : σ → Q → Prop} {I : σ → Prop} {cnt₀ : σ → Q → ℕ} {B : ℕ}
    (b : Bool) (hI : ∀ s x, I s → ¬ C s x → Leaves (fun r => I r.2) (h x s)) (ag : ∀ s x, I s → ¬ W s x → h₀ x s = h x s)
    (hT : ∀ s x, I s → (T s x ↔ W s x ∨ T₂ s x)) (hC : ∀ s x, I s → (C s x ↔ C₀ s x ∨ W s x))
    (hn : ∀ s x, I s → cnt₀ s x = cnt s x) (hb : ∀ s x, cnt₀ s x ≤ B) (hz : ∀ s x, ¬ c x → cnt₀ s x = 0)
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (t : Tree S Q R α) : ∀ {q d n} (u v : S.Basis → ℂ) (s e) (x : ℝ), 0 < x →
    t.Caps c (Law.Plain o · 1) q d n → I s →
    tal E val h₀ b cnt₀ T₂ C₀ w t u s e ≤ 2 * tal E val h b cnt T C w t v s e + B * many b q n *
      (2 * (.ofReal ((x + d) / x * mass (v - u)) + .ofReal (4 * (x + d)) * wt2 E val h₀ W T₂ C₀ w t u s e) +
        cnt2 E val h₀ W T₂ C₀ w t u s e) := by
  induction t with
  | ret a => intros; simp [tal]
  | draw p k ih =>
    intro q d n u v s e x hx hc hs
    simp only [tal, wt2, cnt2]
    rw [← psum_const p (ENNReal.ofReal ((x + d) / x * mass (v - u)))]
    simp only [← wsum_mul, ← wsum_add]
    exact wsum_le fun y hy => ih y u v s e x hx (hc y hy) hs
  | ask y k ih =>
    intro q d n u v s e x hx hc hs
    by_cases a : W s y
    · refine (tal_le E val h₀ b hb hz h0 h1 hc u s e).trans (le_add_left (mul_le_mul_right (le_add_left ?_) _))
      simp only [cnt2, a, if_true]; exact le_self_add
    set D := ENNReal.ofReal ((x + d) / x * mass (v - u))
    have fr : M (u - v) ≤ D := by
      have f := far v u hx d 0
      rw [add_zero] at f; unfold M at f ⊢; rwa [mass_sub_comm u v]
    have head : (if b then 0 else (cnt₀ s y : ℝ≥0∞) * M u) ≤ 2 * (if b then 0 else (cnt s y : ℝ≥0∞) * M v) +
        B * many b 0 (c y).toNat * (2 * D) := by
      cases b
      · simp only [Bool.false_eq_true, if_false, many, ← hn s y hs]
        have le : (cnt₀ s y : ℝ≥0∞) ≤ B * ((c y).toNat : ℕ) := by
          by_cases cx : c y
          · simpa [cx] using hb s y
          · simp [hz s y cx]
        calc _ ≤ (cnt₀ s y : ℝ≥0∞) * (2 * M v + 2 * M (u - v)) := mul_le_mul_right (M_two u v) _
          _ = 2 * (cnt₀ s y * M v) + cnt₀ s y * (2 * M (u - v)) := by ring
          _ ≤ _ := by gcongr
      · simp
    have cc : C s y ↔ C₀ s y := (hC s y hs).trans (or_iff_left a)
    have sp : (many b q n : ℝ≥0∞) = many b 0 (c y).toNat + many b q (n - (c y).toNat) := by
      rw [← Nat.cast_add]; cases b <;> simp [many, Nat.add_sub_cancel' hc.1]
    simp only [tal, wt2, cnt2, a, cc, if_false, zero_add, ag s y hs a]
    rw [sp]
    by_cases g : C₀ s y
    · simp only [g, if_true]
      exact comb head (Y := 0) zero_le (le_add_right (mul_le_mul_right le_self_add _)) zero_le
    · simp only [g, if_false]
      have tail := wsum_le (w := lawWith E (h y s) e) fun r hr =>
        ih r.1.1 u v r.1.2 r.2 x hx (hc.2 _) (of_leaves' (hI s y hs (mt cc.1 g)) E e r hr)
      simp only [wsum_add, wsum_mul, psum_const] at tail
      exact comb head tail (le_add_right (mul_le_mul_right le_self_add _)) le_rfl
  | act m op k ih =>
    intro q d n u v s e x hx hc hs
    have p : 0 ≤ (x + d) / x := by positivity
    simp only [tal, wt2, cnt2]
    refine (Finset.sum_le_sum fun i _ => ih i (op i *ᵥ u) (op i *ᵥ v) s e x hx (hc.2 i) hs).trans_eq ?_
    rw [ofReal_op hc.1 p v u]; simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  | layer l f k ih =>
    intro q d n u v s e x hx hc hs
    set P : (Fin S.K → S.X) → Prop := fun y => ∃ i ∈ l, Asks (W s) (f (y i))
    set Qp : (Fin S.K → S.X) → Prop := fun y => ∃ i ∈ l, Asks (T₂ s) (f (y i))
    have same : ∀ y, ¬ P y → ∀ i ∈ l, adds val h f s e (y i) = adds val h₀ f s e (y i) := fun y hy i hi => by
      simp only [adds, serve_congr (fun x hx => ag s x hs hx) (hc.1 (y i)) fun a => hy ⟨i, hi, a⟩]
    have so : scale w (Meets (T s) l f) = scale w (fun z => P z.1 ∨ Qp z.1) := Weak.scale_or s (fun x => hT s x hs) w l f
    have key := ih (shift l (adds val h₀ f s e) (scale w (Meets (T₂ s) l f) u)) (shift l (adds val h f s e) (scale w (Meets (T s) l f) v))
      s e (x + 1) (by linarith) hc.2.2.2 hs
    have hd : x + 1 + ((d - 1 : ℕ) : ℝ) = x + d := by rw [Nat.cast_sub hc.2.2.1]; push_cast; ring
    rw [hd] at key
    have st := ENNReal.ofReal_le_ofReal (Weak.step_dist2 h0 h1 P Qp l (adds val h f s e) (adds val h₀ f s e) same u v hx (D := x + d) (by positivity))
    rw [← so, ENNReal.ofReal_add (mul_nonneg (by positivity) (mass_nonneg _)) (mul_nonneg (by positivity) (mass_nonneg _)),
      ENNReal.ofReal_mul (p := 4 * (x + d)) (by positivity)] at st
    set D := ENNReal.ofReal ((x + d) / x * mass (v - u))
    have fr : M (u - v) ≤ D := by
      have f := far v u hx d 0
      rw [add_zero] at f; unfold M at f ⊢; rwa [mass_sub_comm u v]
    have head : (if b then load (cnt₀ s) l f u else 0) ≤ 2 * (if b then load (cnt s) l f v else 0) + B * many b l.card 0 * (2 * D) := by
      cases b
      · simp
      · simp only [if_true, many, ← show cnt₀ s = cnt s from funext fun y => hn s y hs]
        refine (load_two _ l f u v).trans (add_le_add le_rfl ?_)
        rw [mul_left_comm]; gcongr
        exact (load_le (hb s) l f _).trans (by gcongr)
    have sp : (many b q n : ℝ≥0∞) = many b l.card 0 + many b (q - l.card) n := by
      rw [← Nat.cast_add]; cases b <;> simp [many, Nat.add_sub_cancel' hc.2.1]
    simp only [tal, wt2, cnt2]
    rw [sp]
    refine comb head key (le_add_right (mul_le_mul_right le_self_add _)) (add_le_add (mul_le_mul_right ?_ _) le_rfl)
    rw [mul_add (ENNReal.ofReal (4 * (x + d))), ← add_assoc]; exact add_le_add st le_rfl
end Adaptive.Tables
