import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Tools
import Common.Tools.Mean
/-! # One game bounds another by a factor for each step -/
noncomputable section
namespace Common.Hop
open Classical Function
open scoped ENNReal
variable {I Q α β σ Z : Type} {R : Q → Type} {V : Z → Type}
theorem avg_mul (p : PMF β) (c : ℝ≥0∞) (f : β → ℝ≥0∞) : avg p (fun b => c * f b) = c * avg p f := mean_mul p c f
/-- A weight on states that no step raises bounds one host by the other. -/
theorem val_dom {h h' : (x : Q) → σ → PMF (R x × σ)} {fin fin' : α → σ → ℝ≥0∞} (wt : σ → ℝ≥0∞) (Inv Dead : σ → Prop)
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2 ∧ (Dead s → Dead r.2))
    (last : ∀ a s, Inv s → if Dead s then fin a s = 0 else fin a s ≤ wt s * fin' a s)
    (step : ∀ x s F, Inv s → ¬ Dead s →
      avg (h x s) (fun r => if Dead r.2 then 0 else wt r.2 * F r) ≤ wt s * avg (h' x s) F)
    (p : Prog Q R α) (s : σ) (hs : Inv s) : val h fin p s ≤ if Dead s then 0 else wt s * val h' fin' p s := by
  induction p generalizing s with
  | ret a =>
    have := last a s hs
    rw [val_ret, val_ret]; split_ifs at this ⊢
    exacts [this.le, this]
  | draw p k ih =>
    rw [val_draw, val_draw]
    refine (avg_le_avg fun b _ => ih b s hs).trans ?_
    split_ifs
    exacts [(avg_const _ _).le, (mean_mul _ _ _).le]
  | ask x k ih =>
    rw [val_ask, val_ask]
    refine (avg_le_avg fun r hr => ih r.1 r.2 (keep x s hs r hr).1).trans ?_
    split_ifs with hd
    · exact (avg_le_avg fun r hr => (if_pos ((keep x s hs r hr).2 hd)).le).trans (avg_const _ _).le
    · exact step x s (fun r => val h' fin' (k r.1) r.2) hs hd

variable {ν : (z : Z) → PMF (V z)} {f : Prog Z V (I × σ)} {h h' : (x : Q) → σ → Prog Z V (R x × σ)}
  {l l' : α → σ → Prog Z V Bool} [∀ z, Countable (V z)]
/-- The same for games, at each fixed table. -/
theorem dom_by (wt : σ → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ⊤) (Inv Dead : σ → Prop)
    (first : ∀ g, ∀ y ∈ (fixed g f).support, Inv y.2 ∧ wt y.2 ≤ c)
    (keep : ∀ g x s, Inv s → ∀ r ∈ (fixed g (h x s)).support, Inv r.2 ∧ (Dead s → Dead r.2))
    (last : ∀ g a s, Inv s → if Dead s then fixed g (l a s) true = 0 else fixed g (l a s) true ≤ wt s * fixed g (l' a s) true)
    (step : ∀ g x s F, Inv s → ¬ Dead s →
      avg (fixed g (h x s)) (fun r => if Dead r.2 then 0 else wt r.2 * F r) ≤ wt s * avg (fixed g (h' x s)) F)
    (A : I → Prog Q R α) : (Game.on ν f h l).chance A ≤ c.toReal * (Game.on ν f h' l').chance A := by
  have a := fixes I Q α Z σ R V ν f h l A
  have b := fixes I Q α Z σ R V ν f h' l' A
  have := a.2.2 (play f h l A) (play f h' l' A) (pure false) c 0 hc ENNReal.zero_ne_top fun g => by
    rw [a.1 g, b.1 g, ← avg_mul]
    refine le_add_right (le_add_right (avg_le_avg fun y hy => ?_))
    refine (val_dom wt Inv Dead (keep g) (last g) (step g) _ _ (first g y hy).1).trans ?_
    split_ifs
    exacts [zero_le, mul_le_mul_left (first g y hy).2 _]
  rw [a.2.1, b.2.1]
  simpa [lazy_pure] using this
/-- If each counted step costs a factor `c` and live states count at most `cap` steps, the games differ by `c ^ cap`. -/
theorem dom (c : ℝ) (hc : 1 ≤ c) (cap : ℕ) (count : σ → ℕ) (Inv Dead : σ → Prop)
    (first : ∀ g, ∀ y ∈ (fixed g f).support, Inv y.2)
    (keep : ∀ g x s, Inv s → ∀ r ∈ (fixed g (h x s)).support,
      Inv r.2 ∧ (Dead s → Dead r.2) ∧ (¬ Dead r.2 → count s ≤ count r.2 ∧ count r.2 ≤ cap))
    (last : ∀ g a s, Inv s → if Dead s then fixed g (l a s) true = 0 else fixed g (l a s) true ≤ fixed g (l' a s) true)
    (step : ∀ g x s n F, Inv s → ¬ Dead s → (∀ r, F r ≠ 0 → ¬ Dead r.2 ∧ count r.2 = count s + n) →
      avg (fixed g (h x s)) F ≤ .ofReal c ^ n * avg (fixed g (h' x s)) F)
    (A : I → Prog Q R α) : (Game.on ν f h l).chance A ≤ c ^ cap * (Game.on ν f h' l').chance A := by
  have c1 : 1 ≤ ENNReal.ofReal c := ENNReal.one_le_ofReal.2 hc
  have := dom_by (ν := ν) (h := h) (h' := h') (l := l) (l' := l') (fun s => .ofReal c ^ (cap - count s)) (.ofReal c ^ cap)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) Inv Dead
    (fun g y hy => ⟨first g y hy, pow_le_pow_right₀ c1 (Nat.sub_le _ _)⟩)
    (fun g x s hs r hr => ⟨(keep g x s hs r hr).1, (keep g x s hs r hr).2.1⟩)
    (fun g a s hs => by
      have := last g a s hs
      split_ifs at this ⊢
      exacts [this, this.trans (le_mul_of_one_le_left' (one_le_pow₀ c1))])
    (fun g x s F hs hd => by
      let P (n : ℕ) (r : R x × σ) : Prop := ¬ Dead r.2 ∧ count r.2 = count s + n ∧ count r.2 ≤ cap
      calc _ ≤ avg (fixed g (h x s)) fun r => ∑' n, .ofReal c ^ (cap - count s - n) * if P n r then F r else 0 := by
            refine avg_le_avg fun r hr => ?_
            split_ifs with d
            · exact zero_le
            · obtain ⟨a, b⟩ := (keep g x s hs r hr).2.2 d
              refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (count r.2 - count s))
              rw [if_pos ⟨d, by omega, b⟩]; congr 2; omega
        _ = ∑' n, .ofReal c ^ (cap - count s - n) * avg (fixed g (h x s)) fun r => if P n r then F r else 0 := by
            simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm]; exact ENNReal.tsum_comm
        _ ≤ ∑' n, .ofReal c ^ (cap - count s) * avg (fixed g (h' x s)) fun r => if P n r then F r else 0 := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            by_cases e : n ≤ cap - count s
            · refine (mul_le_mul_right (step g x s n _ hs hd fun r hr => ?_) _).trans (le_of_eq ?_)
              · by_contra k; exact hr (if_neg fun p => k ⟨p.1, p.2.1⟩)
              · rw [← mul_assoc, ← pow_add]; congr 2; omega
            · have z (p : PMF (R x × σ)) : avg p (fun r => if P n r then F r else 0) = 0 :=
                (congrArg (avg p) (funext fun r => if_neg fun p => e (by have := p.2.1; have := p.2.2; omega))).trans (avg_const _ _)
              simp [z]
        _ ≤ _ := by
            rw [ENNReal.tsum_mul_left]
            refine mul_le_mul_right ?_ _
            simp only [avg]
            rw [ENNReal.tsum_comm]
            refine ENNReal.tsum_le_tsum fun r => ?_
            rw [ENNReal.tsum_mul_left]
            refine mul_le_mul_right ?_ _
            rw [tsum_eq_single (count r.2 - count s) fun n hn => if_neg fun p => hn (by have := p.2.1; omega)]
            split_ifs
            exacts [le_rfl, zero_le]) A
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)] at this
theorem Tools.dom_by (_ : Tools) : type_of% (dom_by (ν := ν) (f := f) (h := h) (h' := h') (l := l) (l' := l')) := Hop.dom_by
end Common.Hop
