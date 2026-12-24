import Aggregate.Decoder.Proof.Count
import Aggregate.Decoder.Statement.Roots

/-! # The search for roots as a routine: lengths of lists and costs of steps -/

namespace Aggregate.Roots

open Aggregate.Counted

variable {K : Type} [Zero K] [One K] [Add K] [Mul K] [DecidableEq K]

/-! ## Lengths -/

theorem length_join {α : Type} (f : α → α → α) :
    ∀ p q : List α, (join f p q).length = max p.length q.length
  | [], q => by simp [join]
  | a :: p, [] => by simp [join]
  | a :: p, b :: q => by simp [join, length_join f p q]

omit [Zero K] [One K] [Mul K] [DecidableEq K] in
theorem length_add (p q : List K) : (add p q).length = max p.length q.length := length_join _ p q

omit [One K] [Add K] [Mul K] in
theorem trim_cons (a : K) (p : List K) :
    trim (a :: p) = if trim p = [] ∧ a = 0 then [] else a :: trim p := rfl

omit [One K] [Add K] [Mul K] in
theorem length_trim : ∀ p : List K, (trim p).length ≤ p.length
  | [] => le_rfl
  | a :: p => by
      have := length_trim p
      rw [trim_cons]; split_ifs <;> simp; omega

omit [Zero K] [One K] [Add K] [DecidableEq K] in
@[simp] theorem val_scale (c : K) (p : List K) : (scale c p).val = p.map (c * ·) := by simp [scale]

omit [Zero K] [One K] [Add K] [DecidableEq K] in
@[simp] theorem cost_scale (c : K) (p : List K) : (scale c p).cost = p.length := by simp [scale]

omit [One K] [Add K] [DecidableEq K] in
theorem length_square : ∀ p : List K, (square p).val.length = 2 * p.length
  | [] => rfl
  | a :: p => by simp [square, length_square p]; omega

omit [One K] [Add K] [DecidableEq K] in
theorem cost_square : ∀ p : List K, (square p).cost = p.length
  | [] => rfl
  | a :: p => by simp [square, cost_square p]; omega

omit [Zero K] [Add K] [DecidableEq K] in
theorem cost_powers (a : K) : ∀ i, (powers a i).cost = 2 * i
  | 0 => rfl
  | i + 1 => by simp [powers, cost_powers a i]; omega

omit [Add K] [DecidableEq K] in
theorem length_monic (e : ℕ) (p : List K) : (monic e p).val.length = p.length - 1 := by
  simp [monic]

omit [Add K] [DecidableEq K] in
theorem cost_monic (e : ℕ) (p : List K) : (monic e p).cost = 2 * (e - 1) + (p.length - 1) := by
  simp [monic, cost_powers]

omit [One K] [DecidableEq K] in
theorem divide_sizes (g : List K) : ∀ p : List K,
    (divide g p).val.1.length = p.length - g.length ∧
    (divide g p).val.2.length = min p.length g.length ∧
    (divide g p).cost = (p.length - g.length) * g.length
  | [] => by simp [divide]
  | a :: p => by
      obtain ⟨h1, h2, h3⟩ := divide_sizes g p
      by_cases h : (divide g p).val.2.length < g.length
      · have : p.length + 1 - g.length = 0 := by omega
        have h' : p.length - g.length = 0 := by omega
        simp [divide, h, h3, this, h']; omega
      · have : p.length + 1 - g.length = p.length - g.length + 1 := by omega
        simp [divide, h, h1, h3, this, length_add, add_mul]; omega

omit [One K] [DecidableEq K] in
theorem length_quot (g p : List K) : (divide g p).val.1.length = p.length - g.length :=
  (divide_sizes g p).1

omit [One K] [DecidableEq K] in
theorem length_rem (g p : List K) : (divide g p).val.2.length ≤ g.length := by
  rw [(divide_sizes g p).2.1]; exact min_le_right _ _

omit [One K] [DecidableEq K] in
theorem cost_divide (g p : List K) : (divide g p).cost = (p.length - g.length) * g.length :=
  (divide_sizes g p).2.2

omit [One K] [DecidableEq K] in
theorem length_squareMod (g t : List K) : (squareMod g t).val.length ≤ g.length := by
  simpa [squareMod] using length_rem _ _

omit [One K] [DecidableEq K] in
theorem cost_squareMod {g t : List K} (h : t.length ≤ g.length) :
    (squareMod g t).cost ≤ g.length ^ 2 + g.length := by
  simp only [squareMod, cost_bind, cost_square, cost_divide, length_square, cost_pure]
  have : (2 * t.length - g.length) * g.length ≤ g.length * g.length :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

omit [One K] [DecidableEq K] in
theorem frobenius_sizes (g : List K) : ∀ (i : ℕ) (t : List K), t.length ≤ g.length →
    (frobenius g i t).val.length ≤ g.length ∧
      (frobenius g i t).cost ≤ i * (g.length ^ 2 + g.length)
  | 0, t, h => by simpa [frobenius] using h
  | i + 1, t, h => by
      obtain ⟨h1, h2⟩ := frobenius_sizes g i _ (length_squareMod g t)
      have := cost_squareMod h
      simp only [frobenius, val_bind, cost_bind]
      exact ⟨h1, by nlinarith⟩

omit [One K] [DecidableEq K] in
theorem trace_sizes (g : List K) : ∀ (i : ℕ) (t : List K), t.length ≤ g.length →
    (trace g i t).val.length ≤ g.length ∧ (trace g i t).cost ≤ i * (g.length ^ 2 + g.length)
  | 0, t, h => by simpa [trace] using h
  | i + 1, t, h => by
      obtain ⟨h1, h2⟩ := trace_sizes g i _ (length_squareMod g t)
      have := cost_squareMod h
      simp only [trace, val_bind, cost_bind, val_pure, cost_pure, length_add]
      exact ⟨by omega, by nlinarith⟩

omit [Mul K] in
theorem euclid_zero (e : ℕ) (g : List K) {r : List K} (h0 : trim r = []) : euclid e g r = pure g := by
  rw [euclid, if_pos h0]

/-- One step: the value and the cost, with the whole remainder. -/
theorem euclid_step (e : ℕ) (g : List K) {r : List K} (h0 : ¬ trim r = []) :
    (euclid e g r).val = (euclid e (monic e (trim r)).val (divide (monic e (trim r)).val (g ++ [1])).val.2).val ∧
    (euclid e g r).cost = (monic e (trim r)).cost + ((divide (monic e (trim r)).val (g ++ [1])).cost +
      (euclid e (monic e (trim r)).val (divide (monic e (trim r)).val (g ++ [1])).val.2).cost) := by
  have hr := length_rem (monic e (trim r)).val (g ++ [1])
  rw [length_monic] at hr
  rw [euclid, if_neg h0]
  simp only [val_bind, cost_bind, List.take_of_length_le hr, and_self]

theorem euclid_sizes_of (e : ℕ) : ∀ (s : ℕ) (g r : List K), r.length ≤ s → r.length ≤ g.length →
    (euclid e g r).val.length ≤ g.length ∧
      (euclid e g r).cost ≤ r.length * (g.length + r.length + 2 * e)
  | 0, g, r, hs, _ => by
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hs), euclid_zero e g rfl]; simp
  | s + 1, g, r, hs, h => by
      by_cases h0 : trim r = []
      · simp [euclid_zero e g h0]
      · have hl := length_trim r
        obtain ⟨u, hu⟩ : ∃ u, (trim r).length = u + 1 :=
          ⟨(trim r).length - 1, by have := List.length_pos_iff.2 h0; omega⟩
        have hm : (monic e (trim r)).val.length = u := by rw [length_monic, hu]; rfl
        have hr := length_rem (monic e (trim r)).val (g ++ [1])
        obtain ⟨h1, h2⟩ := euclid_sizes_of e s _ _ (by omega) hr
        rw [(euclid_step e g h0).1, (euclid_step e g h0).2]
        simp only [cost_monic, cost_divide, hm, hu,
          List.length_append, List.length_singleton, Nat.add_sub_cancel] at h1 h2 hr ⊢
        refine ⟨by omega, ?_⟩
        set y := (divide (monic e (trim r)).val (g ++ [1])).val.2.length
        have h3 : y * (u + y + 2 * e) ≤ u * (u + u + 2 * e) := Nat.mul_le_mul hr (by omega)
        have h4 : (u + 1) * (g.length + (u + 1) + 2 * e) ≤ r.length * (g.length + r.length + 2 * e) :=
          Nat.mul_le_mul (by omega) (by omega)
        obtain ⟨w, hw⟩ : ∃ w, g.length + 1 = w + u := ⟨g.length + 1 - u, by omega⟩
        have h5 : g.length + 1 - u = w := by omega
        have h6 : 2 * (e - 1) ≤ 2 * e := by omega
        rw [h5]
        nlinarith

theorem euclid_sizes (e : ℕ) (g r : List K) (h : r.length ≤ g.length) :
    (euclid e g r).val.length ≤ g.length ∧
      (euclid e g r).cost ≤ r.length * (g.length + r.length + 2 * e) :=
  euclid_sizes_of e _ g r le_rfl h

theorem cost_euclid (e : ℕ) {g r : List K} (h : r.length ≤ g.length) :
    (euclid e g r).cost ≤ 2 * e * g.length + 2 * g.length ^ 2 := by
  have := (euclid_sizes e g r h).2
  have h2 : r.length * (g.length + r.length + 2 * e) ≤ g.length * (g.length + g.length + 2 * e) :=
    Nat.mul_le_mul h (by omega)
  nlinarith

theorem cost_split (e : ℕ) : ∀ bs g : List K,
    (split e bs g).cost ≤ bs.length * (3 * (e + 1)) * g.length ^ 2
  | _, [] => by simp [split]
  | _, [c] => by simp [split]
  | [], _ :: _ :: _ => by simp [split]
  | b :: bs, c :: c' :: g₀ => by
      set g := c :: c' :: g₀ with hg
      have hn : 2 ≤ g.length := by simp [hg]
      obtain ⟨t1, t2⟩ := trace_sizes g (e - 1) [0, b] hn
      set t := (trace g (e - 1) [0, b]).val
      have e1 := (euclid_sizes e g t t1).1
      have e2 := cost_euclid e t1
      set h := (euclid e g t).val
      have s1 := cost_split e bs h
      have s2 := cost_split e bs (divide h (g ++ [1])).val.1.dropLast
      have hc : (split e (b :: bs) g).cost = (trace g (e - 1) [0, b]).cost + ((euclid e g t).cost +
          ((divide h (g ++ [1])).cost + ((split e bs h).cost +
            (split e bs (divide h (g ++ [1])).val.1.dropLast).cost))) := by
        rw [hg, split]
        · simp only [cost_bind, cost_pure, add_zero]; rfl
        all_goals simp
      rw [List.length_dropLast, length_quot, List.length_append, List.length_singleton] at s2
      rw [hc, cost_divide, List.length_append, List.length_singleton, List.length_cons (a := b)]
      obtain ⟨w, hw⟩ : ∃ w, g.length = h.length + w := ⟨g.length - h.length, by omega⟩
      have q1 : g.length + 1 - h.length - 1 = w := by omega
      have q2 : (g.length + 1 - h.length) * h.length ≤ g.length ^ 2 := by
        rw [show g.length + 1 - h.length = w + 1 by omega, hw]; nlinarith
      rw [q1] at s2
      have q3 : h.length ^ 2 + w ^ 2 ≤ g.length ^ 2 := by rw [hw]; nlinarith
      have q4 : bs.length * (3 * (e + 1)) * h.length ^ 2 + bs.length * (3 * (e + 1)) * w ^ 2 ≤
          bs.length * (3 * (e + 1)) * g.length ^ 2 := by rw [← mul_add]; exact Nat.mul_le_mul_left _ q3
      have q5 : (e - 1) * (g.length ^ 2 + g.length) ≤ e * (g.length ^ 2 + g.length) :=
        Nat.mul_le_mul_right _ (by omega)
      have q6 : 2 * g.length ≤ g.length ^ 2 := by nlinarith
      have q7 : e * (2 * g.length) ≤ e * g.length ^ 2 := Nat.mul_le_mul_left _ q6
      nlinarith

theorem cost_roots {e : ℕ} {bs : List K} (hb : bs.length = e) (f : List K) :
    (roots e bs f).cost ≤ rootsBound e ((trim f).length - 1) := by
  by_cases h : (trim f).length ≤ 1
  · simp [roots, h]
  · set g := (monic e (trim f)).val with hg
    have hn : g.length = (trim f).length - 1 := length_monic _ _
    have x1 := length_rem g [0, 1]
    obtain ⟨y1, y2⟩ := frobenius_sizes g e _ x1
    have a1 : (add (frobenius g e (divide g [0, 1]).val.2).val (divide g [0, 1]).val.2).length ≤
        g.length := by rw [length_add]; omega
    have e1 := (euclid_sizes e g _ a1).1
    have e2 := cost_euclid e a1
    have s := cost_split e bs (euclid e g
      (add (frobenius g e (divide g [0, 1]).val.2).val (divide g [0, 1]).val.2)).val
    simp only [roots, h, if_false, cost_bind, cost_monic, cost_divide, ← hg, ← hn, rootsBound]
    rw [hb] at s
    have q1 := Nat.mul_le_mul_left (e * (3 * (e + 1))) (Nat.pow_le_pow_left e1 2)
    have h1 : 1 ≤ g.length := by omega
    have q2 : (([0, 1] : List K).length - g.length) * g.length ≤ 1 := by
      rcases Nat.lt_or_ge g.length 2 with h2 | h2
      · rw [show g.length = 1 by omega]; simp
      · rw [show ([0, 1] : List K).length - g.length = 0 by simp; omega]; simp
    have q3 : g.length ≤ g.length ^ 2 := by nlinarith
    have q4 : e * g.length ≤ e * g.length ^ 2 := Nat.mul_le_mul_left _ q3
    have q5 : e ≤ e * g.length := Nat.le_mul_of_pos_right _ h1
    have q6 : 2 * (e - 1) ≤ 2 * e := by omega
    nlinarith

/-! ## Rows -/

theorem forall_join {α : Type} {f : α → α → α} {P : α → Prop} (hf : ∀ a b, P a → P b → P (f a b)) :
    ∀ p q : List α, (∀ a ∈ p, P a) → (∀ a ∈ q, P a) → ∀ a ∈ join f p q, P a
  | [], q, _, h => by simpa [join] using h
  | a :: p, [], h, _ => by simpa [join] using h
  | a :: p, b :: q, h1, h2 => by
      simp only [join, List.forall_mem_cons] at h1 h2 ⊢
      exact ⟨hf _ _ h1.1 h2.1, forall_join hf p q h1.2 h2.2⟩

omit [Zero K] [One K] [DecidableEq K] in
theorem length_translate (a : K) : ∀ Q : List (List K), (translate a Q).val.length = Q.length
  | [] => rfl
  | c :: Q => by simp [translate, length_join, length_translate a Q]

omit [Zero K] [One K] [DecidableEq K] in
theorem translate_sizes (a : K) (M : ℕ) : ∀ Q : List (List K), (∀ c ∈ Q, c.length ≤ M) →
    (∀ c ∈ (translate a Q).val, c.length ≤ M) ∧
      2 * (translate a Q).cost + Q.length * M ≤ Q.length * Q.length * M
  | [], _ => by simp [translate]
  | c :: Q, h => by
      obtain ⟨h1, h2⟩ := translate_sizes a M Q fun c hc => h c (by simp [hc])
      simp only [translate, val_bind, cost_bind, val_each, cost_each, val_pure, cost_pure, val_scale,
        cost_scale, List.length_cons]
      refine ⟨forall_join (fun x y hx hy => by rw [length_add]; omega) _ _ ?_ ?_, ?_⟩
      · simpa using ⟨h c (by simp), h1⟩
      · simpa using h1
      · have : ((translate a Q).val.map List.length).sum ≤ Q.length * M := by
          have := List.sum_le_card_nsmul ((translate a Q).val.map List.length) M (by simpa using h1)
          simpa [length_translate] using this
        nlinarith

omit [Zero K] [One K] [DecidableEq K] in
theorem cost_translate (a : K) {B M : ℕ} {Q : List (List K)} (hB : Q.length ≤ B + 1)
    (hM : ∀ c ∈ Q, c.length ≤ M) : (translate a Q).cost ≤ shiftBound B M := by
  have h := (translate_sizes a M Q hM).2
  have h2 : 2 * (B * (B + 1) / 2) = B * (B + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self B)
  have h3 : 2 * shiftBound B M = B * (B + 1) * M := by rw [shiftBound, ← mul_assoc, h2]
  rcases Nat.eq_zero_or_pos Q.length with h0 | h0
  · rw [List.length_eq_zero_iff.1 h0]; simp [translate]
  · obtain ⟨n, hn⟩ : ∃ n, Q.length = n + 1 := ⟨Q.length - 1, by omega⟩
    rw [hn] at h
    have : n * (n + 1) * M ≤ B * (B + 1) * M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    nlinarith

omit [One K] [Add K] [Mul K] [DecidableEq K] in
theorem length_stretch : ∀ Q : List (List K), (stretch Q).length = Q.length
  | [] => rfl
  | c :: Q => by simp [stretch, length_stretch Q]

omit [One K] [Add K] [Mul K] in
theorem lower_induct {P : List (List K) → Prop}
    (case1 : ∀ Q, (Q.flatten ≠ [] ∧ ∀ a ∈ heads Q, a = 0) → P (Q.map List.tail) → P Q)
    (case2 : ∀ Q, ¬ (Q.flatten ≠ [] ∧ ∀ a ∈ heads Q, a = 0) → P Q) (Q : List (List K)) : P Q := by
  induction Q using lower.induct with
  | case1 Q h ih => exact case1 Q h (by simpa using ih)
  | case2 Q h => exact case2 Q h

omit [One K] [Add K] [Mul K] in
theorem length_lower (Q : List (List K)) : (lower Q).length = Q.length := by
  induction Q using lower_induct with
  | case1 Q h ih => rw [lower, if_pos h, ih, List.length_map]
  | case2 Q h => rw [lower, if_neg h]

omit [One K] [Add K] [Mul K] in
theorem length_strip (Q : List (List K)) : (strip Q).length = Q.length := by
  simp [strip, length_lower]

theorem steps_stmt : StepsStmt := by
  intro K _ _ _ _ _ e i g p bs a
  exact ⟨cost_scale a p, cost_square p, cost_powers a i, cost_monic e p, cost_divide g p,
    length_rem g p, fun h => ⟨cost_squareMod h, (frobenius_sizes g i p h).2, (trace_sizes g i p h).2,
      cost_euclid e h, (euclid_sizes e g p h).1⟩, cost_split e bs g,
    fun B M Q h1 h2 => cost_translate a h1 h2⟩

end Aggregate.Roots
