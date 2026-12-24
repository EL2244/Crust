import MoulinTracked.Proof.Lines35.SharpCls
import MoulinTracked.Proof.Lines35.TightRun
import MoulinTracked.Proof.Lines35.ZeroPack

open Finset
open scoped BigOperators Classical

set_option maxRecDepth 100000
set_option exponentiation.threshold 500

namespace MoulinTracked.Proof.Lines35.Tight

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Lines35.Sharp

lemma force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := (rfl)
lemma sumTo_eq (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
lemma horn_eq (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : horn B f n = ∑ k ∈ range n, f k * B ^ (n - 1 - k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, show horn B f (n + 1) = horn B f n * B + f n from rfl, ih, sum_mul, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, mul_one]
    refine congrArg (· + f n) (sum_congr rfl fun k hk => ?_)
    have := mem_range.1 hk
    rw [mul_assoc, ← pow_succ, show n - 1 - k + 1 = n - k by omega]
lemma cond_ble (y u : ℕ) : cond (Nat.ble 93 y) 0 u = if 93 ≤ y then 0 else u := by
  simp only [Bool.cond_eq_ite, Nat.ble_eq]
lemma dA_eq (s r a b c w x : ℕ) : dA s r a b c w x = if 93 ≤ pos r w x then 0 else fN 0 a b x * fN s b c (pos r w x) := by
  rw [dA, force_eq, cond_ble]; rfl
lemma dB_eq (r c d w x : ℕ) : dB r c d w x = if 93 ≤ pos r w x then 0 else fN 0 c d (pos r w x) := by
  rw [dB, force_eq, cond_ble]

lemma catN_eq : ∀ a < 35, catN a = cat a := by decide
lemma fw_eq : ∀ s : Bool, ∀ c < 3, ∀ c' < 3, ∀ x < 93, fw s c c' x = (if s then 6422 ^ 2 else 1) * (fN s.toNat c c' x : ℤ) := by
  decide +kernel
lemma fN_le : ∀ s < 2, ∀ c < 3, ∀ c' < 3, ∀ x < 93, fN s c c' x ≤ 14641 := by decide +kernel
lemma fN_low : ∀ c < 3, ∀ c' < 3, ∀ x < 4, fN 0 c c' x = 0 := by decide +kernel
lemma fN_one (c c' x : ℕ) : fN 1 c c' x = if x < 4 then 1 else 0 := by
  by_cases h : x < 4 <;> simp [fN, Nat.blt_eq, h, Bool.cond_eq_ite]

lemma le_of_inj {α β : Type} (s : Finset α) (t : Finset β) (k : α → β) (G : α → ℕ) (f : β → ℕ)
    (h : ∀ a ∈ s, G a ≠ 0 → k a ∈ t ∧ G a ≤ f (k a)) (hk : ∀ a ∈ s, ∀ a' ∈ s, k a = k a' → a = a') :
    ∑ a ∈ s, G a ≤ ∑ b ∈ t, f b := by
  rw [← sum_filter_ne_zero]
  refine (sum_le_sum fun a ha => (h a (mem_filter.1 ha).1 (mem_filter.1 ha).2).2).trans ?_
  rw [← sum_image fun a ha a' ha' => hk a (mem_filter.1 ha).1 a' (mem_filter.1 ha').1]
  exact sum_le_sum_of_subset (image_subset_iff.2 fun a ha => (h a (mem_filter.1 ha).1 (mem_filter.1 ha).2).1)

lemma digit_ge {s a b c d : ℕ} (hs : s < 2) (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (p q : ℕ) :
    ∑ k ∈ range 4 ×ˢ range 93, dA s p a b c k.1 k.2 * dB q c d k.1 k.2 ≤ dig s p q a b c d := by
  set I := range 4 ×ˢ range 93 with hI
  have hB : 372 * 372 * (14641 * 14641 * 14641) < base := by decide +kernel
  have e0 : dig s p q a b c d = vecA s p a b c * vecB q c d / base ^ 371 % base := rfl
  have eA : vecA s p a b c = ∑ k ∈ I, dA s p a b c k.1 k.2 * base ^ (93 * (3 - k.1) + (92 - k.2)) := by
    simp only [vecA, horn_eq, hI, sum_product, sum_mul, Nat.pow_eq, ← pow_mul, mul_assoc, ← pow_add]
    exact sum_congr rfl fun w _ => sum_congr rfl fun x _ => by rw [add_comm]
  have eB : vecB q c d = ∑ k ∈ I, dB q c d (3 - k.1) (92 - k.2) * base ^ (93 * (3 - k.1) + (92 - k.2)) := by
    simp only [vecB, horn_eq, force_eq, hI, sum_product, sum_mul, Nat.pow_eq, Nat.sub_eq, ← pow_mul, mul_assoc, ← pow_add]
    exact sum_congr rfl fun w _ => sum_congr rfl fun x _ => by rw [add_comm]
  have bA : ∀ k ∈ I, dA s p a b c k.1 k.2 ≤ 14641 * 14641 := fun k hk => by
    rw [dA_eq]; split_ifs with h
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul (fN_le 0 (by norm_num) a ha b hb _ (mem_range.1 (mem_product.1 hk).2))
        (fN_le s hs b hb c hc _ (not_le.1 h))
  have bB : ∀ w x, dB q c d w x ≤ 14641 := fun w x => by
    rw [dB_eq]; split_ifs with h
    · exact Nat.zero_le _
    · exact fN_le 0 (by norm_num) c hc d hd _ (not_le.1 h)
  rw [e0, eA, eB, sum_mul_sum, ← sum_product']
  generalize base = B at hB
  simp only [mul_mul_mul_comm _ (B ^ _), ← pow_add]
  rw [Zero.digit_sum (I ×ˢ I) (fun k => dA s p a b c k.1.1 k.1.2 * dB q c d (3 - k.2.1) (92 - k.2.2))
    (fun k => 93 * (3 - k.1.1) + (92 - k.1.2) + (93 * (3 - k.2.1) + (92 - k.2.2))) (x := B) (by
      refine (sum_le_card_nsmul _ _ (14641 * 14641 * 14641) fun k hk =>
        Nat.mul_le_mul (bA _ (mem_product.1 hk).1) (bB _ _)).trans_lt ?_
      rwa [card_product, hI, card_product, card_range, card_range, smul_eq_mul]) 371]
  refine le_of_inj _ _ (fun k : ℕ × ℕ => (k, (3 - k.1, 92 - k.2))) _ _ (fun k hk _ => ?_) fun _ _ _ _ h => (Prod.mk.inj h).1
  have h1 := mem_range.1 (mem_product.1 hk).1
  have h2 := mem_range.1 (mem_product.1 hk).2
  refine ⟨mem_filter.2 ⟨mem_product.2 ⟨hk, mem_product.2 ⟨mem_range.2 (by dsimp only; omega), mem_range.2 (by dsimp only; omega)⟩⟩, by
    dsimp only; omega⟩, le_of_eq ?_⟩
  dsimp only
  rw [show 3 - (3 - k.1) = k.1 by omega, show 92 - (92 - k.2) = k.2 by omega]

lemma cQ : ((139 : ℕ) : ZMod 139) = 0 := ZMod.natCast_self 139
lemma df_cast {a b : ℕ} (h : b ≤ a + 139) : ((df a b : ℕ) : ZMod 139) = a - b := by
  show ((a + 139 - b : ℕ) : ZMod 139) = _
  rw [Nat.cast_sub h, Nat.cast_add, cQ, add_zero]
lemma quo_cast (p : ℕ) {q : ℕ} (h : (q : ZMod 139) ≠ 0) : ((quo p q : ℕ) : ZMod 139) * q = p := by
  show ((p * ((q % 139) ^ 137 % 139) % 139 : ℕ) : ZMod 139) * q = p
  rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod, mul_assoc, ← pow_succ,
    ZMod.pow_card_sub_one_eq_one h, mul_one]
lemma of_cast {y : Fin 93} {n : ℕ} (h : cz y = (n : ZMod 139)) : n % 139 = y := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ 139).1 h
  rw [← this, Nat.mod_eq_of_lt (y.2.trans (by norm_num))]
lemma pos_eq {r : ℕ} {w x y : Fin 93} (h : cz y = cz w + r * (cz x - cz w)) : pos r w x = y := by
  refine of_cast (n := w + r * (x + 139 - w)) ?_
  rw [h, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by have := w.2; omega), Nat.cast_add, cQ, add_zero]
  rfl

noncomputable def gN (s : ℕ) (a b c d : Fin 35) (p : Pos) : ℕ :=
  fN 1 (cat d) (cat a) p.1 * fN 0 (cat a) (cat b) p.2.1 * fN s (cat b) (cat c) p.2.2.1 * fN 0 (cat c) (cat d) p.2.2.2

lemma gN_ne {s : ℕ} {a b c d : Fin 35} {p : Pos} (h : gN s a b c d p ≠ 0) :
    p.1.val < 4 ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.2 ∧ fN 1 (cat d) (cat a) p.1 = 1 := by
  simp only [gN, mul_ne_zero_iff, fN_one] at h
  have h0 : p.1.val < 4 := by by_contra hn; simp [hn] at h
  exact ⟨h0, fun e => h.1.1.2 (fN_low _ (cat_lt _) _ (cat_lt _) _ (e ▸ h0)),
    fun e => h.2 (fN_low _ (cat_lt _) _ (cat_lt _) _ (e ▸ h0)), by rw [fN_one, if_pos h0]⟩

lemma one_eq (s a b c d : ℕ) : one s a b c d = if d = a ∨ a = b ∨ b = c ∨ c = d then 0 else if b = d then
    (if a = c then flat s (catN a) (catN b) else 0) else if a = c then 0 else
      dig s (r1 a b c d) (r2 a b c d) (catN a) (catN b) (catN c) (catN d) := by
  rw [one, dot]
  simp only [force_eq, Bool.cond_eq_ite, Bool.or_eq_true, Nat.beq_eq, or_assoc]

lemma flat_eq (s a b : ℕ) : flat s a b = ∑ k ∈ range 4 ×ˢ range 93 ×ˢ range 93,
    fN 0 a b k.2.1 * fN s b a k.2.2 * fN 0 a b ((k.1 + 139 - k.2.1 + k.2.2) % 139) := by
  rw [flat]
  simp only [force_eq, sumTo_eq, sum_product]
  rfl

lemma r1_eq (a b c d : ℕ) : r1 a b c d = quo (df a b * df (c + d) (a + b)) (df b c * df b d) := (rfl)
lemma r2_eq (a b c d : ℕ) : r2 a b c d = quo (df a b * df a c) (df c d * df b d) := (rfl)

theorem sol_one {s : ℕ} (hs : s < 2) {a b c d : Fin 35} (da : d ≠ a) (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) :
    ∑ p ∈ univ.filter (Sol (dz a) (dz b) (dz c) (dz d)), gN s a b c d p ≤ one s a b c d := by
  have ne : ∀ {u v : Fin 35}, u ≠ v → dz u - dz v ≠ 0 := fun h e => h (dz_inj (sub_eq_zero.1 e))
  have nb : ∀ {u v : Fin 35}, u ≠ v → ¬ u.val = v.val := fun h e => h (Fin.ext e)
  have E1 : ∀ p : Pos, Sol (dz a) (dz b) (dz c) (dz d) p → (dz b - dz c) * (dz b - dz d) * (cz p.2.2.1 - cz p.1) =
      (dz a - dz b) * (dz c + dz d - (dz a + dz b)) * (cz p.2.1 - cz p.1) := fun p h => by
    linear_combination h.2 - (dz c + dz d) * h.1
  have E2 : ∀ p : Pos, Sol (dz a) (dz b) (dz c) (dz d) p → (dz c - dz d) * (dz b - dz d) * (cz p.2.2.2 - cz p.1) =
      (dz a - dz b) * (dz a - dz c) * (cz p.2.1 - cz p.1) := fun p h => by
    linear_combination (dz b + dz c) * h.1 - h.2
  rw [one_eq, if_neg (by simp only [not_or]; exact ⟨nb da, nb ab, nb bc, nb cd⟩), catN_eq _ a.2, catN_eq _ b.2,
    catN_eq _ c.2, catN_eq _ d.2]
  by_cases bd : b = d <;> by_cases ac : a = c
  · subst bd ac
    rw [if_pos rfl, if_pos rfl, flat_eq]
    have Z : ∀ p : Pos, Sol (dz a) (dz b) (dz a) (dz b) p → (p.1 + 139 - p.2.1 + p.2.2.1 : ℕ) % 139 = p.2.2.2 := fun p h => by
      refine of_cast ?_
      rw [Nat.cast_add, Nat.cast_sub (by have := p.2.1.2; omega), Nat.cast_add, cQ, add_zero]
      refine mul_left_cancel₀ (ne ab) ?_
      show _ = (dz a - dz b) * (cz p.1 - cz p.2.1 + cz p.2.2.1)
      linear_combination h.1
    refine le_of_inj _ _ (fun p : Pos => (p.1.val, p.2.1.val, p.2.2.1.val)) _ _ (fun p hp h => ⟨?_, le_of_eq ?_⟩) ?_
    · simp [(gN_ne h).1]
    · simp only [gN, (gN_ne h).2.2.2, one_mul, Z p (mem_filter.1 hp).2]
    · intro p hp q hq e
      obtain ⟨e1, e2, e3⟩ : p.1.val = q.1.val ∧ p.2.1.val = q.2.1.val ∧ p.2.2.1.val = q.2.2.1.val := by simpa using e
      have := Z p (mem_filter.1 hp).2
      rw [e1, e2, e3, Z q (mem_filter.1 hq).2] at this
      exact Prod.ext (Fin.ext e1) (Prod.ext (Fin.ext e2) (Prod.ext (Fin.ext e3) (Fin.ext this.symm)))
  · refine le_trans (le_of_eq (sum_eq_zero fun p hp => by_contra fun h => (gN_ne h).2.1 ?_)) (Nat.zero_le _)
    have := E2 p (mem_filter.1 hp).2
    rw [bd, sub_self, mul_zero, zero_mul, ← bd] at this
    exact (cz_inj ((mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero (ne ab) (ne ac)))).symm
  · refine le_trans (le_of_eq (sum_eq_zero fun p hp => by_contra fun h => (gN_ne h).2.2.1 ?_)) (Nat.zero_le _)
    have := E2 p (mem_filter.1 hp).2
    rw [ac, sub_self, mul_zero, zero_mul] at this
    exact (cz_inj ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (ne cd) (ne bd)))).symm
  · rw [if_neg (nb bd), if_neg (nb ac)]
    refine le_trans ?_ (digit_ge hs (cat_lt _) (cat_lt _) (cat_lt _) (cat_lt _) _ _)
    have lt : ∀ u v : Fin 35, v.val ≤ u.val + 139 := fun u v => by have := v.2; omega
    have P : ∀ (u v : Fin 35) (m : ℕ) (w x y : Fin 93), u ≠ v → (dz u - dz v) * (dz b - dz d) * (cz y - cz w) =
        (m : ZMod 139) * (cz x - cz w) → pos (quo m (df u v * df b d)) w x = y := fun u v m w x y uv h => by
      have e : ((df u v * df b d : ℕ) : ZMod 139) = (dz u - dz v) * (dz b - dz d) := by
        rw [Nat.cast_mul, df_cast (lt _ _), df_cast (lt _ _)]; rfl
      have n0 := mul_ne_zero (ne uv) (ne bd)
      have k := quo_cast m (e ▸ n0)
      rw [e] at k
      refine pos_eq (mul_left_cancel₀ n0 ?_)
      linear_combination h - (cz x - cz w) * k
    have Y : ∀ p : Pos, Sol (dz a) (dz b) (dz c) (dz d) p → pos (r1 a b c d) p.1 p.2.1 = p.2.2.1 := fun p h =>
      r1_eq _ _ _ _ ▸ P b c _ _ _ _ bc ((E1 p h).trans (by
        rw [Nat.cast_mul, df_cast (lt _ _), df_cast (by have := a.2; have := b.2; omega)]
        simp only [Nat.cast_add, dz]))
    have Z : ∀ p : Pos, Sol (dz a) (dz b) (dz c) (dz d) p → pos (r2 a b c d) p.1 p.2.1 = p.2.2.2 := fun p h =>
      r2_eq _ _ _ _ ▸ P c d _ _ _ _ cd ((E2 p h).trans (by rw [Nat.cast_mul, df_cast (lt _ _), df_cast (lt _ _)]; rfl))
    refine le_of_inj _ _ (fun p : Pos => (p.1.val, p.2.1.val)) _ _ (fun p hp h => ⟨?_, le_of_eq ?_⟩) ?_
    · simp [(gN_ne h).1]
    · simp only [gN, (gN_ne h).2.2.2, one_mul, dA_eq, dB_eq, Y p (mem_filter.1 hp).2, Z p (mem_filter.1 hp).2,
        if_neg (not_le.2 p.2.2.1.2), if_neg (not_le.2 p.2.2.2.2)]
    · intro p hp q hq e
      obtain ⟨e1, e2⟩ : p.1.val = q.1.val ∧ p.2.1.val = q.2.1.val := by simpa using e
      have y := Y p (mem_filter.1 hp).2
      have z := Z p (mem_filter.1 hp).2
      rw [e1, e2] at y z
      exact Prod.ext (Fin.ext e1) (Prod.ext (Fin.ext e2) (Prod.ext
        (Fin.ext (y.symm.trans (Y q (mem_filter.1 hq).2))) (Fin.ext (z.symm.trans (Z q (mem_filter.1 hq).2)))))

end MoulinTracked.Proof.Lines35.Tight
