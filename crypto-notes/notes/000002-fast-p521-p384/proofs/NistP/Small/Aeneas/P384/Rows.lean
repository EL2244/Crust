import NistP.Small.Aeneas.P384.Words
/-! # The sums of products -/
namespace NistP.Small.Aeneas.F384
open _root_.Aeneas _root_.Aeneas.Std WP fastp
set_option exponentiation.threshold 1000

theorem row_spec (x y : Six) (t : Std.Array U64 12#usize) (i lo : Usize) (hi : i.val < 6) (hl : lo.val ≤ 6) :
    p384.rows_loop0_loop0 { start := lo, «end» := 6#usize } x y t i 0#u64 ⦃ r => (∀ k, i.val + 6 ≤ k → z r.1.val k = z t.val k) ∧
      num r.1.val + 2 ^ (64 * (i.val + 6)) * r.2.val + 2 ^ (64 * i.val) * z y.val i.val * upto x.val lo.val = num t.val + 2 ^ (64 * i.val) * z y.val i.val * upto x.val 6 ⦄ := by
  unfold p384.rows_loop0_loop0
  apply loop.spec_decr_nat (fun s => 6 - s.1.start.val) fun s => s.1.end = 6#usize ∧ s.1.start.val ≤ 6 ∧ (∀ k, i.val + 6 ≤ k → z s.2.1.val k = z t.val k) ∧
    num s.2.1.val + 2 ^ (64 * (i.val + s.1.start.val)) * s.2.2.val + 2 ^ (64 * i.val) * z y.val i.val * upto x.val lo.val =
      num t.val + 2 ^ (64 * i.val) * z y.val i.val * upto x.val s.1.start.val
  · rintro ⟨r, a, c⟩ ⟨he, hs, hk, hn⟩
    simp only at he hs hk hn
    unfold p384.rows_loop0_loop0.body
    step as ⟨o, r', h1, h2⟩
    split at h1
    · obtain ⟨rfl, h1⟩ := h1
      have h6 : r.start.val < 6 := by scalar_tac
      simp only
      step as ⟨u, hu⟩; step as ⟨u', hu'⟩; step as ⟨v, hv⟩; step as ⟨v', hv'⟩
      have b : u'.val * v'.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
      step as ⟨m, hm⟩; step as ⟨k, hk'⟩; step as ⟨w, hw⟩; step as ⟨w', hw'⟩; step as ⟨s, hs'⟩; step as ⟨c', hc'⟩; step as ⟨p, hp⟩
      step as ⟨l, hl'⟩; step as ⟨h, hh⟩; step as ⟨h', hh'⟩; step as ⟨a', ha'⟩
      have e : l.val + 2 ^ 64 * h'.val = z x.val r.start.val * z y.val i.val + z a.val k.val + c.val := by
        rw [← hu, ← hv, ← hw, show u.val = u'.val by scalar_tac, show v.val = v'.val by scalar_tac, ← hm]
        have : p.val < 2 ^ 128 := by scalar_tac
        simp only [hl', hh', UScalar.cast_val_eq, hh, Nat.shiftRight_eq_div_pow, UScalarTy.numBits]
        have : w'.val = w.val := by scalar_tac
        have : c'.val = c.val := by scalar_tac
        omega
      have n := num_set a.val k.val l (by scalar_tac)
      refine ⟨h2.trans he, by omega, fun j hj => ?_, ?_, by omega⟩
      · rw [ha', Array.set_val_eq, z_set _ _ _ _ (by scalar_tac), if_neg (by omega), hk j hj]
      · rw [ha', Array.set_val_eq, h1, upto]
        rw [hk'] at n e
        rw [hk', show 64 * (i.val + (r.start.val + 1)) = 64 * (i.val + r.start.val) + 64 by ring, pow_add]
        rw [mul_add 64, pow_add] at n hn ⊢
        zify at n hn e ⊢
        linear_combination n + hn + 2 ^ (64 * i.val) * 2 ^ (64 * r.start.val) * e
    · obtain ⟨rfl, h1⟩ := h1
      have : r.start.val = 6 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hn; exact ⟨hk, hn⟩
  · exact ⟨rfl, hl, fun _ _ => rfl, by simp⟩

/-- What is left out if upper. -/
def below (x y : List U64) (upper : Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => below x y upper i + 2 ^ (64 * i) * z y i * upto x (if upper then i + 1 else 0)

@[step] theorem rows_spec (x y : Six) (upper : Bool) : p384.rows x y upper ⦃ r => num r.val + below x.val y.val upper 6 = num x.val * num y.val ⦄ := by
  unfold p384.rows p384.rows_loop0
  apply loop.spec_decr_nat (fun s => 6 - s.1.start.val) fun s => s.1.end = 6#usize ∧ s.1.start.val ≤ 6 ∧ (∀ k, s.1.start.val + 6 ≤ k → z s.2.val k = 0) ∧
    num s.2.val + below x.val y.val upper s.1.start.val = upto x.val 6 * upto y.val s.1.start.val
  · rintro ⟨r, a⟩ ⟨he, hs, hk, hn⟩
    simp only at he hs hk hn
    unfold p384.rows_loop0.body
    step as ⟨o, r', h1, h2⟩
    split at h1
    · obtain ⟨rfl, h1⟩ := h1
      have h6 : r.start.val < 6 := by scalar_tac
      simp only
      apply spec_bind (Pₘ := fun l : Usize => l.val = if upper then r.start.val + 1 else 0)
      · cases upper <;> simp only [if_true, Bool.false_eq_true, if_false] <;> step*
      intro lo hlo
      step with row_spec as ⟨t, c, ht, hc⟩
      · split at hlo <;> omega
      step as ⟨k, hk'⟩; step as ⟨a', ha'⟩
      have n := num_set t.val k.val c (by scalar_tac)
      rw [hk', ht _ le_rfl, hk _ le_rfl] at n
      refine ⟨h2.trans he, by omega, fun j hj => ?_, ?_, by omega⟩
      · rw [ha', Array.set_val_eq, z_set _ _ _ _ (by scalar_tac), if_neg (by omega), ht j (by omega), hk j (by omega)]
      · rw [ha', Array.set_val_eq, h1, upto.eq_2 y.val, below, ← hlo, hk']
        zify at n hn hc ⊢
        linear_combination n + hn + hc
    · obtain ⟨rfl, h1⟩ := h1
      have : r.start.val = 6 := by scalar_tac
      simp only [spec_ok, num_all x, num_all y]
      rw [this] at hn; exact hn
  · refine ⟨rfl, by simp, fun k _ => ?_, by simp [below, upto, List.replicate]⟩
    simp only [z, Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

end NistP.Small.Aeneas.F384
