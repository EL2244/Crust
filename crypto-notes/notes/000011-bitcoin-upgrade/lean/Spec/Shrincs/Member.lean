import Spec.Shrincs.Build
import Spec.Shrincs.Digits
/-! The conditions on positions, paths and few-time keys. -/
namespace Upgrade.Shrincs
open ManyKeys Scheme
variable {n tries : ℕ}

theorem isLink_iff (p : Pos) : (scheme n tries).IsLink p ↔
    (∃ k c j, p = .wotsTwLink k c j) ∨ ∃ k c j, p = .wotsCLink k c j := Sum.exists

theorem climbs_xmss (l t) : ∀ m z i, z + m = 9 → i < 2 ^ m →
    (scheme n tries).Climbs (.xmssNode l t (fin _ z) (fin _ i)) (xmssPath l t m z i) (.xmssNode l t 9 0)
  | 0, z, i, a, b => by obtain rfl : z = 9 := a; obtain rfl : i = 0 := by omega
                        rfl
  | m + 1, z, i, a, b => by
    have : 2 ^ (m + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨?_, fun j _ => by simp [Node, isLink_iff, Tw.ins], ?_⟩
    · simp [Tw.ins, Fin.ext_iff, Tw.ar]; omega
    · convert climbs_xmss l t m (z + 1) (i / 2) (by omega) (by omega) using 1
      simp [Tw.out, Fin.ext_iff]; omega

theorem climbs_fxmss : ∀ m z i, z + m = 255 → i < 2 ^ m → i < 2 ^ 64 →
    (scheme n tries).Climbs (.fxmssNode (fin _ z) (fin _ i)) (fxmssPath m z i) (.fxmssNode 255 0)
  | 0, z, i, a, b, _ => by obtain rfl : z = 255 := a; obtain rfl : i = 0 := by omega
                           rfl
  | m + 1, z, i, a, b, c => by
    refine ⟨?_, fun j _ => by simp [Node, isLink_iff, Tw.ins], ?_⟩
    · simp [Tw.ins, Fin.ext_iff, Tw.ar]; omega
    · convert climbs_fxmss m (z + 1) (i / 2) (by omega) (by omega) (by omega) using 1
      simp [Tw.out, Fin.ext_iff]; omega

theorem stacks_hypertree : ∀ m l t k, l + m = 5 → m < 5 → t < 2 ^ (9 * m) →
    k = t % 512 → (scheme n tries).Stacks (.xmssNode (fin _ (l - 1)) (fin _ t) 9 0) (hypertree m l (t / 512) k)
      (.xmssNode 4 0 9 0)
  | 0, l, t, k, a, _, b, _ => by obtain rfl : l = 5 := a; obtain rfl : t = 0 := by omega
                                 rfl
  | m + 1, l, t, k, a, a', b, c => by
    have : 2 ^ (9 * (m + 1)) ≤ 2 ^ 36 := Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨?_, stacks_hypertree m (l + 1) (t / 512) _ (by omega) (by omega) ?_ rfl⟩
    · have : fin 5 l ≠ 0 := by simp [Fin.ext_iff]; omega
      show (if fin 5 l = 0 then _ else _) = _
      rw [ite_eq_right this]
      simp [Fin.ext_iff, Fin.sub_def]; omega
    · rw [Nat.mul_succ, pow_add] at b; omega

theorem forsIndex_div (d j) : forsIndex d j / 2 ^ 13 = j := by
  have := base2b_lt (d / 2 ^ 120) 136 13 j
  unfold forsIndex; omega

theorem pos_forsPlan (t k i) : ∀ z ≤ 13,
    pos (S := scheme n tries) (forsPlan t k i z) = .forsNode t k (fin _ z) (fin _ (i / 2 ^ z))
  | 0, _ => by simp [forsPlan, pos, Tw.out]
  | z + 1, h => by simp [forsPlan, pos, Tw.out, Fin.ext_iff]; omega

theorem xor_one (x : ℕ) : x ^^^ 1 = 2 * (x / 2) + (1 - x % 2) := by
  rcases Nat.even_or_odd x with h | h
  · rw [Nat.xor_one_of_even h]; obtain ⟨y, rfl⟩ := h; omega
  · rw [Nat.xor_one_of_odd h]; obtain ⟨y, rfl⟩ := h; omega

theorem fits_forsPlan (t k i) (hi : i < 81920) : ∀ z ≤ 13, Fits (S := scheme n tries) (forsPlan t k i z)
  | 0, _ => fun _ => ⟨rfl, trivial⟩
  | z + 1, h => fun b => by
    have : i / 2 ^ z ≤ i := Nat.div_le_self _ _
    have : b.1 < 2 := b.2
    dsimp only
    split_ifs with e
    · refine ⟨?_, fits_forsPlan t k i hi z (by omega)⟩
      rw [pos_forsPlan _ _ _ _ (by omega)]
      simp [e, Tw.ar, Tw.ins, Fin.ext_iff, pow_succ, ← Nat.div_div_eq_div_mul]; omega
    · refine ⟨?_, trivial⟩
      simp [Fin.ext_iff, Tw.ar] at e
      simp [pos, Tw.ins, Fin.ext_iff, pow_succ, ← Nat.div_div_eq_div_mul, xor_one, Tw.ar]; omega

theorem reads_forsPlan (t k i p) : ∀ z, Reads (S := scheme n tries) p (forsPlan t k i z) ↔
    p = .forsSk t k (fin _ i) ∨ ∃ y < z, p = .forsNode t k (fin _ y) (fin _ (i / 2 ^ y ^^^ 1))
  | 0 => by simp [forsPlan, Reads]
  | z + 1 => by
    have ih := reads_forsPlan t k i p z
    have two : ∀ (c : Fin 2) (f : Fin 2 → Prop), (∃ b, f b) ↔ f c ∨ f (c + 1) := by
      intro c f; fin_cases c <;> simp [Fin.exists_fin_two, or_comm]
    have ne : ∀ c : Fin 2, c + 1 ≠ c := by decide
    simp only [forsPlan, Reads]
    rw [two (fin 2 (i / 2 ^ z)), ite_eq_left rfl, ite_eq_right (ne _), ih, or_assoc, Nat.exists_lt_succ_right]
    rfl

end Upgrade.Shrincs
