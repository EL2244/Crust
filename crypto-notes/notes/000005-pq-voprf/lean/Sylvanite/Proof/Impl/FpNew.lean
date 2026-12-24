import Mathlib.Tactic
import Sylvanite.Proof.Impl.FpBytes
import Sylvanite.Proof.Impl.ZqNew
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ} {c : fp.FpCtx L} {a b : fp.Fp L} {x y : ZMod p}

theorem fp_double_spec {P : Array U32 L} (hp : POk L.val p) (hP : Norm P) (he : lv P = p)
    (v : Array U32 L) (hv : Norm v) (hlt : lv v < p) (k : Usize) :
    fp.double P v k ⦃ r => Norm r ∧ lv r < p ∧ (lv r : ZMod p) = lv v * 2 ^ k.val ⦄ := by
  unfold fp.double fp.double_loop
  have := hp.lt
  apply loop.spec_decr_nat (fun (s : Array U32 L × Usize) => k.val - s.2.val)
    (fun s => s.2.val ≤ k.val ∧ Norm s.1 ∧ lv s.1 < p ∧ (lv s.1 : ZMod p) = lv v * 2 ^ s.2.val)
  · rintro ⟨r, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold fp.double_loop.body
    split
    · have hi : i.val < k.val := by scalar_tac
      step with add_limbs_spec r r h2 h2 (by omega) as ⟨s, s1, s2⟩
      step with csub_mod hP he s s1 (by omega) as ⟨t, t1, t2, t3⟩
      step as ⟨j, hj⟩
      exact ⟨by omega, t1, t2, by rw [t3, s2, Nat.cast_add, h4, hj]; ring, by omega⟩
    · have : i.val = k.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h2, h3, this ▸ h4⟩
  · exact ⟨by simp, hv, hlt, by simp⟩

theorem fp_copy_words_spec (w : Slice U64) (h : w.val.length ≤ L.val) :
    fp.copy_words L w ⦃ r => r.val.take w.val.length = w.val ⦄ := by
  unfold fp.copy_words fp.copy_words_loop
  apply loop.spec_decr_nat (fun (s : Array U64 L × Usize) => w.val.length - s.2.val)
    (fun s => ∀ j < s.2.val, (h1 : j < s.1.val.length) → (h2 : j < w.val.length) → s.1.val[j] = w.val[j])
  · rintro ⟨r, i⟩ h1
    dsimp only at h1 ⊢
    have hl : r.val.length = L.val := by simp
    unfold fp.copy_words_loop.body
    dsimp only
    split
    · have hi : i.val < w.val.length := by scalar_tac
      step as ⟨u, hu⟩
      step as ⟨r1, hr1⟩
      step as ⟨j, hj⟩
      subst hr1
      refine ⟨fun t ht a1 a2 => ?_, by omega⟩
      simp only [Array.set_val_eq, List.getElem_set]
      split_ifs with e
      · subst e; exact hu
      · exact h1 t (by omega) _ _
    · have hi : w.val.length ≤ i.val := by scalar_tac
      simp only [WP.spec_ok]
      apply List.ext_getElem (by simp; omega)
      intro t a1 a2
      rw [List.getElem_take]; exact h1 t (by omega) _ _
  · simp

theorem ninv_nat {u i j : ℕ} (h1 : i < 2 ^ 32) (h2 : i * u % 2 ^ 32 = 1)
    (hj : j = (0 + (2 ^ 64 - i)) % 2 ^ 64 % 2 ^ 29) : (j * u + 1) % 2 ^ 29 = 0 := by
  have a : j + i ≡ 0 [MOD 2 ^ 29] := by unfold Nat.ModEq; omega
  have b : i * u ≡ 1 [MOD 2 ^ 29] := by unfold Nat.ModEq; omega
  have : j * u + 1 ≡ (j + i) * u [MOD 2 ^ 29] := by rw [add_mul]; exact b.symm.add_left _
  simpa [Nat.ModEq] using this.trans (a.mul_right u)

theorem fp_new_spec (w : Slice U64) (nbytes : Usize) (hp : POk L.val p) (hw : wordsVal w.val = p)
    (hlen : w.val.length ≤ L.val) (h2 : 2 ≤ p % 2 ^ 64) (hlo : p ≤ 256 ^ nbytes.val)
    (hhi : 8 * nbytes.val ≤ 29 * L.val) :
    fp.FpCtx.new L w nbytes ⦃ c => FpCtx.WF c p ∧ c.nbytes = nbytes ⦄ := by
  unfold fp.FpCtx.new
  have := hp.lt; have := hp.gt; have := hp.lo; have := hp.hi; have := hp.odd
  step with from_words_raw_spec (L := L) w (by omega) as ⟨P, P1, P2⟩
  rw [hw] at P2
  step as ⟨l, hl⟩
  have el : l.val = g32 P 0 := by rw [hl, g32, getElem!_pos]
  have := lv_mod P1 (by omega)
  step as ⟨u, hu⟩
  have eu : u.val = g32 P 0 := by
    rw [hu, UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide), el]
  step with inv32_spec u (by omega) as ⟨i, i1, i2⟩
  step as ⟨n0, hn0⟩
  step as ⟨n, hn⟩
  have en : n.val = (0 + (2 ^ 64 - i.val)) % 2 ^ 64 % 2 ^ 29 := by
    have : fp.M29.val = 2 ^ 29 - 1 := by unfold fp.M29; rfl
    rw [hn, UScalar.val_and, this, Nat.and_two_pow_sub_one_eq_mod, hn0, wsub]; rfl
  step with fp_unit_spec (L := L) (by omega) as ⟨e, e1, e2⟩
  step as ⟨k, hk⟩
  step with fp_double_spec hp P1 P2 e e1 (by omega) k as ⟨o, o1, o2, o3⟩
  step with fp_double_spec hp P1 P2 o o1 o2 64#usize as ⟨s, s1, s2, s3⟩
  step with fp_double_spec hp P1 P2 o o1 o2 k as ⟨r, r1, r2, r3⟩
  step with fp_copy_words_spec (L := L) w hlen as ⟨m, hm⟩
  have hml : m.val.length = L.val := by simp
  have hne : 0 < w.val.length := by
    by_contra h
    rw [List.length_eq_zero_iff.1 (by omega : w.val.length = 0)] at hw
    simp [wordsVal] at hw; omega
  have d0 := wordsVal_drop w.val hne
  rw [List.drop_zero, hw] at d0
  have := u64_lt w.val[0]
  step as ⟨v, hv⟩
  have ev : v = w.val[0] := by
    rw [hv, List.getElem_of_eq hm.symm hne, List.getElem_take]
  have : 2 ≤ v.val := by rw [ev]; omega
  step as ⟨v2, hv2⟩
  step as ⟨m2, hm2⟩
  rw [e2, hk] at o3
  rw [hk] at r3
  refine ⟨⟨hp, P1, P2, en ▸ Nat.mod_lt _ (by norm_num), ninv_nat i1 (eu ▸ i2) en⟩, ⟨o1, o2, by simpa using o3⟩,
    ⟨s1, s2, by rw [s3, o3]; simp [mul_comm]⟩, ⟨r1, r2, by rw [r3, o3]; simp⟩, by simpa using hlen, ?_,
    hlo, hhi⟩
  have t : m2.val.take w.val.length = w.val.set 0 v2 := by
    rw [hm2, Array.set_val_eq, List.take_set, hm]; rfl
  have d1 := wordsVal_drop (w.val.set 0 v2) (i := 0) (by simpa using hne)
  rw [List.drop_zero, List.getElem_set_self, List.drop_set_of_lt (by omega)] at d1
  show wordsVal (m2.val.take w.val.length) + 2 = p
  rw [t, d1, d0, ← ev]; omega

end Sylvanite.Impl
