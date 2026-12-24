import Sylvanite.Proof.Impl.NizkVecK
/-! Lazy accumulators over `K`. -/
open Aeneas Aeneas.Std sylvanite_core Finset

namespace Sylvanite.Impl
open VecK
variable {q : ℕ} {z : zq.Zq} [Fact q.Prime] {e : ℕ} [NeZero e] {β : ZMod q}

/-- `acc` holds `g`, spread over the powers `Y^0..Y^(2e-2)`, after at most `k` calls on each accumulator. -/
def KAcc (acc : List zq.AccVec) (len k : ℕ) (g : ℕ → Kx e β) : Prop :=
  acc.length = 2 * e - 1 ∧ ∃ F : ℕ → ℕ → ZMod q, (∀ i < 2 * e - 1, AccVec.Rep q acc[i]! len k (F i)) ∧
    ∀ c < len, g c = ∑ i ∈ range (2 * e - 1), F i c • Kx.y e β ^ i

omit [NeZero e] in
theorem KAcc.congr {acc len k k'} {f g : ℕ → Kx e β} (h : KAcc acc len k f) (hk : k ≤ k') (hfg : ∀ c < len, f c = g c) :
    KAcc acc len k' g :=
  let ⟨l, F, h1, h2⟩ := h
  ⟨l, F, fun i hi => acc_mono (h1 i hi) hk, fun c hc => hfg c hc ▸ h2 c hc⟩

omit [NeZero e] in
/-- Adding `d` to accumulator `t` adds `d Y^t`. -/
theorem sum_update_pow (F : ℕ → ℕ → ZMod q) {t n : ℕ} (ht : t < n) (d : ℕ → ZMod q) (c : ℕ) :
    ∑ i ∈ range n, (Function.update F t (fun c => F t c + d c)) i c • Kx.y e β ^ i =
      ∑ i ∈ range n, F i c • Kx.y e β ^ i + d c • Kx.y e β ^ t := by
  have : ∀ i, (Function.update F t (fun c => F t c + d c)) i c = F i c + if i = t then d c else 0 := fun i => by
    rw [Function.update_apply]; split <;> simp [*]
  simp [this, add_smul, sum_add_distrib, ite_smul, ht]

theorem kacc_new_spec (β : ZMod q) (E len : Usize) (hE : E.val = e) (he : e ≤ 8) :
    nizk_vec.kacc_new E len ⦃ o => KAcc (β := β) (e := e) o.val len.val 0 fun _ => 0 ⦄ := by
  have h0 := NeZero.ne e
  unfold nizk_vec.kacc_new
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  unfold nizk_vec.kacc_new_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec zq.AccVec × Usize) => 2 * e - 1 - p.2.val)
    (fun p => p.2.val ≤ 2 * e - 1 ∧ p.1.val.length = p.2.val ∧ ∀ i < p.2.val, AccVec.Rep q p.1.val[i]! len.val 0 fun _ => 0)
  · rintro ⟨y, i⟩ ⟨h2, h3, h4⟩
    dsimp only at h2 h3 h4 ⊢
    unfold nizk_vec.kacc_new_loop.body
    step as ⟨a1, ha1⟩
    step as ⟨b1, hb1⟩
    split
    · have hi : i.val < 2 * e - 1 := by scalar_tac
      step with AccVec.new_spec q as ⟨s, hs⟩
      step as ⟨o, ho⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by simp [ho, h3, hi1], fun j hj => ?_, by omega⟩
      rw [ho, get_push _ _ _ (by omega)]
      split
      · exact h4 j (by omega)
      · exact hs
    · have e' : i.val = 2 * e - 1 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h3.trans e', fun _ _ => 0, fun j hj => h4 j (by omega), by simp⟩
  · exact ⟨by simp, rfl, by simp⟩

theorem kacc_mac_plane_spec (h : Zq.WF z q) (he : e ≤ 8) (acc : alloc.vec.Vec zq.AccVec) (i : Usize) (a : Slice U64)
    (b : Slice VecU) {len k u} {s g : ℕ → Kx e β} (hs : KAcc acc.val len k s) (hk : k < 2 ^ 15) (hi : i.val < e)
    (ha : IsVec q len a.val u) (hg : IsKVec len b.val g) :
    nizk_vec.kacc_mac_plane z acc i a b ⦃ o => KAcc o.val len (k + 1) fun c => s c + (u c • Kx.y e β ^ i.val) * g c ⦄ := by
  have hb := hg.le
  have la := ha.len
  unfold nizk_vec.kacc_mac_plane nizk_vec.kacc_mac_plane_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec zq.AccVec × Usize) => e - p.2.val)
    (fun p => p.2.val ≤ b.val.length ∧ p.1.val.length = 2 * e - 1 ∧ ∃ F : ℕ → ℕ → ZMod q,
      (∀ t < 2 * e - 1, AccVec.Rep q p.1.val[t]! len (if t < i.val + p.2.val then k + 1 else k) (F t)) ∧
      ∀ c < len, s c + ∑ j ∈ range p.2.val, (u c * kco (g c) j) • Kx.y e β ^ (i.val + j) =
        ∑ t ∈ range (2 * e - 1), F t c • Kx.y e β ^ t)
  · rintro ⟨y, j⟩ ⟨h2, h3, F, h4, h5⟩
    dsimp only at h2 h3 h4 h5 ⊢
    unfold nizk_vec.kacc_mac_plane_loop.body
    dsimp only
    split
    · have hj : j.val < b.val.length := by scalar_tac
      step as ⟨t, ht⟩
      have tl : t.val < 2 * e - 1 := by omega
      step as ⟨av, back, hav, hback⟩
      step with idx_spec as ⟨v, hv⟩
      have row := hg.row _ hj
      have r0 := h4 _ tl
      rw [if_neg (by omega), getElem!_pos y.val t.val (by omega), ← hav] at r0
      step with AccVec.mac_spec h r0 hk as ⟨av1, h1⟩
      · exact ha.bd
      · rw [deref_val, hv]; exact row.bd
      · simp only [Slice.length, deref_val, hv, row.len, la, le_refl]
      step as ⟨j1, hj1⟩
      have e1 : (back av1).val = y.val.set t.val av1 := by simp [hback]
      refine ⟨by omega, by rw [e1]; simpa using h3,
        ⟨Function.update F t.val (fun c => F t.val c + u c * kco (g c) j.val), fun t' ht' => ?_, fun c hc => ?_⟩, by omega⟩
      · rw [e1, kget_set _ _ (by omega)]
        by_cases c : t' = t.val
        · subst c
          rw [if_pos rfl, if_pos (by omega), Function.update_self]
          exact acc_congr h1 fun c hc => by rw [deref_val, hv, ha.val c hc, row.val c hc]
        · rw [if_neg c, Function.update_of_ne c]
          exact acc_mono (h4 t' ht') (by split_ifs <;> omega)
      · rw [sum_update_pow F tl, ← h5 c hc, hj1, sum_range_succ, ht, add_assoc]
    · have e' : j.val = b.val.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨h3, F, fun t ht => acc_mono (h4 t ht) (by split_ifs <;> omega), fun c hc => ?_⟩
      rw [← h5 c hc, e']
      dsimp only
      conv_lhs => rw [hg.comb hc, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by rw [smul_mul_smul_comm, pow_add]
  · obtain ⟨l, F, h1, h2⟩ := hs
    exact ⟨by simp, l, F, fun t ht => acc_mono (h1 t ht) (by split_ifs <;> omega), fun c hc => by simpa using h2 c hc⟩

@[step] theorem kacc_mac_spec (h : Zq.WF z q) (he : e ≤ 8) (acc : alloc.vec.Vec zq.AccVec) (a b : Slice VecU) {len k}
    {s f g : ℕ → Kx e β} (hs : KAcc acc.val len k s) (hk : k + e ≤ 2 ^ 15) (hf : IsKVec len a.val f)
    (hg : IsKVec len b.val g) :
    nizk_vec.kacc_mac z acc a b ⦃ o => KAcc o.val len (k + e) fun c => s c + f c * g c ⦄ := by
  have ha := hf.le
  unfold nizk_vec.kacc_mac nizk_vec.kacc_mac_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec zq.AccVec × Usize) => e - p.2.val)
    (fun p => p.2.val ≤ a.val.length ∧ KAcc p.1.val len (k + p.2.val)
      fun c => s c + (∑ i ∈ range p.2.val, kco (f c) i • Kx.y e β ^ i) * g c)
  · rintro ⟨y, i⟩ ⟨h2, h3⟩
    dsimp only at h2 h3 ⊢
    unfold nizk_vec.kacc_mac_loop.body
    dsimp only
    split
    · have hi : i.val < a.val.length := by scalar_tac
      step with idx_spec as ⟨v, hv⟩
      have row : IsVec q len (alloc.vec.Vec.deref v).val fun c => kco (f c) i.val := by
        rw [deref_val, hv]; exact hf.row _ hi
      step with kacc_mac_plane_spec h he y i _ b h3 (by omega) (by omega) row hg as ⟨o, ho⟩
      step as ⟨i1, hi1⟩
      exact ⟨by omega, ho.congr (by omega) fun c _ => by rw [hi1, sum_range_succ, add_mul, add_assoc], by omega⟩
    · have e' : i.val = a.val.length := by scalar_tac
      simp only [WP.spec_ok]
      exact h3.congr (by omega) fun c hc => by rw [e', ← hf.comb hc]
  · exact ⟨by simp, hs.congr (by simp) fun c _ => by simp⟩

@[step] theorem kacc_finish_spec (h : Zq.WF z q) (he : e ≤ 8) (E : Usize) (b : U64) (acc : Slice zq.AccVec) {len k}
    {s : ℕ → Kx e β} (hE : E.val = e) (hb : b.val < q) (hβ : (b.val : ZMod q) = β) (hs : KAcc acc.val len k s)
    (hk : k ≤ 2 ^ 15) :
    nizk_vec.kacc_finish z E b acc ⦃ o => o.val.length = e ∧ IsKVec len o.val s ⦄ := by
  obtain ⟨l, F, h1, h2⟩ := hs
  have hq := h.lt
  unfold nizk_vec.kacc_finish nizk_vec.kacc_finish_loop
  dsimp only
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec VecU × Usize) => e - p.2.val)
    (fun p => p.2.val ≤ e ∧ IsMat q p.2.val len p.1.val fun i c => kco (s c) i)
  · rintro ⟨y, i⟩ ⟨h3, h4⟩
    dsimp only at h3 h4 ⊢
    unfold nizk_vec.kacc_finish_loop.body
    have hl := h4.len
    split
    · have hi : i.val < e := by scalar_tac
      have b1 : i.val < acc.length := by simp only [Slice.length]; omega
      step with idx_spec as ⟨av, hav⟩
      step with AccVec.finish_spec h (hav ▸ h1 i.val (by omega)) hk as ⟨lo, l1, l2, l3⟩
      have hlo : IsVec q len lo.val (F i.val) := ⟨l1, l2, l3⟩
      step as ⟨i1, hi1⟩
      apply WP.spec_bind (Pₘ := fun o : alloc.vec.Vec VecU => IsMat q (i.val + 1) len o.val fun i c => kco (s c) i)
      · split
        · have a1 : i.val + 1 < e := by scalar_tac
          step as ⟨t, ht⟩
          have b2 : t.val < acc.length := by simp only [Slice.length]; omega
          step with idx_spec as ⟨aw, haw⟩
          step with AccVec.finish_spec h (haw ▸ h1 t.val (by omega)) hk as ⟨hi', m1, m2, m3⟩
          have hhi : IsVec q len (alloc.vec.Vec.deref hi').val (F t.val) := by rw [deref_val]; exact ⟨m1, m2, m3⟩
          step with nvscale_spec h _ b hhi as ⟨v, hv⟩
          step with nvadd_spec h (alloc.vec.Vec.deref lo) (alloc.vec.Vec.deref v)
            (by rw [deref_val]; exact hlo) (by rw [deref_val]; exact hv) as ⟨w, hw⟩
          step as ⟨o, ho⟩
          refine ho ▸ mat_push h4 (hw.congr fun c hc => ?_)
          rw [h2 c hc, kco_wide (fun j => F j c) hi, if_pos a1, hβ, ht, hE]
        · have a1 : ¬ i.val + 1 < e := by scalar_tac
          step as ⟨o, ho⟩
          refine ho ▸ mat_push h4 (hlo.congr fun c hc => ?_)
          rw [h2 c hc, kco_wide (fun j => F j c) hi, if_neg a1, add_zero]
      · intro o ho
        simp only [WP.spec_ok]
        exact ⟨by omega, hi1 ▸ ho, by omega⟩
    · have e' : i.val = e := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨hl.trans e', (isKVec_iff (hl.trans e')).2 (e' ▸ h4)⟩
  · exact ⟨by simp, mat_nil⟩

end Sylvanite.Impl
