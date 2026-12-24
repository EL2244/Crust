import Sylvanite.Proof.Impl.NttLayer
import Sylvanite.Proof.Impl.ZqMul
import Sylvanite.Proof.Impl.RingDefs
/-! ntt.rs: the root table, the transform and its inverse. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
open NttMath
variable {z : zq.Zq} {q : ℕ}

theorem one_shl_spec (n : Usize) (hn : n.val ≤ 24) : (1#usize <<< n : Result Usize) ⦃ r => r.val = 2 ^ n.val ⦄ := by
  have h32 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have : 2 ^ n.val < Usize.size := by
    rw [Usize.size, Usize.numBits, UScalarTy.numBits]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt this]

theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rw [Usize.max_def]; cases System.Platform.numBits_eq <;> simp_all [Usize.numBits]

/-- The first n entries of r are ψ^brv(k). -/
def Roots (q logn : ℕ) (ψ : ZMod q) (r : List U64) (n : ℕ) : Prop :=
  r.length = 2 ^ logn ∧ Bd q r ∧ ∀ k < n, vw q r k = ψ ^ brv logn k

theorem roots_fill_spec (h : Zq.WF z q) {logn s : ℕ} {ψ : ZMod q} (r : alloc.vec.Vec U64) (m : Usize)
    {t : zq.Tw} (hs : s < logn) (hm : m.val = 2 ^ s) (ht : Tw.Rep q t (ψ ^ 2 ^ (logn - 1 - s)))
    (hr : Roots q logn ψ r.val m.val) :
    ntt.roots_fill z r m t ⦃ r' => Roots q logn ψ r'.val (2 * m.val) ⦄ := by
  unfold ntt.roots_fill ntt.roots_fill_loop
  have := h.lt
  have hle : 2 * m.val ≤ 2 ^ logn := by
    rw [hm, ← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U64 × Usize) => m.val - p.2.val)
    (fun p => p.2.val ≤ m.val ∧ Roots q logn ψ p.1.val (m.val + p.2.val))
  · rintro ⟨c, k⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold ntt.roots_fill_loop.body
    have : c.val.length ≤ Usize.max := c.property
    split
    · have hk : k.val < m.val := by scalar_tac
      step as ⟨u, hu⟩
      have bu : u.val < q := hu ▸ h3.get (by omega)
      step with mul_tw_spec h ht as ⟨v, bv, ev⟩
      step as ⟨i, hi⟩
      step as ⟨_, back, _, hb⟩
      step as ⟨k1, hk1⟩
      subst hb
      simp only [Roots, alloc.vec.Vec.set_val_eq, List.length_set]
      refine ⟨by omega, ⟨h2, h3.set _ bv, fun j hj => ?_⟩, by omega⟩
      rw [vw_set _ _ _ (by omega)]
      split_ifs with e
      · rw [e, hi, hm, brv_add hs (hm ▸ hk), ev, hu, vw_get, h4 _ (by omega), pow_add, mul_comm]
      · exact h4 j (by omega)
    · simp only [WP.spec_ok]
      exact ⟨h2, h3, fun j hj => h4 j (by scalar_tac)⟩
  · exact ⟨by simp, by simpa using hr⟩

/-- Entry k of the table is ψ^brv(k). -/
theorem roots_spec (h : Zq.WF z q) (logn : Usize) (psi : U64) (hn : logn.val ≤ 24) (hp : psi.val < q) :
    ntt.roots z logn psi ⦃ r => r.val.length = 2 ^ logn.val ∧ Bd q r.val ∧
      ∀ k < 2 ^ logn.val, vw q r.val k = (psi.val : ZMod q) ^ brv logn.val k ⦄ := by
  unfold ntt.roots
  have := h.lt; have := h.gt; have := usize_max_ge
  step with one_shl_spec as ⟨n, hn'⟩
  have bn : n.val ≤ 2 ^ 24 := hn' ▸ Nat.pow_le_pow_right (by omega) hn
  step as ⟨r, hr, _⟩
  unfold ntt.roots_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U64 × Usize) => n.val - p.2.val)
    (fun p => ∃ s ≤ logn.val, p.2.val = 2 ^ s ∧ Roots q logn.val psi.val p.1.val p.2.val)
  · rintro ⟨c, m⟩ ⟨s, h1, h2, h3⟩
    dsimp only at h2 h3 ⊢
    unfold ntt.roots_loop.body
    have : 0 < 2 ^ s := by positivity
    split
    · have hm : m.val < n.val := by scalar_tac
      have hs : s < logn.val := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (by omega)
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have e1 : i1.val = 2 ^ (logn.val - 1 - s) := by
        rw [hi1, hi, hn', h2, ← pow_succ', Nat.pow_div (by omega) (by omega)]; congr 1; omega
      have : i1.val ≤ n.val := hi1 ▸ Nat.div_le_self _ _
      step as ⟨i2, hi2⟩
      have e2 : i2.val = i1.val := by
        rw [hi2]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)
      step with pow_spec h as ⟨x, bx, ex⟩
      step with tw_spec h as ⟨t, ht⟩
      rw [ex, e2, e1] at ht
      step with roots_fill_spec h c m hs h2 ht h3 as ⟨r1, hr1⟩
      step as ⟨m1, hm1⟩
      exact ⟨⟨s + 1, by omega, by rw [pow_succ]; omega, by rw [hm1, mul_comm]; exact hr1⟩, by omega⟩
    · simp only [WP.spec_ok]
      exact ⟨h3.1, h3.2.1, fun k hk => h3.2.2 k (by scalar_tac)⟩
  · have e : ∀ i < n.val, r.val[i]! = 1#u64 := fun i hi => by rw [hr]; simp [hi]
    have l : r.val.length = n.val := by simp [hr]
    dsimp only
    refine ⟨0, by omega, by simp, by omega, fun i hi => ?_, fun k hk => ?_⟩
    · rw [e i (by omega)]; simp; omega
    · obtain rfl : k = 0 := by simpa using hk
      have : 0 < 2 ^ logn.val := by positivity
      rw [vw, e 0 (by omega), brv_zero]; simp

theorem prepare_spec (h : Zq.WF z q) (r : Slice U64) (hb : Bd q r.val) :
    ntt.prepare z r ⦃ t => t.val.length = r.val.length ∧
      ∀ k, (hk : k < t.val.length) → Tw.Rep q t.val[k] (vw q r.val k) ⦄ := by
  unfold ntt.prepare
  have := h.lt
  step with alloc.vec.from_elem_spec zq.Tw.Insts.CoreCloneClone _ _ rfl as ⟨t, _, ht⟩
  unfold ntt.prepare_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec zq.Tw × Usize) => r.val.length - p.2.val)
    (fun p => p.1.val.length = r.val.length ∧
      ∀ k < p.2.val, (hk : k < p.1.val.length) → Tw.Rep q p.1.val[k] (vw q r.val k))
  · rintro ⟨c, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold ntt.prepare_loop.body
    split
    · have hi : i.val < r.val.length := by scalar_tac
      step as ⟨u, hu⟩
      have bu : u.val < q := hu ▸ hb.get hi
      step with tw_spec h as ⟨w, hw⟩
      step as ⟨_, back, _, hbk⟩
      step as ⟨i1, hi1⟩
      subst hbk
      simp only [alloc.vec.Vec.set_val_eq, List.length_set, List.getElem_set]
      refine ⟨h1, fun k hk hl => ?_, by omega⟩
      split_ifs with e
      · rw [← e, ← vw_get q hi, ← hu]; exact hw
      · exact h2 k (by omega) _
    · simp only [WP.spec_ok]
      exact ⟨h1, fun k hk => h2 k (by scalar_tac) hk⟩
  · exact ⟨by simpa using ht, by simp⟩

/-- The tables of Ntt::new. -/
structure Ntt.WF (t : ntt.Ntt) (q logn : ℕ) (ψ : ZMod q) : Prop where
  le : logn ≤ 15
  logn_eq : t.logn.val = logn
  root : ψ ^ 2 ^ logn = -1
  f : ∀ k < 2 ^ logn, ∃ hk : k < t.f.val.length, Tw.Rep q t.f.val[k] (ψ ^ brv logn k)
  i : ∀ k < 2 ^ logn, ∃ hk : k < t.i.val.length, Tw.Rep q t.i.val[k] (ψ⁻¹ ^ brv logn k)
  ninv : Tw.Rep q t.ninv (2 ^ logn : ZMod q)⁻¹

theorem Ntt.new_wf [Fact q.Prime] (h : Zq.WF z q) (logn : Usize) (psi : U64) (hn : logn.val ≤ 15)
    (hp : psi.val < q) (hψ : (psi.val : ZMod q) ^ 2 ^ logn.val = -1) :
    ntt.Ntt.new z logn psi ⦃ t => Ntt.WF t q logn.val psi.val ⦄ := by
  unfold ntt.Ntt.new
  have := h.lt; have := h.gt
  have bn : 2 ^ logn.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hn
  step with roots_spec h as ⟨r, l1, b1, e1⟩
  step with prepare_spec h (alloc.vec.Vec.deref r) ((deref_val r).symm ▸ b1) as ⟨f, lf, hf⟩
  rw [deref_val] at lf hf
  step with inv_spec h as ⟨ip, bp, ep⟩
  step with roots_spec h as ⟨r2, l2, b2, e2⟩
  step with prepare_spec h (alloc.vec.Vec.deref r2) ((deref_val r2).symm ▸ b2) as ⟨g, lg, hg⟩
  rw [deref_val] at lg hg
  step as ⟨n, hn'⟩
  have en : n.val = 2 ^ logn.val := by
    rw [hn', Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]; simp [U64.size, U64.numBits]; omega
  step with inv_spec h as ⟨ni, bi, ei⟩
  step with tw_spec h as ⟨tn, htn⟩
  have lf' : f.val.length = 2 ^ logn.val := lf.trans l1
  have lg' : g.val.length = 2 ^ logn.val := lg.trans l2
  refine ⟨hn, rfl, hψ, fun k hk => ⟨lf' ▸ hk, ?_⟩, fun k hk => ⟨lg' ▸ hk, ?_⟩, ?_⟩
  · rw [← e1 k hk]; exact hf k _
  · rw [← ep, ← e2 k hk]; exact hg k _
  · rw [ei, en] at htn; simpa using htn

/-- Output i of lane l is the value of lane l at point i. -/
theorem Ntt.fwd_spec (h : Zq.WF z q) {t : ntt.Ntt} {logn : ℕ} {ψ : ZMod q} (ht : Ntt.WF t q logn ψ)
    (a : Slice U64) (w : ℕ) (hl : a.val.length = 2 ^ logn * w) (ha : Bd q a.val) :
    ntt.Ntt.fwd t z a ⦃ r => r.val.length = a.val.length ∧ Bd q r.val ∧ ∀ i < 2 ^ logn, ∀ l < w,
      vw q r.val (i * w + l) =
        ∑ j ∈ Finset.range (2 ^ logn), vw q a.val (j * w + l) * nttPoint logn ψ i ^ j ⦄ := by
  unfold ntt.Ntt.fwd
  have := usize_max_ge; have := ht.le; have hlg := ht.logn_eq
  have bn : 2 ^ logn ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) ht.le
  step with one_shl_spec as ⟨n, hn⟩
  rw [hlg] at hn
  step as ⟨k0, hk0⟩
  have : ntt.Ntt.fwd_loop t.f z a n k0 1#usize ⦃ r => r.val.length = a.val.length ∧ Bd (32 * q) r.val ∧
      ∀ l < w, Good (fun k => ψ ^ brv logn k) 1
        (fun x => ∑ j ∈ Finset.range (2 ^ logn), vw q a.val (j * w + l) * x ^ j) (vw q r.val) w l (2 ^ logn) 1 ⦄ := by
    unfold ntt.Ntt.fwd_loop
    apply loop.spec_decr_nat (fun (p : Slice U64 × Usize × Usize) => n.val - p.2.2.val)
      (fun p => ∃ s m, s + m = logn ∧ p.2.2.val = 2 ^ s ∧ p.2.1.val = 2 ^ m * w / 2 ∧
        p.1.val.length = a.val.length ∧ Bd ((2 * s + 1) * q) p.1.val ∧
        ∀ l < w, Good (fun k => ψ ^ brv logn k) 1
          (fun x => ∑ j ∈ Finset.range (2 ^ logn), vw q a.val (j * w + l) * x ^ j) (vw q p.1.val) w l (2 ^ s) (2 ^ m))
    · rintro ⟨c, k, nb⟩ ⟨s, m, h1, h2, h3, h4, h5, h6⟩
      dsimp only at h2 h3 h4 h5 h6 ⊢
      unfold ntt.Ntt.fwd_loop.body
      have : 0 < 2 ^ s := by positivity
      split
      · have hm : nb.val < n.val := by scalar_tac
        have hs : s < logn := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (by omega)
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have ek : k.val = 2 ^ m * w := by rw [h3, pow_succ, mul_right_comm]; omega
        have e2 : 2 * 2 ^ s ≤ 2 ^ logn := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hs
        step with ct_layer_spec h (alloc.vec.Vec.deref t.f) (T := fun k => ψ ^ brv logn k)
          (Nat.mul_le_mul_right q (by omega : 2 * s + 1 ≤ 32)) c nb k (fun b hb => by
            simp only [deref_val]; exact ht.f _ (by omega))
          (by rw [h4, hl, ek, h2, ← h1]; ring) h5 as ⟨c1, l1, b1, f1⟩
        step as ⟨k1, hk1⟩
        step as ⟨nb1, hnb1⟩
        refine ⟨⟨s + 1, m, by omega, by rw [pow_succ]; omega, by omega, by omega,
          b1.mono (le_of_eq (by ring)), fun l hl => ?_⟩, by omega⟩
        rw [pow_succ' 2 s]
        refine Good.step (tree_roots ht.root) hl le_rfl (by omega) (pow_succ' 2 m ▸ h6 l hl) ?_
        simpa only [one_mul, h2, ek] using f1
      · have hm : n.val ≤ nb.val := by scalar_tac
        have hs : logn ≤ s := (Nat.pow_le_pow_iff_right (a := 2) (by omega)).1 (by omega)
        obtain rfl : m = 0 := by omega
        obtain rfl : s = logn := by omega
        simp only [WP.spec_ok]
        exact ⟨h4, h5.mono (Nat.mul_le_mul_right q (by omega)), h6⟩
    · exact ⟨0, logn, by omega, by simp, by simp [hk0, hl], rfl, by simpa using ha,
        fun l _ => Good.start _ _ _ _ _ _⟩
  step with this as ⟨c, l1, b1, g1⟩
  step with canon_all_spec h as ⟨r, l2, b2, e2⟩
  refine ⟨by omega, b2, fun i hi l hl => ?_⟩
  rw [e2, (g1 l hl).done hi, one_mul, nd_roots ht.root hi]

/-- The inverse interpolates: lane l of the output takes the value a[i w + l] at point i. -/
theorem Ntt.inv_spec [Fact q.Prime] (h : Zq.WF z q) {t : ntt.Ntt} {logn : ℕ} {ψ : ZMod q}
    (ht : Ntt.WF t q logn ψ) (a : Slice U64) (w : ℕ) (hl : a.val.length = 2 ^ logn * w) (ha : Bd q a.val) :
    ntt.Ntt.inv t z a ⦃ r => r.val.length = a.val.length ∧ Bd q r.val ∧ ∀ i < 2 ^ logn, ∀ l < w,
      ∑ j ∈ Finset.range (2 ^ logn), vw q r.val (j * w + l) * nttPoint logn ψ i ^ j = vw q a.val (i * w + l) ⦄ := by
  unfold ntt.Ntt.inv
  have := usize_max_ge; have := ht.le; have hlg := ht.logn_eq
  have := h.lt; have := h.gt; have hq := h.q_eq; have := u64_max
  have h32 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have : a.val.length ≤ Usize.max := a.property
  have hψ : ψ ≠ 0 := by
    rintro rfl; have := ht.root; simp at this
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro e; have := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using e); have := Nat.le_of_dvd (by omega) this; omega
  step as ⟨k0, hk0⟩
  have ek0 : k0.val = w := by
    rw [hk0, Nat.shiftRight_eq_div_pow, hlg]; simp [hl]
  step with one_shl_spec as ⟨n, hn⟩
  rw [hlg] at hn
  step as ⟨nb0, hnb0⟩
  have : ntt.Ntt.inv_loop t.i z.q z.bits z.small z.c z.qi z.mu z.t24 z.t32 z.t58 z.t64 a k0 nb0 z.q
      ⦃ r => r.val.length = a.val.length ∧ Bd (32 * q) r.val ∧
      ∀ l < w, Back (fun k => ψ ^ brv logn k) (2 ^ logn) (vw q a.val) (vw q r.val) w l 1 (2 ^ logn) ⦄ := by
    unfold ntt.Ntt.inv_loop
    apply loop.spec_decr_nat (fun (p : Slice U64 × Usize × Usize × U64) => p.2.2.1.val)
      (fun p => ∃ s m, s + m = logn ∧ p.2.2.1.val = 2 ^ s / 2 ∧ p.2.1.val = 2 ^ m * w ∧
        p.1.val.length = a.val.length ∧ (q ∣ p.2.2.2.val ∧ q ≤ p.2.2.2.val) ∧ p.2.2.2.val ≤ 32 * q ∧
        Bd p.2.2.2.val p.1.val ∧
        ∀ l < w, Back (fun k => ψ ^ brv logn k) (2 ^ logn) (vw q a.val) (vw q p.1.val) w l (2 ^ s) (2 ^ m))
    · rintro ⟨c, k, nb, off⟩ ⟨s, m, h1, h2, h3, h4, h5, h5', h6, h7⟩
      dsimp only at h2 h3 h4 h5 h5' h6 h7 ⊢
      unfold ntt.Ntt.inv_loop.body
      split
      · have hm : 0 < nb.val := by scalar_tac
        obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by rcases s with _ | s <;> omega⟩
        have enb : nb.val = 2 ^ s := by rw [h2, pow_succ]; omega
        have eN : 2 ^ logn = 2 ^ m * (2 * 2 ^ s) := by rw [← h1]; ring
        have ela : a.val.length = 2 * k.val * nb.val := by rw [hl, eN, h3, enb]; ring
        have : 2 * k.val ≤ a.val.length := by rw [ela]; exact Nat.le_mul_of_pos_right _ hm
        have e2 : 2 * 2 ^ s ≤ 2 ^ logn := by rw [eN]; exact Nat.le_mul_of_pos_left _ (by positivity)
        step as ⟨i4, hi4⟩
        have : (if off > i4 then do
              let a2 ← ntt.trim_all z c
              let off3 ← 2#u64 * z.q
              Result.ok (a2, off3)
            else Result.ok (c, off)) ⦃ c1 off2 => c1.val.length = c.val.length ∧ (q ∣ off2.val ∧ q ≤ off2.val) ∧
              off2.val ≤ 16 * q ∧ Bd off2.val c1.val ∧ ∀ i, vw q c1.val i = vw q c.val i ⦄ := by
          split
          · step with trim_all_spec h c (h6.mono h5') as ⟨c1, l1, b1, e1⟩
            step as ⟨o, ho⟩
            rw [hq] at ho
            exact ⟨l1, ho ▸ Dvd.intro_left _ rfl, by omega, by omega, ho ▸ b1, e1⟩
          · simp only [WP.spec_ok]
            exact ⟨rfl, h5, by scalar_tac, h6, fun _ => rfl⟩
        step with this as ⟨c1, off2, l1, d1, d2, o1, b1, e1⟩
        step with gs_layer_spec h (alloc.vec.Vec.deref t.i) (T := fun k => ψ⁻¹ ^ brv logn k) off2 rfl o1 ⟨d1, d2⟩
          c1 nb k (fun b hb => by simp only [deref_val]; exact ht.i _ (by omega)) (by omega) b1 as ⟨c2, l2, b2, f2⟩
        step as ⟨off3, ho3⟩
        step as ⟨k1, hk1⟩
        step as ⟨nb1, hnb1⟩
        refine ⟨⟨s, m + 1, by omega, by omega, by rw [hk1, h3]; ring, by omega,
          ho3 ▸ d1.mul_right _, by omega, by omega, b2.mono (by omega), fun l hl => ?_⟩, by omega⟩
        rw [pow_succ' 2 m]
        refine Back.step (U := fun k => ψ⁻¹ ^ brv logn k) (tree_roots ht.root) hl eN
          (fun k _ => by rw [← mul_pow, inv_mul_cancel₀ hψ, one_pow])
          ((pow_succ' 2 s ▸ h7 l hl).congr hl fun i _ => e1 i) ?_
        simpa only [enb, h3] using f2
      · have hm : nb.val = 0 := by scalar_tac
        obtain rfl : s = 0 := by
          rcases s with _ | s; · rfl
          have : 0 < 2 ^ s := by positivity
          rw [pow_succ] at h2; omega
        obtain rfl : m = logn := by omega
        simp only [WP.spec_ok]
        exact ⟨h4, h6.mono h5', h7⟩
    · exact ⟨logn, 0, by omega, by simp [hnb0, hn], by simp [ek0], rfl, by simp [hq], by simp [hq]; omega,
        hq ▸ ha, fun l _ => Back.start _ _ _ _ _⟩
  step with this as ⟨c, l1, b1, g1⟩
  step with scale_all_spec h ht.ninv as ⟨r, l2, b2, e2⟩
  refine ⟨by omega, b2, fun i hi l hl => ?_⟩
  have := g1 l hl 0 (by omega) i hi
  simp only [NttMath.blk, mul_zero, zero_add, nd_roots ht.root hi] at this
  simp only [e2, mul_assoc, ← Finset.mul_sum, this]
  rw [Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ h2)]

theorem Ntt.WF.does [Fact q.Prime] (h : Zq.WF z q) {t : ntt.Ntt} {logn : ℕ} {ψ : ZMod q}
    (ht : Ntt.WF t q logn ψ) : Ntt.Does t z q logn ψ where
  fwd := Ntt.fwd_spec h ht
  inv a w c hl ha hc := by
    apply WP.spec_mono (Ntt.inv_spec h ht a w hl ha)
    rintro r ⟨l1, b1, e1⟩
    refine ⟨l1, b1, fun j hj l hl => ?_⟩
    have h2 : (-1 : ZMod q) ≠ 1 := by
      have := h.gt
      have : Fact (2 < q) := ⟨by omega⟩
      exact ZMod.neg_one_ne_one
    have : NeZero (2 ^ logn) := ⟨by positivity⟩
    have := (Neg.ntt_bijective h2 rfl ψ ht.root).1
      (a₁ := Neg.ofCoeff fun j => vw q r.val (j * w + l)) (a₂ := Neg.ofCoeff fun j => c l j) (by
        funext i
        rw [Neg.ntt_ofCoeff, Neg.ntt_ofCoeff,
          Fin.sum_univ_eq_sum_range (fun j => vw q r.val (j * w + l) * nttPoint logn ψ i ^ j),
          Fin.sum_univ_eq_sum_range (fun j => c l j * nttPoint logn ψ i ^ j), e1 i i.2 l hl, hc i i.2 l hl])
    simpa using congrFun (congrArg Neg.coeff this) ⟨j, hj⟩

theorem Ntt.new_spec (h : Zq.WF z q) (hq : q.Prime) (logn : Usize) (psi : U64) (hn : logn.val ≤ 15)
    (hp : psi.val < q) (hψ : (psi.val : ZMod q) ^ 2 ^ logn.val = -1) :
    ntt.Ntt.new z logn psi ⦃ t => Ntt.Does t z q logn.val psi.val ⦄ :=
  haveI := Fact.mk hq
  WP.spec_mono (Ntt.new_wf h logn psi hn hp hψ) fun _ ht => ht.does h

end Sylvanite.Impl
