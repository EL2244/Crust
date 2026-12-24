import Refine.Nunatak.Proof.ValuesBase
import Refine.Mldsa.Proof.Scalar
import Refine.Mldsa.Proof.Ntt
import Fips204.Proof.Interface
/-! # Products with the challenge: the responses and c t₀ -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak
attribute [local simp] commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len ringQ lateBits

theorem place_val {n : ℕ} (p : Fin n) (j : Fin 256) : (finProdFinEquiv (p, j)).val = 256 * p.val + j.val := by
  simp [finProdFinEquiv]; omega
theorem red_of_below {p : Mldsa.Poly} {x : Fin 256 → Fq} (h : Below q p.val x) : Mldsa.Red p := fun j hj => by
  rw [(below_at.1 h).2 ⟨j, hj⟩]; exact ZMod.val_lt _
theorem rq_of_below {p : Mldsa.Poly} {x : Fin 256 → Fq} (h : Below q p.val x) : Mldsa.rq p = Vector.ofFn x := by
  unfold Mldsa.rq; congr 1; funext j; rw [(below_at.1 h).2 j]; simp

@[step] theorem transform_spec (c : Mldsa.Poly) (x : Fin 256 → ℤ) (h : IsChallenge c x) :
    online.transform c ⦃ r => IsHat r x ⦄ := by
  unfold online.transform
  refine WP.spec_mono (Mldsa.ntt_spec c (red_of_below h.1)) fun r hr => ⟨hr.1, by rw [hr.2, rq_of_below h.1], h.2⟩

/-- The product of the challenge with block p of a vector. -/
theorem product_block {n : ℕ} {c part hat cs : Mldsa.Poly} {x : Fin 256 → ℤ} {S : Vec n Fq} (p : Fin n) (hc : IsHat c x)
    (h : ∀ j : Fin 256, ((part.val[j.val]!).val : Fq) = S (finProdFinEquiv (p, j)))
    (h1 : Mldsa.rq hat = Fips204.ntt (Mldsa.rq part))
    (h2 : Mldsa.rq cs = Fips204.intt (Fips204.multiplyNTT (Mldsa.rq c) (Mldsa.rq hat))) (j : Fin 256) :
    ((cs.val[j.val]!).val : Fq) = scale x S (finProdFinEquiv (p, j)) := by
  rw [hc.2.1, h1, Fips204.intt_multiply] at h2
  have := congrArg (fun w : Fips204.Rq => w[j]) h2
  simp only [Mldsa.rq, Fips204.ringProduct, Fin.getElem_fin, Vector.getElem_ofFn] at this
  rw [this]
  have e := finProdFinEquiv.symm_apply_apply (p, j)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
  simp only [scale, ringMul, e.1, e.2, h]

theorem shifted_copy (s : Slice U32) (p : Usize) (a : Mldsa.Poly) (h : 256 * (p.val + 1) ≤ s.val.length) :
    online.shifted_loop0_loop0 ⟨0#usize, 256#usize⟩ s p a ⦃ r => ∀ j < 256, r.val[j]! = s.val[256 * p.val + j]! ⦄ := by
  unfold online.shifted_loop0_loop0
  refine WP.spec_mono (fill_loop _ (fun j (v : U32) => v = s.val[256 * p.val + j]!) _ _ a (by simp) (by simp) ?_ ?_)
    fun r h j hj => h.1 j (by simp) hj
  · intro j it it' x _ hj e _ _
    have hj : j.val < 256 := hj
    have := s.property
    simp only [online.shifted_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with at_slice as ⟨w, hw⟩
    step as ⟨y, hy⟩
    rw [hy, hw, hi1, hi]
  · intro it it' x e; simp [online.shifted_loop0_loop0.body, e]

theorem shifted_write {n : ℕ} (xi : Slice U32) (f : U32) (out : alloc.vec.Vec U32) (p : Usize) (cs : Mldsa.Poly)
    (X Y : Vec n Fq) (hp : p.val < n) (hx : Below q xi.val X) (hf : f.val < q) (hr : Mldsa.Red cs)
    (hc : ∀ j : Fin 256, ((cs.val[j.val]!).val : Fq) = Y (finProdFinEquiv (⟨p.val, hp⟩, j)))
    (hl : out.val.length = n * 256)
    (h0 : ∀ i < 256 * p.val, ∀ h : i < n * 256, (out.val[i]!).val = ((X + (f.val : Fq) • Y) ⟨i, h⟩).val) :
    online.shifted_loop0_loop1 ⟨0#usize, 256#usize⟩ xi f out p cs ⦃ r => r.val.length = n * 256 ∧
      ∀ i < 256 * (p.val + 1), ∀ h : i < n * 256, (r.val[i]!).val = ((X + (f.val : Fq) • Y) ⟨i, h⟩).val ⦄ := by
  obtain ⟨lx, vx⟩ := below_at.1 hx
  unfold online.shifted_loop0_loop1
  refine fill_block _ (fun i (v : U32) => ∀ h : i < n * 256, v.val = ((X + (f.val : Fq) • Y) ⟨i, h⟩).val) _ _ out hl
    (by omega) h0 ?_ ?_
  · intro j it it' x hj e l
    have := xi.property
    simp only [online.shifted_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have hn : i1.val < n * 256 := by omega
    step with at_slice as ⟨w, hw⟩
    step with at_array as ⟨u, hu⟩
    have := hu ▸ hr j hj
    step with Mldsa.mul_spec as ⟨m, hm, hm'⟩
    have ew : w.val = (X ⟨i1.val, hn⟩).val := by rw [hw]; exact vx ⟨i1.val, hn⟩
    have := ew ▸ ZMod.val_lt (X ⟨i1.val, hn⟩)
    step with Mldsa.add_spec as ⟨a, ha, ha'⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨i7, a, by omega, fun h => residue_of_cast ha ?_, by rw [hb]⟩
    have e1 : (⟨i7.val, h⟩ : Fin (n * 256)) = ⟨i1.val, hn⟩ := Fin.ext (by simp; omega)
    have e2 : finProdFinEquiv ((⟨p.val, hp⟩ : Fin n), (⟨j.val, hj⟩ : Fin 256)) = ⟨i1.val, hn⟩ :=
      Fin.ext (by rw [place_val]; simp; omega)
    rw [ha', hm', ew, hu, hc ⟨j.val, hj⟩, e2, e1]; simp
  · intro it it' x e; simp [online.shifted_loop0_loop1.body, e]

@[step] theorem shifted_spec {n : ℕ} (c : Mldsa.Poly) (xi s : Slice U32) (f : U32) (x : Fin 256 → ℤ) (X S : Vec n Fq)
    (hc : IsHat c x) (hx : Below q xi.val X) (hs : Below q s.val S) (hf : f.val < q) :
    online.shifted c xi s f ⦃ r => Below q r.val (X + (f.val : Fq) • scale x S) ⦄ := by
  obtain ⟨lx, vx⟩ := below_at.1 hx
  obtain ⟨ls, vs⟩ := below_at.1 hs
  unfold online.shifted online.shifted_loop0
  step with zeros_spec as ⟨out, ho⟩
  step as ⟨m, hm⟩
  have hm : m.val = n := by rw [hm]; simp [lx]
  refine WP.spec_mono (index_loop _ (fun k (y : alloc.vec.Vec U32) => y.val.length = n * 256 ∧
      ∀ i < 256 * k, ∀ h : i < n * 256, (y.val[i]!).val = ((X + (f.val : Fq) • scale x S) ⟨i, h⟩).val)
    (fun y => y.val.length = n * 256 ∧
      ∀ i < 256 * n, ∀ h : i < n * 256, (y.val[i]!).val = ((X + (f.val : Fq) • scale x S) ⟨i, h⟩).val) _ _ out (by simp)
    ⟨by simpa [lx] using ho, by simp⟩ ?_ ?_) fun r h => below_at.2 ⟨h.1, fun i => h.2 i (by have := i.isLt; omega) i.isLt⟩
  · rintro p it it' y hp e ⟨l, h0⟩
    have hp : p.val < n := by omega
    simp only [online.shifted_loop0.body, e, bind_tc_ok]
    step with shifted_copy as ⟨part, hpart⟩
    have ev : ∀ j : Fin 256, (part.val[j.val]!).val = (S (finProdFinEquiv (⟨p.val, hp⟩, j))).val := fun j => by
      rw [hpart j j.isLt, ← vs, place_val]
    have red : Mldsa.Red part := fun j hj => by rw [ev ⟨j, hj⟩]; exact ZMod.val_lt _
    step with Mldsa.ntt_spec as ⟨hat, h1, h1'⟩
    have := hc.1
    step with Mldsa.multiply_out_spec as ⟨cs, h2, h2'⟩
    have key := product_block (S := S) ⟨p.val, hp⟩ hc (fun j => by rw [ev j]; simp) h1' h2'
    have w := shifted_write xi f y p cs X (scale x S) hp hx hf h2 key l h0
    step with w as ⟨y', l', h'⟩
    step
    step
    exact ⟨_, rfl, l', h'⟩
  · rintro it it' y e h
    simp only [online.shifted_loop0.body, e, bind_tc_ok]; rw [hm] at h; exact ⟨_, rfl, h⟩

theorem shifted_vec {n : ℕ} (c : Mldsa.Poly) (xi s : alloc.vec.Vec U32) (f : U32) (x : Fin 256 → ℤ) (X S : Vec n Fq)
    (hc : IsHat c x) (hx : Below q xi.val X) (hs : Below q s.val S) (hf : f.val < q) :
    online.shifted c xi.deref s.deref f ⦃ r => Below q r.val (X + (f.val : Fq) • scale x S) ⦄ :=
  shifted_spec c _ _ f x X S hc (by rwa [deref_val]) (by rwa [deref_val]) hf

@[step] theorem responses_spec (i : Signer) (S : Setting) (key : online.KeyHeld) (held : online.Held) (c : Mldsa.Poly)
    (x : Fin 256 → ℤ) (hk : HoldsKey i S key) (hh : HoldsAttempt i S held) (hc : IsHat c x) :
    online.responses key held c ⦃ o => IsOwn i S o x ⦄ := by
  have q8 : (8#u32 : U32).val < q := by decide
  unfold online.responses
  step with at_zero as ⟨v, hv⟩
  subst hv
  step with shifted_vec c _ _ _ _ _ _ hc hh.own.xi hk.own.1 q8 as ⟨v1, h1⟩
  step with at_one as ⟨v, hv⟩
  subst hv
  step with shifted_vec c _ _ _ _ _ _ hc hh.common.xi hk.common.1 q8 as ⟨v3, h3⟩
  step with at_zero as ⟨v, hv⟩
  subst hv
  step as ⟨f, hf, _⟩
  · simp
  have hf : f.val = 8380401 := by rw [hf]; simp
  have f16 : (f.val : Fq) = -16 := by rw [hf]; decide
  step with shifted_vec c _ _ f _ _ _ hc hh.own.xi2 hk.own.2 (by rw [hf]; decide) as ⟨v5, h5⟩
  step with at_one as ⟨v, hv⟩
  subst hv
  step as ⟨g, hg, _⟩
  have hg : g.val = 8380401 := by rw [hg]; simp
  have g16 : (g.val : Fq) = -16 := by rw [hg]; decide
  step with shifted_vec c _ _ g _ _ _ hc hh.common.xi2 hk.common.2 (by rw [hg]; decide) as ⟨v7, h7⟩
  have e8 {n : ℕ} (Y : Vec n Fq) : ((8 : ℕ) : Fq) • Y = 8 • Y := by
    funext k; simp
  have e16 {n : ℕ} (Y : Vec n Fq) : (-16 : Fq) • Y = -(16 • Y) := by
    funext k; simp
  rw [e8] at h1 h3
  rw [f16, e16] at h5
  rw [g16, e16] at h7
  exact ⟨⟨h1, h5⟩, h3, h7⟩

/-- The size of c v for a challenge c and a short v. -/
theorem scale_small {n b : ℕ} {c : Fin 256 → ℤ} (hc : Ball c) {v : Vec n ℤ} (hv : ∀ i, (v i).natAbs ≤ b) (i : Fin (n * 256)) :
    (scale c v i).natAbs ≤ 49 * b := by
  unfold scale ringMul
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc _ ≤ ∑ e : Fin 256, (c (i.modNat - e)).natAbs * b := Finset.sum_le_sum fun e _ => by
        rw [Int.natAbs_mul]
        refine Nat.mul_le_mul (le_of_eq ?_) (hv _)
        split <;> simp
    _ = (∑ e : Fin 256, (c e).natAbs) * b := by
        rw [Finset.sum_mul]; exact Equiv.sum_comp (Equiv.subLeft i.modNat) fun e => (c e).natAbs * b
    _ ≤ _ := Nat.mul_le_mul_right _ hc.2
theorem low_small (t : Vec 6 Fq) (i : Fin (6 * 256)) : (low t i).natAbs ≤ 4096 := by
  (rewrite [low_fun]; beta_reduce; unfold modpm); split <;> omega
theorem ct0_small {c : Fin 256 → ℤ} (hc : Ball c) (t : Vec 6 Fq) (i : Fin (6 * 256)) :
    (scale c (low t) i).natAbs ≤ 200704 := scale_small hc (low_small t) i
theorem modq_scale {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n ℤ) (i : Fin (n * 256)) :
    scale c (modq v) i = ((scale c v i : ℤ) : Fq) := by
  simp only [scale, ringMul, modq, Int.cast_sum, Int.cast_mul, Int.cast_id]
  exact Finset.sum_congr rfl fun e _ => by split <;> simp

theorem times_copy (key : online.KeyHeld) (p : Usize) (a : Mldsa.Poly) (h : 256 * (p.val + 1) ≤ key.t0.val.length) :
    online.times_t0_loop0_loop0 ⟨0#usize, 256#usize⟩ key p a ⦃ k r => k = key ∧
      ∀ j < 256, r.val[j]! = key.t0.val[256 * p.val + j]! ⦄ := by
  unfold online.times_t0_loop0_loop0
  refine index_loop _ (fun k (r : Mldsa.Poly) => ∀ j < k, r.val[j]! = key.t0.val[256 * p.val + j]!) _ _ _ a (by simp)
    (by simp) ?_ ?_
  · intro j it it' x hj e h0
    have hj : j.val < 256 := hj
    have := key.t0.property
    simp only [online.times_t0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with at_vecu as ⟨w, hw⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [hy]
    by_cases e : k = j.val
    · subst e; rw [← hi, ← hi1, ← hw]; simp_lists
    · rw [← h0 k (by omega)]; simp_lists
  · intro it it' x e h
    simp only [online.times_t0_loop0_loop0.body, e, bind_tc_ok]; exact ⟨_, rfl, rfl, h⟩

theorem times_write (out : alloc.vec.Vec I32) (p : Usize) (cs : Mldsa.Poly) (Y : Vec 6 ℤ) (hp : p.val < 6)
    (hr : Mldsa.Red cs) (hy : ∀ i, (Y i).natAbs ≤ 200704)
    (hc : ∀ j : Fin 256, ((cs.val[j.val]!).val : Fq) = (Y (finProdFinEquiv (⟨p.val, hp⟩, j)) : ℤ))
    (hl : out.val.length = 6 * 256) (h0 : ∀ i < 256 * p.val, ∀ h : i < 6 * 256, (out.val[i]!).val = Y ⟨i, h⟩) :
    online.times_t0_loop0_loop1 ⟨0#usize, 256#usize⟩ out p cs ⦃ r => r.val.length = 6 * 256 ∧
      ∀ i < 256 * (p.val + 1), ∀ h : i < 6 * 256, (r.val[i]!).val = Y ⟨i, h⟩ ⦄ := by
  unfold online.times_t0_loop0_loop1
  refine fill_block _ (fun i (v : I32) => ∀ h : i < 6 * 256, v.val = Y ⟨i, h⟩) _ _ out hl (by omega) h0 ?_ ?_
  · intro j it it' x hj e l
    simp only [online.times_t0_loop0_loop1.body, e, bind_tc_ok]
    step with at_array as ⟨u, hu⟩
    have hu' := hu ▸ hr j hj
    step with Mldsa.centre_spec as ⟨m, hm⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨i1, m, by omega, fun h => ?_, by rw [hb]⟩
    have e2 : finProdFinEquiv ((⟨p.val, hp⟩ : Fin 6), (⟨j.val, hj⟩ : Fin 256)) = ⟨i1.val, h⟩ :=
      Fin.ext (by rw [place_val]; simp; omega)
    have e3 := hc ⟨j.val, hj⟩
    rw [e2, ← hu] at e3
    have := hy ⟨i1.val, h⟩
    rw [hm, residue_of_cast hu' e3]
    exact Fips204.modpm_cast _ (by omega)
  · intro it it' x e; simp [online.times_t0_loop0_loop1.body, e]

@[step] theorem times_t0_spec (key : online.KeyHeld) (c : Mldsa.Poly) (t : Vec 6 Fq) (x : Fin 256 → ℤ)
    (ht : Below q key.t0.val (modq (low t))) (hc : IsHat c x) :
    online.times_t0 key c ⦃ r => IntsAre r.val (scale x (low t)) ⦄ := by
  obtain ⟨ls, vs⟩ := below_at.1 ht
  unfold online.times_t0 online.times_t0_loop0
  step with zeros_spec as ⟨out, ho⟩
  step as ⟨m, hm⟩
  have hm : m.val = 6 := by rw [hm]; simp
  refine WP.spec_mono (index_loop _ (fun k (y : online.KeyHeld × alloc.vec.Vec I32) => y.1 = key ∧
      y.2.val.length = 6 * 256 ∧ ∀ i < 256 * k, ∀ h : i < 6 * 256, (y.2.val[i]!).val = scale x (low t) ⟨i, h⟩)
    (fun y => y.val.length = 6 * 256 ∧
      ∀ i < 256 * 6, ∀ h : i < 6 * 256, (y.val[i]!).val = scale x (low t) ⟨i, h⟩) _ _ (key, out) (by simp)
    ⟨rfl, by simpa using ho, by simp⟩ ?_ ?_) fun r h => ints_eq_iff.2 ⟨h.1, fun i => h.2 i i.isLt i.isLt⟩
  · rintro p it it' ⟨k, y⟩ hp e ⟨rfl, l, h0⟩
    have hp : p.val < 6 := by omega
    simp only [online.times_t0_loop0.body, e, bind_tc_ok]
    step with times_copy as ⟨k', part, hk, hpart⟩
    have ev : ∀ j : Fin 256, (part.val[j.val]!).val = (modq (low t) (finProdFinEquiv (⟨p.val, hp⟩, j))).val := fun j => by
      rw [hpart j j.isLt, ← vs, place_val]
    have red : Mldsa.Red part := fun j hj => by rw [ev ⟨j, hj⟩]; exact ZMod.val_lt _
    step with Mldsa.ntt_spec as ⟨hat, h1, h1'⟩
    have := hc.1
    step with Mldsa.multiply_out_spec as ⟨cs, h2, h2'⟩
    have key := product_block (S := modq (low t)) ⟨p.val, hp⟩ hc (fun j => by rw [ev j]; simp) h1' h2'
    have w := times_write y p cs (scale x (low t)) hp h2 (ct0_small hc.2.2 t) (fun j => by rw [key j, modq_scale]) l h0
    step with w as ⟨y', l', h'⟩
    exact ⟨_, rfl, hk, l', h'⟩
  · rintro it it' ⟨k, y⟩ e h
    simp only [online.times_t0_loop0.body, e, bind_tc_ok]; rw [hm] at h; exact ⟨_, rfl, h.2⟩

end Refine.Nunatak
