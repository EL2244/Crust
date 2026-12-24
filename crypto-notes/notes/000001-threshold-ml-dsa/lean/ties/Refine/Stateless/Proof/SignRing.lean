import Refine.Stateless.Statement.Parts
import Refine.Nunatak.Proof.ValuesHash
import Refine.Nunatak.Proof.ValuesWindow
/-! # μ, the challenge, and the products with the challenge -/
noncomputable section
namespace Refine.Stateless.Sign
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open _root_.Nunatak (ctOf cOf)
open Refine.Nunatak hiding commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len deref_val
  rows_spec transform_spec below_spec above_spec t1_low t1_end t3_low t3_end signature_spec Hinted
open nunatak_stateless

theorem commitLen : params.COMMIT_LEN.val = 1536 := by unfold params.COMMIT_LEN; rfl
theorem nonceLen : params.NONCE_LEN.val = 1280 := by unfold params.NONCE_LEN; rfl
theorem g_val : params.G.val = 523776 := by unfold params.G; rfl
theorem gamma2_val : params.GAMMA2.val = 261888 := by unfold params.GAMMA2; rfl
theorem omega_val : params.OMEGA.val = 55 := by unfold params.OMEGA; rfl
theorem hint_up : params.HINT_UP.val = 576 := by unfold params.HINT_UP; rfl
theorem hint_down : params.HINT_DOWN.val = 572 := by unfold params.HINT_DOWN; rfl
theorem sig_len : params.SIG_LEN.val = 3309 := by unfold params.SIG_LEN; rfl
theorem k_val : params.K.val = 6 := by unfold params.K; rfl
theorem l_val : params.L.val = 5 := by unfold params.L; rfl
theorem parties_val : params.PARTIES.val = 4 := by unfold params.PARTIES; rfl
theorem beta_val : params.BETA.val = 196 := by unfold params.BETA; rfl
theorem tilde_len : sign.C_TILDE_LEN.val = 48 := by unfold sign.C_TILDE_LEN; rfl
attribute [local simp] commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len k_val l_val parties_val
  beta_val tilde_len ringQ

instance : Clears (nunatak_stateless.zeroize.Zeroize.Blanket nunatak_stateless.U32.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance : Clears (nunatak_stateless.zeroize.Zeroize.Blanket nunatak_stateless.I32.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩

set_option maxRecDepth 8000

@[step] theorem mu_spec (tr : Std.Array U8 64#usize) (f : Slice U8) :
    sign.mu tr f ⦃ r => bytes r.val = take 64 (H (bytes tr.val ++ bytes f.val)) ⦄ := by
  unfold sign.mu
  refine WP.spec_mono (Mldsa.mu_internal_spec _ _) fun r hr => ?_
  rw [hr, real_h _ (by norm_num)]
/-- μ under the hash tr of an expanded key. -/
theorem mu_key {k : mldsa.verify.PublicKey} {a : Rho × Mat} {t : Vec 6 Fq} (hk : IsKey k a t) (f : Slice U8) :
    sign.mu k.tr f ⦃ r => bytes r.val = Stateless.muOf H (.of a t) (bytes f.val) ⦄ := by
  refine WP.spec_mono (mu_spec _ _) fun r hr => ?_
  rw [hr, hk.2.1.2.2.2.2, real_h _ (by norm_num)]; rfl

/-- A loop that writes place i % 256 of polynomial i / 256 in its turn i. -/
theorem fill_rows {N : Usize} {n : ℕ}
    (body : core.ops.range.Range Usize × Std.Array Mldsa.Poly N →
      Result (ControlFlow (core.ops.range.Range Usize × Std.Array Mldsa.Poly N) (Std.Array Mldsa.Poly N)))
    (P : ℕ → U32 → Prop) (b : Usize) (s : Std.Array Mldsa.Poly N) (hb : b.val = n * 256) (hn : n ≤ N.val)
    (hs : ∀ (i : Usize) it it' (x : Std.Array Mldsa.Poly N), i.val < n * 256 →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ (p j : Usize) (v : U32), p.val = i.val / 256 ∧ j.val = i.val % 256 ∧ P i.val v ∧
        r = .cont (it', x.set p ((x.val[p.val]!).set j v)) ⦄)
    (hd : ∀ it it' x, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it') →
      body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ x => ∀ i < n * 256, P i (x.val[i / 256]!).val[i % 256]! ⦄ := by
  refine index_loop body (fun k x => ∀ i < k, P i (x.val[i / 256]!).val[i % 256]!) _ _ b s (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e h1
    refine WP.spec_mono (hs i it it' x (by omega) e) ?_
    rintro _ ⟨p, j, v, hp, hj, hv, rfl⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    have hp' : p.val < N.val := by omega
    by_cases e : k = i.val
    · subst e; rw [← hp, ← hj]; simp_lists; exact hv
    · have same : ((x.set p ((x.val[p.val]!).set j v)).val[k / 256]!).val[k % 256]! = (x.val[k / 256]!).val[k % 256]! := by
        by_cases e' : k / 256 = p.val
        · have : k % 256 ≠ j.val := by omega
          rw [e']; simp_lists
        · simp_lists
      rw [same]; exact h1 k (by omega)
  · rintro it it' x e h1
    exact WP.spec_mono (hd it it' x e) fun r hr => ⟨_, hr, fun i hi => h1 i (by omega)⟩

@[step] theorem rows_spec (w : Slice U8) (h : 1536 ≤ w.val.length) :
    sign.rows w ⦃ r => ∀ i < 6 * 256, ((r.val[i / 256]!).val[i % 256]!).val = (w.val[i]!).val ⦄ := by
  unfold sign.rows sign.rows_loop
  refine fill_rows _ (fun i (v : U32) => v.val = (w.val[i]!).val) _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e
    simp only [sign.rows_loop.body, e, bind_tc_ok]
    step with at_slice as ⟨a, ha⟩
    step as ⟨p, hp⟩
    step as ⟨j, hj⟩
    step as ⟨c, back, hc, hb⟩
    step as ⟨v, hv⟩
    step as ⟨d, hd⟩
    refine ⟨p, j, v, hp, hj, by rw [hv, ← ha]; simp, ?_⟩
    rw [hb, hd, hc, getElem!_pos]
  · intro it it' x e; simp [sign.rows_loop.body, e]
theorem rows_cells' {w : List U8} {W : Vec 6 (ZMod 16)} (hw : Below 16 w W) {a : List Mldsa.Poly} (hl : a.length = 8)
    (h : ∀ i < 6 * 256, ((a[i / 256]!).val[i % 256]!).val = (w[i]!).val) :
    Mldsa.AllUnder 16 a 6 ∧ Mldsa.vi a 6 = cells W := by
  have e (p : Fin 6) (j : Fin 256) : ((a[p.val]!).val[j.val]!).val = (W (finProdFinEquiv (p, j))).val := by
    have := h (256 * p.val + j.val) (by omega)
    rw [show (256 * p.val + j.val) / 256 = p.val by omega, show (256 * p.val + j.val) % 256 = j.val by omega] at this
    rw [this, ← (below_at.1 hw).2, place_val]
  refine ⟨⟨by omega, fun p hp j hj => by rw [e ⟨p, hp⟩ ⟨j, hj⟩]; exact ZMod.val_lt _⟩, ?_⟩
  exact congrArg Vector.ofFn (funext fun p => congrArg Vector.ofFn (funext fun j => by rw [e]))

attribute [local irreducible] Common.sampleInBall Fips204.ballAfter Mldsa.ballLoop Common.take
@[step] theorem challenge_spec (mu : Std.Array U8 64#usize) (w : Slice U8) (W : Vec 6 (ZMod 16)) (hw : Below 16 w.val W) :
    sign.challenge mu w ⦃ ct c => bytes ct.val = ctOf H (bytes mu.val) W ∧ IsChallenge c (cOf H (bytes mu.val) W) ⦄ := by
  unfold sign.challenge
  have := hw.length
  step as ⟨a, ha⟩
  obtain ⟨h1, h2⟩ := rows_cells' hw (a := a.val) (by simp) ha
  step as ⟨s, hs⟩
  have sv : s.val = a.val := by rw [hs]; simp
  step with Mldsa.commitment_hash_spec .MlDsa65 mu s (by rw [sv]; exact h1) as ⟨hash, hct⟩
  have lc : (ctOf H (bytes mu.val) W).length = 48 := take_length _
  have hct : bytes hash.val = ctOf H (bytes mu.val) W ++ List.replicate 16 0 := by
    rw [hct, sv]
    show Fips204.real.h (_ ++ Fips204.w1Encode Fips204.ml65 (Mldsa.vi a.val 6)) 48 ++ List.replicate 16 0 = _
    rw [h2, w1Encode_cells, real_h _ (by norm_num)]; rfl
  step as ⟨s1, hs1, _⟩
  · simp
  step as ⟨ct, hct'⟩
  have e1 : bytes ct.val = ctOf H (bytes mu.val) W := by
    have : ct.val = hash.val.take 48 := by rw [hct', hs1]; simp [List.slice]
    rw [this, bytes_take, hct, List.take_left' lc]
  step with Mldsa.challenge_exact .MlDsa65 ct.deref (by
    rw [deref_val, ← bytes_length, e1, lc]; decide) as ⟨c, c1, c2⟩
  have c2 : Mldsa.rq c = Fips204.toRq (Vector.ofFn (cOf H (bytes mu.val) W)) := by
    rw [c2, deref_val, e1]
    show Fips204.toRq (Mldsa.ballLoop _ _ 49 (List.take 48 _)).1 = _
    rw [List.take_of_length_le lc.le, ballLoop_eq]; rfl
  refine ⟨e1, below_at.2 ⟨by simp, fun k => residue_of_cast (c1 k k.isLt) ?_⟩, ball_ball _ _⟩
  have := congrArg (fun w : Fips204.Rq => w[k]) c2
  simpa [Mldsa.rq, Fips204.toRq] using this

@[step] theorem transform_spec (c : Mldsa.Poly) (x : Fin 256 → ℤ) (h : IsChallenge c x) :
    sign.transform c ⦃ r => IsHat r x ⦄ := by
  unfold sign.transform
  refine WP.spec_mono (Mldsa.ntt_spec c (red_of_below h.1)) fun r hr => ⟨hr.1, by rw [hr.2, rq_of_below h.1], h.2⟩

theorem product_copy (v : Slice U32) (a p : Usize) (part : Mldsa.Poly) (h : a.val + 256 * (p.val + 1) ≤ v.val.length) :
    sign.product_loop0_loop0 ⟨0#usize, 256#usize⟩ v a p part ⦃ r => ∀ j < 256, r.val[j]! = v.val[a.val + 256 * p.val + j]! ⦄ := by
  unfold sign.product_loop0_loop0
  refine WP.spec_mono (fill_loop _ (fun j (x : U32) => x = v.val[a.val + 256 * p.val + j]!) _ _ part (by simp) (by simp)
    ?_ ?_) fun r h j hj => h.1 j (by simp) hj
  · intro j it it' x _ hj e _ _
    have hj : j.val < 256 := hj
    have := v.property
    simp only [sign.product_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with at_slice as ⟨w, hw⟩
    step as ⟨y, hy⟩
    rw [hy, hw, hi2, hi1, hi]
  · intro it it' x e; simp [sign.product_loop0_loop0.body, e]

theorem product_write {n : ℕ} (out : alloc.vec.Vec U32) (p : Usize) (cs : Mldsa.Poly) (Y : Vec n Fq) (hp : p.val < n)
    (hr : Mldsa.Red cs) (hc : ∀ j : Fin 256, ((cs.val[j.val]!).val : Fq) = Y (finProdFinEquiv (⟨p.val, hp⟩, j)))
    (hl : out.val.length = n * 256) (h0 : ∀ i < 256 * p.val, ∀ h : i < n * 256, (out.val[i]!).val = (Y ⟨i, h⟩).val) :
    sign.product_loop0_loop1 ⟨0#usize, 256#usize⟩ out p cs ⦃ r => r.val.length = n * 256 ∧
      ∀ i < 256 * (p.val + 1), ∀ h : i < n * 256, (r.val[i]!).val = (Y ⟨i, h⟩).val ⦄ := by
  unfold sign.product_loop0_loop1
  refine fill_block _ (fun i (v : U32) => ∀ h : i < n * 256, v.val = (Y ⟨i, h⟩).val) _ _ out hl (by omega) h0 ?_ ?_
  · intro j it it' x hj e l
    have := x.property
    simp only [sign.product_loop0_loop1.body, e, bind_tc_ok]
    step with at_array as ⟨u, hu⟩
    have hu' := hu ▸ hr j hj
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨i1, u, by omega, fun h => residue_of_cast hu' ?_, by rw [hb]⟩
    have e2 : finProdFinEquiv ((⟨p.val, hp⟩ : Fin n), (⟨j.val, hj⟩ : Fin 256)) = ⟨i1.val, h⟩ :=
      Fin.ext (by rw [place_val]; simp; omega)
    rw [hu, hc ⟨j.val, hj⟩, e2]
  · intro it it' x e; simp [sign.product_loop0_loop1.body, e]

theorem product_spec {n : ℕ} (c : Mldsa.Poly) (v : Slice U32) (a count : Usize) (x : Fin 256 → ℤ) (S : Vec n Fq)
    (hc : IsHat c x) (hn : count.val = n) (hl : a.val + n * 256 ≤ v.val.length)
    (hs : ∀ i : Fin (n * 256), (v.val[a.val + i.val]!).val = (S i).val) :
    sign.product c v a count ⦃ r => Below q r.val (scale x S) ⦄ := by
  have := v.property
  unfold sign.product sign.product_loop0
  step as ⟨m, hm⟩
  step with zeros_spec as ⟨out, ho⟩
  refine WP.spec_mono (index_loop _ (fun k (y : alloc.vec.Vec U32) => y.val.length = n * 256 ∧
      ∀ i < 256 * k, ∀ h : i < n * 256, (y.val[i]!).val = (scale x S ⟨i, h⟩).val)
    (fun y => y.val.length = n * 256 ∧
      ∀ i < 256 * n, ∀ h : i < n * 256, (y.val[i]!).val = (scale x S ⟨i, h⟩).val) _ _ out (by simp)
    ⟨by omega, by simp⟩ ?_ ?_) fun r h => below_at.2 ⟨h.1, fun i => h.2 i (by have := i.isLt; omega) i.isLt⟩
  · rintro p it it' y hp e ⟨l, h0⟩
    have hp : p.val < n := by omega
    simp only [sign.product_loop0.body, e, bind_tc_ok]
    step with product_copy v a p _ (by nlinarith) as ⟨part, hpart⟩
    have ev : ∀ j : Fin 256, (part.val[j.val]!).val = (S (finProdFinEquiv (⟨p.val, hp⟩, j))).val := fun j => by
      rw [hpart j j.isLt, ← hs, place_val, Nat.add_assoc]
    have red : Mldsa.Red part := fun j hj => by rw [ev ⟨j, hj⟩]; exact ZMod.val_lt _
    step with Mldsa.ntt_spec as ⟨hat, h1, h1'⟩
    have := hc.1
    step with Mldsa.multiply_out_spec as ⟨cs, h2, h2'⟩
    have key := product_block (S := S) ⟨p.val, hp⟩ hc (fun j => by rw [ev j]; simp) h1' h2'
    step with product_write y p cs (scale x S) hp h2 key l h0 as ⟨y', l', h'⟩
    step
    step
    exact ⟨_, rfl, l', h'⟩
  · rintro it it' y e h
    simp only [sign.product_loop0.body, e, bind_tc_ok]; rw [hn] at h; exact ⟨_, rfl, h⟩

theorem piece_length {l : List U32} {s : KeyPiece} (h : IsPiece l s) : l.length = 2816 := by
  have h1 := h.1.length
  have h2 := h.2.length
  simp only [List.length_take, List.length_drop] at h1 h2
  omega

@[step] theorem times_c_spec (c : Mldsa.Poly) (piece : Slice U32) (x : Fin 256 → ℤ) (s : KeyPiece) (hc : IsChallenge c x)
    (hs : IsPiece piece.val s) :
    sign.times_c c piece ⦃ u v => Below q u.val (scale x s.1) ∧ Below q v.val (scale x s.2) ⦄ := by
  have l := piece_length hs
  obtain ⟨-, v1⟩ := below_at.1 hs.1
  obtain ⟨-, v2⟩ := below_at.1 hs.2
  unfold sign.times_c
  step as ⟨hat, hh⟩
  step with product_spec hat piece 0#usize params.L x s.1 hh (by simp) (by simp [l]) (fun i => by
    have := i.isLt
    rw [← v1 i, show (0#usize : Usize).val + i.val = i.val by simp]; simp_lists) as ⟨u, hu⟩
  step with product_spec hat piece params.NONCE_LEN params.K x s.2 hh (by simp) (by simp [l]) (fun i => by
    have := i.isLt
    rw [← v2 i, nonceLen]; simp_lists) as ⟨v, hv⟩
  exact ⟨hu, hv⟩

@[step] theorem ct0_spec (c : Mldsa.Poly) (t0 : Slice I32) (x : Fin 256 → ℤ) (t : Vec 6 Fq) (hc : IsChallenge c x)
    (ht : IntsAre t0.val (low t)) : sign.ct0 c t0 ⦃ r => IntsAre r.val (scale x (low t)) ⦄ := by
  obtain ⟨l, v⟩ := ints_eq_iff.1 ht
  have qv := q_num
  unfold sign.ct0 sign.ct0_loop0 sign.ct0_loop1
  step with zeros_spec as ⟨lifted, h0⟩
  have first := fill_vec (fun (iter1, lifted1) => sign.ct0_loop0.body t0 iter1 lifted1)
    (fun j (y : U32) => ∀ h : j < 6 * 256, y.val = (modq (low t) ⟨j, h⟩).val) params.COMMIT_LEN lifted id h0 ?_ ?_
  rotate_left
  · intro i it it' y hi e hy
    have hn : i.val < 6 * 256 := by simpa using hi
    have e0 := v ⟨i, hn⟩
    have b0 := low_small t ⟨i, hn⟩
    simp only [commitLen] at hy
    simp only [sign.ct0_loop0.body, e, bind_tc_ok]
    step with at_slice as ⟨a, ha⟩
    rw [← ha] at e0
    step with Mldsa.from_signed_spec a (by omega) as ⟨b, hb⟩
    step as ⟨_, back, _, hk⟩
    refine ⟨b, fun _ => residue_of_cast (by have := Int.emod_lt_of_pos a.val (show (0 : ℤ) < (q : ℕ) by decide); omega) ?_,
      by rw [hk]⟩
    have : ((b.val : ℤ) : Fq) = ((a.val : ℤ) : Fq) := by rw [hb]; exact ZMod.intCast_mod _ q
    rw [Int.cast_natCast] at this
    rw [this, e0]; rfl
  · intro it it' y e; simp [sign.ct0_loop0.body, e]
  step with first as ⟨y', y, hr, ly, hy⟩
  obtain rfl : y = y' := hr
  step as ⟨hat, hh⟩
  step with product_spec hat (alloc.vec.Vec.deref y) 0#usize params.K x (modq (low t)) hh (by simp)
    (by simp [deref_val, ly]) (fun i => by
      rw [deref_val]; simpa using hy i (commitLen ▸ i.isLt) i.isLt) as ⟨p, hp⟩
  obtain ⟨lp, vp⟩ := below_at.1 hp
  step with zeros_spec as ⟨out, ho⟩
  refine WP.spec_mono (fill_vec _ (fun j (y : I32) => ∀ h : j < 6 * 256, y.val = scale x (low t) ⟨j, h⟩) _ out id ho ?_ ?_) ?_
  · intro i it it' y hi e hy
    have hn : i.val < 6 * 256 := by simpa using hi
    have e0 := vp ⟨i, hn⟩
    have b0 := ct0_small hc.2 t ⟨i, hn⟩
    simp only [commitLen] at hy
    simp only [sign.ct0_loop1.body, e, bind_tc_ok]
    step with at_vecu as ⟨a, ha⟩
    rw [← ha] at e0
    step with Mldsa.centre_spec a (by rw [e0]; exact ZMod.val_lt _) as ⟨b, hb⟩
    step as ⟨_, back, _, hk⟩
    refine ⟨b, fun _ => ?_, by rw [hk]⟩
    rw [hb, e0, Nunatak.modq_scale]
    exact Fips204.modpm_cast _ (by omega)
  · intro it it' y e; simp [sign.ct0_loop1.body, e]
  · rintro _ ⟨y, rfl, hy, h⟩
    exact ints_eq_iff.2 ⟨by simpa using hy, fun i => h i (commitLen ▸ i.isLt) i.isLt⟩

end Refine.Stateless.Sign
