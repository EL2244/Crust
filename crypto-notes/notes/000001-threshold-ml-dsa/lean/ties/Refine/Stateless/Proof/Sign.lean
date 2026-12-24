import Refine.Stateless.Proof.SignResponse
import Refine.Stateless.Statement.Messages
import Common.Tools.Norm
/-! # The signature, and the claim Tests -/
noncomputable section
namespace Refine.Stateless.Sign
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open _root_.Nunatak (G ctOf cOf)
open Refine.Nunatak hiding commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len deref_val
  rows_spec transform_spec below_spec above_spec t1_low t1_end t3_low t3_end signature_spec Hinted
open nunatak_stateless
attribute [local simp] commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len k_val l_val parties_val
  beta_val tilde_len ringQ

set_option maxRecDepth 8000

@[step] theorem gamma1_spec : params.GAMMA1 ⦃ r => r.val = 524288 ⦄ := by
  unfold params.GAMMA1
  step as ⟨r, hr, _⟩
  rw [hr]; simp only [I32.size, I32.numBits]; decide

theorem size_lt {n b : ℕ} (hb : 0 < b) (v : Fin n → ℤ) : size v < b ↔ ∀ i, (v i).natAbs < b := by
  simp [size, Finset.sup_lt_iff hb]

@[step] theorem short_spec (z : Slice I32) (ζ : Vec 5 ℤ) (hz : IntsAre z.val ζ) :
    sign.short z ⦃ b => b = true ↔ size ζ < 524288 - 196 ⦄ := by
  obtain ⟨l, v⟩ := ints_eq_iff.1 hz
  unfold sign.short sign.short_loop
  refine WP.spec_mono (all_loop _ (fun j => (z.val[j]!).val.natAbs < 524288 - 196) _ _ true (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    simp only [sign.short_loop.body, e, bind_tc_ok]
    step with at_slice as ⟨a, ha⟩
    step as ⟨s, hs⟩
    step as ⟨g, hg⟩
    step with IScalar.hcast_inBounds_spec as ⟨g', hg'⟩
    have := beta_val
    step as ⟨m, hm, _⟩
    rw [← ha]
    split
    · rename_i h
      have : ¬ a.val.natAbs < 524288 - 196 := by scalar_tac
      simp [this]
    · rename_i h
      have : a.val.natAbs < 524288 - 196 := by scalar_tac
      cases x <;> simp [this]
  · intro it it' x e; simp [sign.short_loop.body, e]
  · intro r h
    rw [h, size_lt (by norm_num)]
    simp only [true_and, ← v]
    exact ⟨fun h i => h i (by simp) (by simp [l]), fun h j _ hj => h ⟨j, by simpa [l] using hj⟩⟩

theorem lift_spec (z : Slice I32) (ζ : Vec 5 ℤ) (hz : IntsAre z.val ζ) (hb : ∀ i, (ζ i).natAbs < 2 ^ 21)
    (s : Std.Array Mldsa.Poly 7#usize) :
    sign.signature_loop0 ⟨0#usize, params.NONCE_LEN⟩ z s ⦃ r => IsZ r (modq ζ) ⦄ := by
  obtain ⟨l, v⟩ := ints_eq_iff.1 hz
  have qv := q_num
  unfold sign.signature_loop0
  refine WP.spec_mono (fill_rows (n := 5) _ (fun i (x : U32) => ∀ h : i < 5 * 256, x.val = (modq ζ ⟨i, h⟩).val) _ _
    (by simp) (by simp) ?_ ?_) fun r g1 => ?_
  · intro i it it' x hi e
    have e0 := v ⟨i, hi⟩
    have b0 := hb ⟨i, hi⟩
    simp only [sign.signature_loop0.body, e, bind_tc_ok]
    step with at_slice as ⟨a, ha⟩
    rw [← ha] at e0
    step with Mldsa.from_signed_spec a (by omega) as ⟨b, hb⟩
    step as ⟨p, hp⟩
    step as ⟨j, hj⟩
    step as ⟨c, back, hc, hk⟩
    step as ⟨d, hd⟩
    refine ⟨p, j, b, hp, hj, fun _ => residue_of_cast
      (by have := Int.emod_lt_of_pos a.val (show (0 : ℤ) < (q : ℕ) by decide); omega) ?_, by rw [hk, hd, hc, getElem!_pos]⟩
    have : ((b.val : ℤ) : Fq) = ((a.val : ℤ) : Fq) := by rw [hb]; exact ZMod.intCast_mod _ q
    rw [Int.cast_natCast] at this
    rw [this, e0]; rfl
  · intro it it' x e; simp [sign.signature_loop0.body, e]
  · refine ⟨⟨by simp, fun p hp j hj => ?_⟩, funext fun i => ?_⟩
    · have := g1 (256 * p + j) (by omega) (by omega)
      rw [show (256 * p + j) / 256 = p by omega, show (256 * p + j) % 256 = j by omega] at this
      rw [this]; exact ZMod.val_lt _
    · have := g1 i i.isLt i.isLt
      simp only [Fips204.toVec, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
      rw [this]; simp

theorem poly_ne (a b : Mldsa.Poly) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU32 a b ⦃ r => r = true ↔ Mldsa.ri a ≠ Mldsa.ri b ⦄ := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.to_slice
    b.to_slice fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  have : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = ok (decide (a = b)) := by
    rw [← e', ← e]
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  have inj : Mldsa.ri a = Mldsa.ri b ↔ a = b := ⟨fun e => Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp)
    fun j h1 h2 => by
      have hj : j < 256 := by simpa using h1
      have : (Mldsa.ri a)[j] = (Mldsa.ri b)[j] := by rw [e]
      simp only [Mldsa.ri, Vector.getElem_ofFn, Nat.cast_inj] at this
      rw [getElem!_pos a.val j h1, getElem!_pos b.val j h2] at this
      exact UScalar.eq_of_val_eq this), fun e => by rw [e]⟩
  simp [core.array.equality.PartialEqArray.ne, this, inj]

theorem hints_loop_on (P : Fips204.Params) (hP : Mldsa.par .MlDsa65 = P) (hk : P.k = 6)
    (w target : Std.Array Mldsa.Poly 8#usize) (h : Std.Array Mldsa.Hint 8#usize) (hw : Mldsa.AllRed w.val 6) :
    sign.signature_loop1 ⟨0#usize, params.K⟩ w target h true ⦃ h' b' =>
      Mldsa.v2 h'.val _ = Fips204.hintFor P (Mldsa.vi target.val _) (Mldsa.vq w.val _) ∧ (b' = true ↔
        Vector.zipWith (Vector.zipWith (Fips204.useHint P))
          (Fips204.hintFor P (Mldsa.vi target.val _) (Mldsa.vq w.val _)) (Mldsa.vq w.val _) = Mldsa.vi target.val _) ⦄ := by
  let row (j : ℕ) : Fips204.R2 := Vector.zipWith (fun a r => Fips204.highBits P r ≠ a)
    (Mldsa.ri target.val[j]!) (Mldsa.rq w.val[j]!)
  unfold sign.signature_loop1
  refine index_loop _ (fun k (x : Std.Array Mldsa.Hint 8#usize × Bool) => (∀ j < k, Mldsa.r2 x.1.val[j]! = row j) ∧
    (x.2 = true ↔ ∀ j < k, Vector.zipWith (Fips204.useHint P) (row j) (Mldsa.rq w.val[j]!) =
      Mldsa.ri target.val[j]!)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨x, b1⟩ hi en ⟨h2, h3⟩
    dsimp only at h2 h3
    have hi : i.val < 6 := by simpa using hi
    have i8 : i.val < (8#usize).val := by simp; omega
    have hr := hw.2 i.val hi
    simp only [sign.signature_loop1.body, en, bind_tc_ok]
    step with at_array w i i8 as ⟨a, ha⟩
    step with Mldsa.high_bits_spec .MlDsa65 a (ha ▸ hr) as ⟨a1, _, e1⟩
    step with at_array target i i8 as ⟨a2, ha2⟩
    step with Mldsa.differences_spec as ⟨a3, e3⟩
    step as ⟨x1, ex⟩
    step with at_array x1 i i8 as ⟨a4, ha4⟩
    step with at_array w i i8 as ⟨a5, ha5⟩
    step with Mldsa.use_hints_spec .MlDsa65 a4 a5 (ha5 ▸ hr) as ⟨a6, _, e6⟩
    step with at_array target i i8 as ⟨a7, ha7⟩
    step with poly_ne as ⟨c, hc⟩
    rw [hP] at e1 e6
    have er : Mldsa.r2 a3 = row i.val := by
      rw [e3, e1, ha, ha2]
      exact Vector.ext fun j hj => by simp only [row, Vector.getElem_zipWith, Vector.getElem_map]
    rw [ex, Mldsa.set_get x i a3 _ i8, if_pos rfl] at ha4
    rw [e6, ha4, er, ha5, ha7] at hc
    have rows : ∀ j < i.val + 1, Mldsa.r2 x1.val[j]! = row j := fun j hj => by
      rw [ex, Mldsa.set_get x i a3 _ i8]
      split
      · rename_i c; rw [c, er]
      · exact h2 j (by omega)
    split <;> rename_i g <;> simp only [WP.spec_ok]
    · exact ⟨(x1, false), rfl, rows, by
        rw [Nat.forall_lt_succ_right]; exact ⟨(by cases ·), fun k => absurd k.2 (hc.1 g)⟩⟩
    · exact ⟨(x1, b1), rfl, rows, by
        rw [Nat.forall_lt_succ_right, ← h3]
        exact ⟨fun k => ⟨k, by_contra fun n => g (hc.2 n)⟩, fun k => k.1⟩⟩
  · rintro it it' ⟨x, b1⟩ en ⟨h2, h3⟩
    simp only [sign.signature_loop1.body, en, bind_tc_ok]
    rw [k_val, ← hk] at h2 h3
    have rows (j : ℕ) (hj : j < P.k) : (Fips204.hintFor P (Mldsa.vi target.val _) (Mldsa.vq w.val _))[j] = row j := by
      simp only [Fips204.hintFor, Mldsa.vi, Mldsa.vq, row, Vector.getElem_zipWith, Vector.getElem_ofFn]
    refine (WP.spec_ok _).2 ⟨_, rfl, Vector.ext fun j hj => ?_, h3.trans ?_⟩
    · rw [rows j hj, ← h2 j hj, Mldsa.v2, Vector.getElem_ofFn]
    · rw [Vector.ext_iff]
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      rw [Vector.getElem_zipWith, rows j hj, Mldsa.vq, Mldsa.vi, Vector.getElem_ofFn, Vector.getElem_ofFn]

theorem centre_polys {n : ℕ} (z : Vec n Fq) : Fips204.centre (Nunatak.polys z) = Nunatak.polys (centred z) :=
  Fips204.flat_ext (by rw [Fips204.flat_centre, ← Fips204.toVec_eq, ← Fips204.toVec_eq, toVec_polys, toVec_polys])

theorem estimate_spec {key : mldsa.verify.PublicKey} {a : Rho × Mat} {t : Vec 6 Fq} (hk : IsKey key a t) (p : Mldsa.Poly)
    {c : Fin 256 → ℤ} (hc : IsChallenge p c) (z w : Slice Mldsa.Poly) {Z : Vec 5 Fq} (hz : Mldsa.AllRed z.val 5)
    (hZ : Fips204.toVec (Mldsa.vq z.val 5) = Z) (hw : 6 ≤ w.val.length) :
    mldsa.verify.PublicKey.estimate_for key p z w ⦃ r => r.val.length = w.val.length ∧ Mldsa.AllRed r.val 6 ∧
      Mldsa.vq r.val 6 = Nunatak.polys (a.2.app Z - scale c (scaleUp (high t))) ⦄ := by
  obtain ⟨hset, hpub, T, hT, hA⟩ := hk
  have est := fun A => Mldsa.estimate_for_spec key A p z w hpub
  obtain ⟨-, ⟨T', hT', hm⟩, -⟩ := hpub
  have hT'' : Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used
      (Fips204.pkDecode Fips204.ml65 (PK.of a t).encode).1 = some T := by
    revert T'; rw [hset]; intro T' hT' hm
    rw [← matrix_unique hm hT]; exact hT'
  rw [hset] at est
  refine WP.spec_mono (est T hT'' (red_of_below hc.1) hz hw) fun r ⟨h1, h2, h3⟩ => ⟨h2.1, h1, ?_⟩
  have e0 : Mldsa.centre1 (Mldsa.rq p) = Vector.ofFn c := Vector.ext fun j hj => by
    rw [rq_of_below hc.1, Mldsa.centre1, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_ofFn]
    exact Fips204.modpm_cast _ (by have := hc.2.1 ⟨j, hj⟩; omega)
  have e1 : modq (centred Z) = Z := by funext i; simp [modq, centred]
  have e2 : (Vector.ofFn c).get = c := by funext k; simp [Vector.get_eq_getElem]
  have := approximation_model (PK.of a t).encode T (Nunatak.polys (centred Z)) (Vector.ofFn c)
  rw [toPK_encode, toVec_polys, hA, e1, e2] at this
  rw [this, polys_toVec, ← centre_polys, ← hZ, polys_toVec, ← e0]
  exact h3

theorem hint_polys (V : Vec 6 Fq) (W : Vec 6 (ZMod 16)) :
    Fips204.hintFor Fips204.ml65 (cells W) (Nunatak.polys V) = Nunatak.polys fun k => decide (highBits V k ≠ W k) :=
  Vector.ext fun r hr => Vector.ext fun k hk => by
    have u := Fips204.useHint_eq (p := Fips204.ml65) rfl false (V (finProdFinEquiv (⟨r, hr⟩, ⟨k, hk⟩)))
    rw [Fips204.useHint_false] at u
    simp only [Fips204.hintFor, cells, Nunatak.polys, Vector.getElem_zipWith, Vector.getElem_ofFn, u]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simp only [highBits_form, ne_eq, Nat.cast_inj]
    exact not_congr (ZMod.val_injective 16).eq_iff
theorem use_polys (h : Vec 6 Bool) (V : Vec 6 Fq) (W : Vec 6 (ZMod 16)) :
    Vector.zipWith (Vector.zipWith (Fips204.useHint Fips204.ml65)) (Nunatak.polys h) (Nunatak.polys V) = cells W ↔
      ∀ k, useHint (h k) (V k) = W k := by
  constructor
  · intro e k
    have := congrArg (fun w : Vector Fips204.R 6 => w[k.divNat][k.modNat]) e
    simp only [cells, Nunatak.polys, Fin.getElem_fin, Vector.getElem_zipWith, Vector.getElem_ofFn,
      Fips204.useHint_eq (p := Fips204.ml65) rfl, Nat.cast_inj, Fin.eta] at this
    rw [show finProdFinEquiv (k.divNat, k.modNat) = k from finProdFinEquiv.apply_symm_apply k] at this
    exact ZMod.val_injective 16 this
  · intro e
    refine Vector.ext fun r hr => Vector.ext fun k hk => ?_
    simp only [cells, Nunatak.polys, Vector.getElem_zipWith, Vector.getElem_ofFn,
      Fips204.useHint_eq (p := Fips204.ml65) rfl, e]
theorem centred_small {n : ℕ} {ζ : Vec n ℤ} (h : ∀ i, (ζ i).natAbs < 2 ^ 21) : centred (modq ζ) = ζ :=
  Common.centred_modq ζ (((size_lt (by norm_num) ζ).2 h).le.trans (by decide))
theorem hints_loop_spec (w target : Std.Array Mldsa.Poly 8#usize) (h : Std.Array Mldsa.Hint 8#usize) (V : Vec 6 Fq)
    (W : Vec 6 (ZMod 16)) (hw : Mldsa.AllRed w.val 6) (hV : Mldsa.vq w.val 6 = Nunatak.polys V)
    (hW : Mldsa.vi target.val 6 = cells W) (η : Vec 6 Bool) (hη : η = fun k => decide (highBits V k ≠ W k)) :
    sign.signature_loop1 ⟨0#usize, params.K⟩ w target h true ⦃ h' b' =>
      Mldsa.v2 h'.val 6 = Nunatak.polys η ∧ (b' = true ↔ ∀ k, useHint (η k) (V k) = W k) ⦄ := by
  step with hints_loop_on Fips204.ml65 rfl rfl w target h hw as ⟨h', b', e1, e2⟩
  have e : Fips204.hintFor Fips204.ml65 (Mldsa.vi target.val 6) (Mldsa.vq w.val 6) = Nunatak.polys η := by
    rw [hV, hW, hη]; exact hint_polys V W
  refine ⟨Eq.trans e1 e, e2.trans (Iff.trans (iff_of_eq ?_) (use_polys _ V W))⟩
  rw [← e, ← hV, ← hW]
theorem encode_spec (ct : Slice U8) (z : Slice Mldsa.Poly) (h : Slice Mldsa.Hint) (sig : Slice U8) (ζ : Vec 5 ℤ)
    (η : Vec 6 Bool) (hct : ct.val.length = 48) (hz : Mldsa.AllRed z.val 5)
    (hZ : Fips204.toVec (Mldsa.vq z.val 5) = modq ζ) (short : size ζ < 524288 - 196) (lh : 6 ≤ h.val.length)
    (hh : Mldsa.v2 h.val 6 = Nunatak.polys η) (ls : sig.val.length = 3309) :
    mldsa.encode.sig_encode .MlDsa65 ct z h sig ⦃ b r => (b = true ↔ (Finset.univ.filter fun k => η k).card ≤ 55) ∧
      (b = true → bytes r.val = sigBytes ⟨bytes ct.val, modq ζ, η⟩) ⦄ := by
  have small := (size_lt (by norm_num) ζ).1 short
  have ez : Fips204.centre (Mldsa.vq z.val 5) = Nunatak.polys (centred (modq ζ)) := by
    rw [← polys_toVec (Mldsa.vq z.val 5), hZ, centre_polys]
  have within : Fips204.Within (-524288) 524288 (Fips204.centre (Mldsa.vq z.val 5)) := fun i j => by
    have := small (finProdFinEquiv (i, j))
    rw [ez, get_polys, centred_small fun i => by have := small i; omega]
    omega
  have ew : Fips204.weight (Mldsa.v2 h.val 6) = (Finset.univ.filter fun k => η k).card := by
    rw [hh, ← Fips204.weight_toVec, toVec_polys]; rfl
  refine WP.spec_mono (Mldsa.sig_encode_spec .MlDsa65 ct z h sig hz within lh) fun ⟨b, r⟩ ⟨k1, _, k3⟩ =>
    ⟨k1.trans ?_, fun g => (k3 g).trans ?_⟩
  · show sig.val.length = 3309 ∧ 48 ≤ ct.val.length ∧ Fips204.weight (Mldsa.v2 h.val 6) ≤ 55 ↔ _
    rw [ew, ls, hct]; simp
  · show Fips204.sigEncode Fips204.ml65 ((bytes ct.val).take 48) (Fips204.centre (Mldsa.vq z.val 5)) (Mldsa.v2 h.val 6) = _
    rw [ez, hh, List.take_of_length_le (by rw [bytes_length, hct])]; rfl

theorem signature_on (key : mldsa.verify.PublicKey) (a : Rho × Mat) (t : Vec 6 Fq) (ct : Slice U8) (p : Mldsa.Poly)
    (c : Fin 256 → ℤ) (z : Slice I32) (ζ : Vec 5 ℤ) (w : Slice U8) (w1 : Vec 6 (ZMod 16)) (hk : IsKey key a t)
    (hct : ct.val.length = 48) (hc : IsChallenge p c) (hz : IntsAre z.val ζ) (hb : ∀ i, (ζ i).natAbs < 2 ^ 21)
    (hw : Below 16 w.val w1) (r : Vec 6 Fq) (hr : a.2.app (modq ζ) - scale c (scaleUp (Common.high t)) = r) (η : Vec 6 Bool)
    (hη : η = fun k => decide (highBits r k ≠ w1 k)) (C : Prop) (hC : C ↔ size ζ < 524288 - 196 ∧
      (∀ k, useHint (η k) (r k) = w1 k) ∧ (Finset.univ.filter fun k => η k).card ≤ 55) :
    sign.signature key ct p z w ⦃ y => (y = none ∧ ¬ C) ∨
      (y.map (bytes ·.val) = some (sigBytes ⟨bytes ct.val, modq ζ, η⟩) ∧ C) ⦄ := by
  have lz := hz.length
  have lw := hw.length
  have := tilde_len; have := nonceLen; have := commitLen
  unfold sign.signature
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]
  step as ⟨b, hs⟩
  split
  swap
  · rename_i g
    exact (WP.spec_ok _).2 (.inl ⟨rfl, fun k => g (hs.2 (hC.1 k).1)⟩)
  rename_i g
  have short := hs.1 g
  step with lift_spec z ζ hz hb as ⟨resp, hresp⟩
  step as ⟨s, es⟩
  have sv : s.val = resp.val := by rw [es]; simp
  step as ⟨s1, back, hs1, hback⟩
  step with estimate_spec hk p hc s s1 (sv ▸ hresp.1) (sv ▸ hresp.2) (by rw [hs1]; simp) as ⟨v, v1, v2, v3⟩
  have ev := Mldsa.Verifier.back_val hs1 hback v1
  rw [hr] at v3
  step as ⟨target, ht⟩
  obtain ⟨-, ht⟩ := rows_cells' hw (a := target.val) (by simp) ht
  step with hints_loop_spec (back v) target _ r w1 (ev ▸ v2) (ev ▸ v3) ht η hη as ⟨h, reached, e1, e2⟩
  step with zeros_spec as ⟨sig, hsig⟩
  split
  swap
  · rename_i g2
    exact (WP.spec_ok _).2 (.inl ⟨rfl, fun k => g2 (e2.2 (hC.1 k).2.1)⟩)
  rename_i g2
  step as ⟨s3, e3⟩
  have sv3 : s3.val = resp.val := by rw [e3]; simp
  step as ⟨s4, e4⟩
  have sv4 : s4.val = h.val := by rw [e4]; simp
  step with deref_mut_spec as ⟨s5, back5, hs5, hb5⟩
  step with encode_spec ct s3 s4 s5 ζ η hct (sv3 ▸ hresp.1) (sv3 ▸ hresp.2) short (by rw [sv4]; simp) (sv4 ▸ e1)
    (by rw [hs5, hsig, sig_len]) as ⟨b1, s6, k1, k3⟩
  split
  · rename_i g3
    exact (WP.spec_ok _).2 (.inr ⟨by rw [Option.map_some, hb5, k3 g3], hC.2 ⟨short, e2.1 g2, k1.1 g3⟩⟩)
  · rename_i g3
    exact (WP.spec_ok _).2 (.inl ⟨rfl, fun k => g3 (k1.2 (hC.1 k).2.2)⟩)

theorem signature_spec (key : mldsa.verify.PublicKey) (a : Rho × Mat) (t : Vec 6 Fq) (ct : Slice U8) (p : Mldsa.Poly)
    (c : Fin 256 → ℤ) (z : Slice I32) (ζ : Vec 5 ℤ) (w : Slice U8) (w1 : Vec 6 (ZMod 16)) (hk : IsKey key a t)
    (hct : ct.val.length = 48) (hc : IsChallenge p c) (hz : IntsAre z.val ζ) (hb : ∀ i, (ζ i).natAbs < 2 ^ 21)
    (hw : Below 16 w.val w1) :
    let r := a.2.app (modq ζ) - scale c (scaleUp (Common.high t))
    let σ : Sig := ⟨bytes ct.val, modq ζ, fun k => highBits r k ≠ w1 k⟩
    sign.signature key ct p z w ⦃ y => y.map (bytes ·.val) =
      if size ζ < 524288 - 196 ∧ (∀ k, useHint (σ.h k) (r k) = w1 k) ∧ (Finset.univ.filter fun k => σ.h k).card ≤ 55
      then some (sigBytes σ) else none ⦄ := by
  dsimp only
  generalize hr : a.2.app (modq ζ) - scale c (scaleUp (Common.high t)) = r
  refine WP.spec_mono (signature_on key a t ct p c z ζ w w1 hk hct hc hz hb hw r hr _ rfl _ Iff.rfl) ?_
  rintro y (⟨rfl, n⟩ | ⟨e, k⟩)
  · exact (if_neg n).symm
  · exact e.trans (if_pos k).symm

/-- With the commitment hash of w₁, the three tests of the signature are the model's: UseHint leads to w₁, and the verifier
accepts. -/
theorem tests_accepts (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (ζ : Vec 5 ℤ) (w1 : Vec 6 (ZMod 16)) (h : Vec 6 Bool)
    (hb : ∀ i, (ζ i).natAbs < 2 ^ 21) :
    let mu := Stateless.muOf H (.of a t) msg
    let r := a.2.app (modq ζ) - scale (cOf H mu w1) (scaleUp (Common.high t))
    (size ζ < 524288 - 196 ∧ (∀ k, useHint (h k) (r k) = w1 k) ∧ (Finset.univ.filter fun k => h k).card ≤ 55) ↔
      (∀ k, useHint (h k) (r k) = w1 k) ∧ Accepts a t msg ⟨ctOf H mu w1, modq ζ, h⟩ := by
  intro mu r
  rw [accepts_iff]
  dsimp only
  rw [centred_small hb]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, ⟨h1, ?_⟩, h3⟩
    have : (fun i => useHint (h i) (r i)) = w1 := funext h2
    exact congrArg (fun x => take 48 (H (mu ++ w1Encode x))) this.symm
  · exact fun ⟨h2, ⟨h1, _⟩, h3⟩ => ⟨h1, h2, h3⟩

/-- The response stays far inside (-q/2, q/2). -/
theorem response_small (ψ : Vec 5 Fq) (γ : Vec 5 (ZMod 8)) (d : Party → Vec 5 (ZMod 8)) (k : Party → Vec 5 ℤ)
    (hk : ∀ j i, (k j i).natAbs ≤ 126) (i : Fin (5 * 256)) :
    (((ψ i).val + (γ i).val - ditherSum d i) / 8 - G - ∑ j, k j i : ℤ).natAbs < 2 ^ 21 := by
  have := val_lt_q (ψ i); have := ZMod.val_lt (γ i)
  have := ZMod.val_lt (d 0 i); have := ZMod.val_lt (d 1 i); have := ZMod.val_lt (d 2 i); have := ZMod.val_lt (d 3 i)
  have := hk 0 i; have := hk 1 i; have := hk 2 i; have := hk 3 i
  have gv : ((G : ℕ) : ℤ) = 523776 := rfl
  rw [ditherSum, Fin.sum_univ_four, Fin.sum_univ_four, gv]
  omega

/-- The signature of a release is the one that the response z gives. -/
theorem sigAt_eq (L : Setting) (i : Item) (cl : Claim) (u : Vec 5 (ZMod 8)) (m : Vec 5 ℕ) :
    let ζ : Vec 5 ℤ := fun k => (((L.seen i cl).resp k).val + (L.g i.1 k).val -
      ditherSum (update (fun j => Nunatak.dither (L.X i.1 j)) L.me u) k) / 8 - G -
      ∑ j, update (fun j => maskOf (L.P i j)) L.me (fun k => (m k : ℤ) - 126) j k
    L.sigAt i cl u m = ⟨ctOf H L.mu (L.w1 i), modq ζ,
      fun k => highBits (L.a.2.app (modq ζ) - scale (L.c i) (scaleUp (Common.high L.t))) k ≠ L.w1 i k⟩ := by
  intro ζ
  have : (L.sigAt i cl u m).z = modq ζ := by
    funext k; simp only [Setting.sigAt, Nunatak.signature, modq, ζ]; push_cast; ring
  rw [← this]; rfl

end Refine.Stateless.Sign

namespace Refine.Stateless
theorem tests : Tests where
  challenge := Sign.challenge_spec
  low v w e ψ w1 t c := Sign.low_test_spec v w e ψ w1 t c
  high := Sign.high_test_spec
  response := Sign.response_spec'
  signature := Sign.signature_spec
end Refine.Stateless
