import Refine.Nunatak.Proof.ValuesLoops
import Refine.Nunatak.Proof.ValuesRing
import Refine.Mldsa.Proof.Exact
import Refine.Mldsa.Proof.Hash
import Refine.Mldsa.Proof.Verify
import Fips204.Proof.Model
import Common.Tools.Encoding
/-! # μ, the challenge and the signature -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak
attribute [local simp] commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len ringQ lateBits

set_option maxRecDepth 8000

theorem challenge_ct (mu : Bytes) (W : Vec 6 (ZMod 16)) : (challengeAt mu W).2.1 = take 48 (H (mu ++ w1Encode W)) := rfl
theorem challenge_c (mu : Bytes) (W : Vec 6 (ZMod 16)) :
    (challengeAt mu W).2.2 = sampleInBall (H (challengeAt mu W).2.1) := by
  simp only [challengeAt, cOf]
theorem take_length (o : Out) : (take 48 o).length = 48 := by simp [take]
theorem real_h (y : Bytes) {m : ℕ} (hm : m ≤ 256) : Fips204.real.h y m = take m (H y) := (Fips204.take_out y hm).symm

@[step] theorem hash_mu_spec (key : online.KeyHeld) (f : Slice U8) (a : Rho × Mat) (t : Vec 6 Fq) (hk : IsKey key.pk a t) :
    online.hash_mu key f ⦃ r => bytes r.val = muOf a t (bytes f.val) ⦄ := by
  unfold online.hash_mu
  refine WP.spec_mono (Mldsa.mu_internal_spec _ _) fun r hr => ?_
  rw [hr, hk.2.1.2.2.2.2, real_h _ (by norm_num), real_h _ (by norm_num)]; rfl

/-- The model's SampleInBall is the loop on the first 256 bytes. -/
theorem ball_after (X : Fips204.Xof) (ct : Bytes) (k : Fin 256) : sampleInBall (X.out ct) k = (Fips204.ballAfter 49 (X.H ct) 256).1 k := by
  have l : (List.ofFn (X.out ct)).drop 8 = (List.range' 8 (256 - 8)).map (X.H ct) :=
    List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range'])
      fun i _ _ => by
        simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Fips204.Xof.out, one_mul]
  unfold Common.sampleInBall Fips204.ballAfter
  rw [l]
  generalize (List.range' 8 (256 - 8)).map (X.H ct) = L
  refine congrArg (fun f => (List.foldl f ((fun _ => 0 : ℕ → ℤ), 256 - 49) L).1 k) ?_
  funext ⟨c, i⟩ j
  unfold Fips204.ballStep
  by_cases h : i < 256 ∧ j.val ≤ i
  · have e2 : X.out ct (Fin.ofNat 256 ((i - 207) / 8)) = X.H ct ((i - (256 - 49)) / 8) :=
      congrArg (X.H ct) (Nat.mod_eq_of_lt (by omega))
    simp only [if_pos h, e2]
  · simp only [h, if_false]
theorem ballStep_le (tau : ℕ) (x : ℕ → Fin 256) (l : List (Fin 256)) (t : (ℕ → ℤ) × ℕ) (h : t.2 ≤ 256) :
    (l.foldl (Fips204.ballStep tau x) t).2 ≤ 256 := by
  induction l generalizing t with
  | nil => exact h
  | cons j l ih =>
    refine ih _ ?_
    unfold Fips204.ballStep
    split
    · dsimp only; omega
    · exact h
theorem after_weight (tau n : ℕ) (x : ℕ → Fin 256) : (∀ k, ((Fips204.ballAfter tau x n).1 k).natAbs ≤ 1) ∧
    ∑ k ∈ Finset.range 256, ((Fips204.ballAfter tau x n).1 k).natAbs + (256 - tau) = (Fips204.ballAfter tau x n).2 ∧
    (Fips204.ballAfter tau x n).2 ≤ 256 := by
  obtain ⟨w1, ws⟩ := Fips204.ballStep_weight tau x ((List.range' 8 (n - 8)).map x) (fun _ => 0, 256 - tau)
    (by simp) (by simp) (by simp)
  exact ⟨w1, ws, ballStep_le _ _ _ _ (by simp)⟩
attribute [local irreducible] Common.sampleInBall Fips204.ballAfter Mldsa.ballLoop Common.take
/-- The weight of the model's challenge, and the count at which the loop ends. -/
theorem ball_weight (X : Fips204.Xof) (ct : Bytes) : (∀ k, (sampleInBall (X.out ct) k).natAbs ≤ 1) ∧
    ∑ k, (sampleInBall (X.out ct) k).natAbs + 207 = (Fips204.ballAfter 49 (X.H ct) 256).2 ∧
    (Fips204.ballAfter 49 (X.H ct) 256).2 ≤ 256 := by
  obtain ⟨w1, ws, w2⟩ := after_weight 49 256 (X.H ct)
  refine ⟨fun k => by rw [ball_after]; exact w1 k, ?_, w2⟩
  rw [Finset.sum_congr rfl fun k _ => by rw [ball_after],
    Fin.sum_univ_eq_sum_range fun k => ((Fips204.ballAfter 49 (X.H ct) 256).1 k).natAbs]
  exact ws
theorem ball_ball (X : Fips204.Xof) (ct : Bytes) : Ball (sampleInBall (X.out ct)) :=
  ⟨(ball_weight X ct).1, by have := (ball_weight X ct).2; omega⟩
theorem ballLoop_eq (X : Fips204.Xof) (ct : Bytes) :
    (Mldsa.ballLoop X Mldsa.used 49 ct).1 = Vector.ofFn (sampleInBall (X.out ct)) :=
  Vector.ext fun k hk => by
    rw [Vector.getElem_ofFn, ball_after]
    exact (Mldsa.ballLoop_after (X := X) (b := Mldsa.used) (rho := ct) (by norm_num)).2 ⟨k, hk⟩
/-- The standard's SampleInBall ends exactly where the model's challenge has its 49 entries. -/
theorem ball_whole (X : Fips204.Xof) (ct : Bytes) : Fips204.sampleInBall Fips204.ml65 X Mldsa.used ct =
    if (Finset.univ.filter fun k => sampleInBall (X.out ct) k ≠ 0).card = 49 then some (Vector.ofFn (sampleInBall (X.out ct)))
    else none := by
  have e : (Finset.univ.filter fun k => sampleInBall (X.out ct) k ≠ 0).card = ∑ k, (sampleInBall (X.out ct) k).natAbs := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (ball_weight X ct).1 k
    split <;> omega
  have w := (ball_weight X ct).2.1
  have a := (Mldsa.ballLoop_after (X := X) (b := Mldsa.used) (rho := ct) (tau := 49) (by norm_num)).1
  rw [Mldsa.sampleInBall_total, e]
  show (if (Mldsa.ballLoop _ _ 49 ct).2 = 256 then some (Mldsa.ballLoop _ _ 49 ct).1 else none) = _
  rw [a, ballLoop_eq]
  exact if_congr (by show (Fips204.ballAfter 49 _ 256).2 = 256 ↔ _; omega) rfl rfl

theorem get_polys {n : ℕ} {α : Type} (v : Vec n α) (r : Fin n) (k : Fin 256) :
    (polys v)[r][k] = v (finProdFinEquiv (r, k)) := by simp [polys]
theorem toVec_polys {n : ℕ} {α : Type} (v : Vec n α) : Fips204.toVec (polys v) = v := funext fun i => by
  rw [Fips204.toVec, get_polys]; exact congrArg v (finProdFinEquiv.apply_symm_apply i)
theorem polys_toVec {n : ℕ} {α : Type} (v : Vector (Vector α 256) n) : polys (Fips204.toVec v) = v :=
  Fips204.flat_ext (toVec_polys _)
/-- The high bits as whole numbers. -/
def cells (W : Vec 6 (ZMod 16)) : Vector Fips204.R 6 := polys fun i => ((W i).val : ℤ)
theorem w1Encode_cells (W : Vec 6 (ZMod 16)) : Fips204.w1Encode Fips204.ml65 (cells W) = w1Encode W := by
  have f : (q - 1) / (2 * Fips204.ml65.gamma2) - 1 = 15 := rfl
  have f4 : Fips204.bitlen 15 = 4 := Fips204.bitlens.2.2.2.2.2.2.2.2.2.1
  rw [Fips204.w1Encode, f, Common.w1Encode_form, ← Fips204.flatMap_bitPack 4 _ fun _ => ZMod.val_lt _, cells, polys,
    Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  rw [Fips204.simpleBitPack_eq _ _ fun j => by
    rw [f4]; simp only [Fin.getElem_fin, Vector.getElem_ofFn, Int.toNat_natCast]; exact ZMod.val_lt _, f4]
  exact congrArg _ (funext fun j => by simp only [Fips204.Ntt.elt, Fin.getElem_fin, Vector.getElem_ofFn, Int.toNat_natCast])
theorem rows_cells {w1 : List U32} {W : Vec 6 (ZMod 16)} (hw : Below 16 w1 W) {a : List Mldsa.Poly} (hl : a.length = 8)
    (h : ∀ p < 6, ∀ j < 256, (a[p]!).val[j]! = w1[256 * p + j]!) : Mldsa.AllUnder 16 a 6 ∧ Mldsa.vi a 6 = cells W := by
  have e (p : Fin 6) (j : Fin 256) : ((a[p.val]!).val[j.val]!).val = (W (finProdFinEquiv (p, j))).val := by
    rw [h p p.isLt j j.isLt, ← (below_at.1 hw).2, place_val]
  refine ⟨⟨by omega, fun p hp j hj => by rw [e ⟨p, hp⟩ ⟨j, hj⟩]; exact ZMod.val_lt _⟩, ?_⟩
  exact congrArg Vector.ofFn (funext fun p => congrArg Vector.ofFn (funext fun j => by rw [e]))

@[step] theorem challenge_of_spec (mu : Std.Array U8 64#usize) (w1 : Slice U32) (W : Vec 6 (ZMod 16))
    (hw : Below 16 w1.val W) : online.challenge_of mu w1 ⦃ ct c =>
      bytes ct.val = (challengeAt (bytes mu.val) W).2.1 ++ List.replicate 16 0 ∧
      IsChallenge c (challengeAt (bytes mu.val) W).2.2 ⦄ := by
  unfold online.challenge_of
  have := hw.length
  step as ⟨a, ha⟩
  obtain ⟨h1, h2⟩ := rows_cells hw (a := a.val) (by simp) ha
  step as ⟨s, hs⟩
  have sv : s.val = a.val := by rw [hs]; simp
  step with Mldsa.commitment_hash_spec .MlDsa65 mu s (by rw [sv]; exact h1) as ⟨ct, hct⟩
  have hct : bytes ct.val = ctOf H (bytes mu.val) W ++ List.replicate 16 0 := by
    rw [hct, sv]
    show Fips204.real.h (_ ++ Fips204.w1Encode Fips204.ml65 (Mldsa.vi a.val 6)) 48 ++ List.replicate 16 0 = _
    rw [h2, w1Encode_cells, real_h _ (by norm_num)]; rfl
  step as ⟨s1, hs1⟩
  have sv1 : s1.val = ct.val := by rw [hs1]; simp
  step with Mldsa.challenge_exact .MlDsa65 s1 (by rw [sv1]; simp; decide) as ⟨c, c1, c2⟩
  have lc : (ctOf H (bytes mu.val) W).length = 48 := take_length _
  have c2 : Mldsa.rq c = Fips204.toRq (Vector.ofFn (cOf H (bytes mu.val) W)) := by
    rw [c2, sv1, hct]
    show Fips204.toRq (Mldsa.ballLoop _ _ 49 (List.take 48 _)).1 = _
    rw [List.take_left' lc, ballLoop_eq]; rfl
  refine ⟨hct, below_at.2 ⟨by simp, fun k => residue_of_cast (c1 k k.isLt) ?_⟩, ball_ball _ _⟩
  have := congrArg (fun w : Fips204.Rq => w[k]) c2
  simpa [Mldsa.rq, Fips204.toRq, challengeAt] using this

/-- The stock verifier of the model under H, written out. -/
theorem accepts_iff (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (σ : Sig) : Accepts a t msg σ ↔
    (size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H (muOf a t msg ++ w1Encode fun i => useHint (σ.h i)
      ((a.2.app σ.z - scale (sampleInBall (H σ.ct)) (scaleUp (high t))) i)))) ∧ weight σ.h ≤ 55 := by
  refine Iff.trans (iff_of_eq (congrArg (· = PMF.pure True) ?_)) Fips204.pure_eq_true
  simp only [LowerBounds.Exact.law, Env.law, Env.closed, Env.fixed, PMF.pure_bind]
  exact PMF.pure_map _ _

theorem toPK_encode (a : Rho × Mat) (t : Vec 6 Fq) (T : Vector (Vector Fips204.Rq 5) 6) :
    (Fips204.toPK (PK.of a t).encode T).t1 = high t :=
  (PK.encode_inj (Fips204.encode_toPK (PK.length_encode _) T)).2

theorem approximation_model (pk : Bytes) (T : Vector (Vector Fips204.Rq 5) 6) (z : Vector Fips204.R 5) (c : Fips204.R) :
    (Fips204.toMat T).app (modq (Fips204.toVec z)) - scale c.get (scaleUp (Fips204.toPK pk T).t1) =
      Fips204.toVec (n := 6) (Fips204.approximation Fips204.ml65 T z c (Fips204.pkDecode Fips204.ml65 pk).2) := by
  unfold scaleUp
  rw [Fips204.app_toMat, Fips204.scale_toPK, ← Fips204.toVec_sub]
  rfl

theorem deref_mut_spec {T : Type} (v : alloc.vec.Vec T) :
    Std.lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ x, (back x).val = x.val ⦄ :=
  (WP.spec_ok _).2 ⟨rfl, fun _ => rfl⟩

theorem matrix_unique {m : mldsa.ring.Matrix} {A B : Vector (Vector Fips204.Rq 5) 6} (h : Mldsa.IsMatrix m A)
    (h' : Mldsa.IsMatrix m B) : A = B :=
  Vector.ext fun r hr => (h.2.2.2.2 ⟨r, hr⟩).2.symm.trans (h'.2.2.2.2 ⟨r, hr⟩).2

/-- Assemble of FIPS 204's interface, in the terms of the model. -/
theorem assemble_model {a : Rho × Mat} {t : Vec 6 Fq} {msg : Bytes} {ch : Challenge} {σ : Sig}
    {T : Vector (Vector Fips204.Rq 5) 6}
    (hT : Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (Fips204.pkDecode Fips204.ml65 (PK.of a t).encode).1 = some T)
    (hA : Fips204.toMat T = a.2) (hch : ch = challengeAt (muOf a t msg) ch.1) (h1 : σ.ct = ch.2.1)
    (h2 : ∀ k, σ.h k = true ↔ highBits (a.2.app σ.z - scale ch.2.2 (scaleUp (high t))) k ≠ ch.1 k) :
    Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used (PK.of a t).encode ch.2.1 (polys σ.z) (cells ch.1) =
      if (Finset.univ.filter fun k => ch.2.2 k ≠ 0).card = 49 ∧
        (∀ k, useHint (σ.h k) ((a.2.app σ.z - scale ch.2.2 (scaleUp (high t))) k) = ch.1 k) ∧ Accepts a t msg σ
      then some (sigBytes σ) else none := by
  have ec : ch.2.2 = sampleInBall (H ch.2.1) := by rw [hch]; exact challenge_c _ _
  have et : ch.2.1 = take 48 (H (muOf a t msg ++ w1Encode ch.1)) := (congrArg (·.2.1) hch).trans (challenge_ct _ _)
  have ez : Fips204.centre (polys σ.z) = polys (centred σ.z) := Fips204.flat_ext (by
    rw [Fips204.flat_centre, ← Fips204.toVec_eq, ← Fips204.toVec_eq, toVec_polys, toVec_polys])
  have en : Fips204.norm (polys (centred σ.z)) = size (centred σ.z) := by
    rw [Fips204.norm_eq_size, ← Fips204.toVec_eq, toVec_polys]
  set V := a.2.app σ.z - scale ch.2.2 (scaleUp (high t)) with hV
  have ev : Fips204.approximation Fips204.ml65 T (polys (centred σ.z)) (Vector.ofFn ch.2.2)
      (Fips204.pkDecode Fips204.ml65 (PK.of a t).encode).2 = polys V := by
    have e1 : modq (centred σ.z) = σ.z := by funext i; simp [modq, centred]
    have e2 : (Vector.ofFn ch.2.2).get = ch.2.2 := by funext k; simp [Vector.get_eq_getElem]
    have := approximation_model (PK.of a t).encode T (polys (centred σ.z)) (Vector.ofFn ch.2.2)
    rw [toPK_encode, toVec_polys, hA, e1, e2, ← hV] at this
    rw [this]
    exact (polys_toVec _).symm
  have eh : Fips204.hintFor Fips204.ml65 (cells ch.1) (polys V) = polys σ.h := Vector.ext fun r hr => Vector.ext fun k hk => by
    have u := Fips204.useHint_eq (p := Fips204.ml65) rfl false (V (finProdFinEquiv (⟨r, hr⟩, ⟨k, hk⟩)))
    rw [Fips204.useHint_false] at u
    have := h2 (finProdFinEquiv (⟨r, hr⟩, ⟨k, hk⟩))
    simp only [Fips204.hintFor, cells, polys, Vector.getElem_zipWith, Vector.getElem_ofFn, u]
    rw [Bool.eq_iff_iff, this, decide_eq_true_eq]
    simp only [highBits_form, ne_eq, Nat.cast_inj]
    exact not_congr (ZMod.val_injective 16).eq_iff
  have eu : Vector.zipWith (Vector.zipWith (Fips204.useHint Fips204.ml65)) (polys σ.h) (polys V) = cells ch.1 ↔
      ∀ k, useHint (σ.h k) (V k) = ch.1 k := by
    constructor
    · intro e k
      have := congrArg (fun w : Vector Fips204.R 6 => w[k.divNat][k.modNat]) e
      simp only [cells, polys, Fin.getElem_fin, Vector.getElem_zipWith, Vector.getElem_ofFn,
        Fips204.useHint_eq (p := Fips204.ml65) rfl, Nat.cast_inj, Fin.eta] at this
      rw [show finProdFinEquiv (k.divNat, k.modNat) = k from finProdFinEquiv.apply_symm_apply k] at this
      exact ZMod.val_injective 16 this
    · intro e
      refine Vector.ext fun r hr => Vector.ext fun k hk => ?_
      simp only [cells, polys, Vector.getElem_zipWith, Vector.getElem_ofFn, Fips204.useHint_eq (p := Fips204.ml65) rfl, e]
  have ew : Fips204.weight (polys σ.h) = weight σ.h := by rw [← Fips204.weight_toVec, toVec_polys]
  rw [Fips204.assemble_eq, hT, ball_whole, ← ec, accepts_iff, h1, ← ec, ← hV]
  erw [ez, en]
  have g : Fips204.ml65.gamma1 - Fips204.ml65.beta = 524288 - 196 := rfl
  have o : Fips204.ml65.omega = 55 := rfl
  rw [g, o]
  by_cases w : (Finset.univ.filter fun k => ch.2.2 k ≠ 0).card = 49
  swap
  · simp [w]
  simp only [w, if_true, Option.bind_some, true_and]
  erw [ev, eh, ew]
  by_cases b : ∀ k, useHint (σ.h k) (V k) = ch.1 k
  · have : (fun i => useHint (σ.h i) (V i)) = ch.1 := funext b
    rw [this, ← et, if_neg (not_not.2 (eu.2 b))]
    simp only [b, implies_true, true_and, and_true, sigBytes, h1]
    split_ifs <;> first | rfl | omega
  · rw [if_pos (fun e => b (eu.1 e))]
    simp [b]

@[step] theorem signature_spec (key : online.KeyHeld) (mu ct : Std.Array U8 64#usize) (z : Std.Array Mldsa.Poly 7#usize)
    (w1 : Slice U32) (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (ch : Challenge) (σ : Sig) (hk : IsKey key.pk a t)
    (hmu : bytes mu.val = muOf a t msg) (hch : ch = challengeAt (muOf a t msg) ch.1)
    (hct : bytes ct.val = ch.2.1 ++ List.replicate 16 0) (hw : Below 16 w1.val ch.1) (hz : IsZ z σ.z)
    (h1 : σ.ct = ch.2.1) (h2 : ∀ k, σ.h k = true ↔ highBits (a.2.app σ.z - scale ch.2.2 (scaleUp (high t))) k ≠ ch.1 k) :
    online.signature key mu ct z w1 ⦃ r => Gives r
      (if (Finset.univ.filter fun k => ch.2.2 k ≠ 0).card = 49 ∧
        (∀ k, useHint (σ.h k) ((a.2.app σ.z - scale ch.2.2 (scaleUp (high t))) k) = ch.1 k) ∧ Accepts a t msg σ
      then .ok (some (sigBytes σ)) else .error .Verify) fun y z => y.map (bytes ·.val) = z ⦄ := by
  obtain ⟨hset, hpub, T, hT, hA⟩ := hk
  have lw := hw.length
  have lc : ch.2.1.length = 48 := by rw [hch]; exact take_length _
  unfold online.signature
  step with zeros_spec as ⟨sig, hsig⟩
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  step as ⟨r, hr⟩
  obtain ⟨-, h3⟩ := rows_cells hw (a := r.val) (by simp) hr
  step as ⟨s2, hs2⟩
  step with deref_mut_spec as ⟨s3, back, hs3, hb⟩
  have asm := Mldsa.assemble_total key.pk s s1 s2 s3 hpub
  have ver := fun x => Mldsa.verify_mu_spec key.pk mu x hpub
  obtain ⟨-, ⟨T', hT', hm⟩, -⟩ := hpub
  rw [hset] at asm ver
  have hT'' : Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used
      (Fips204.pkDecode Fips204.ml65 (PK.of a t).encode).1 = some T := by
    revert T'; rw [hset]; intro T' hT' hm
    rw [← matrix_unique hm hT]; exact hT'
  have e : Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used (PK.of a t).encode ((bytes s.val).take 48)
      (Mldsa.vq s1.val 5) (Mldsa.vi s2.val 6) =
      Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used (PK.of a t).encode ch.2.1 (polys σ.z) (cells ch.1) := by
    have e1 : s.val = ct.val := by rw [hs]; simp
    have e2 : s1.val = z.val := by rw [hs1]; simp
    have e3 : s2.val = r.val := by rw [hs2]; simp
    rw [e1, e2, e3, hct, List.take_left' lc, h3, ← polys_toVec (Mldsa.vq z.val 5), hz.2]
  rw [assemble_model hT'' hA hch h1 h2] at e
  step with asm as ⟨b, s4, k1, k2, k3⟩
  erw [e] at k1 k3
  have fits : (Mldsa.par .MlDsa65).lambda / 4 ≤ s.val.length ∧ s3.val.length = (Mldsa.par .MlDsa65).sigLen ∧
      Mldsa.AllRed s1.val (Mldsa.par .MlDsa65).l ∧ (Mldsa.par .MlDsa65).k ≤ s2.val.length := by
    refine ⟨by rw [hs]; simp; decide, by rw [hs3, hsig, sig_len]; rfl, by rw [show s1.val = z.val by rw [hs1]; simp]; exact hz.1, by rw [hs2]; simp; decide⟩
  split
  · rename_i hb'
    have k3 := k3 hb'
    step with ver as ⟨b1, v⟩
    have sound : b1 = true := v.2 (by
      refine Fips204.assembleSound Fips204.ml65 (.inr (.inl rfl)) _ _ _ _ ch.2.1 (polys σ.z) (cells ch.1) _
        (PK.length_encode _) ?_ ?_
      · rw [hmu, w1Encode_cells, real_h _ (by decide)]
        conv_lhs => rw [hch]
        rfl
      · rw [assemble_model hT'' hA hch h1 h2, k3, deref_val, hb])
    rw [if_pos sound]
    split at k3
    · rename_i c
      rw [if_pos c]
      simp only [WP.spec_ok, Gives, Option.map_some]
      rw [k3, hb]
    · cases k3
  · rename_i hb'
    have : ¬ _ := fun c => hb' (k1.2 ⟨fits.1, fits.2.1, fits.2.2.1, fits.2.2.2, by rw [if_pos c]; rfl⟩)
    rw [if_neg this]
    simp [Gives]

end Refine.Nunatak
