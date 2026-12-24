import Refine.Mldsa.Proof.VerifyBase
import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.Encode
import Refine.Mldsa.Proof.Sample
import Refine.Mldsa.Proof.Hash
import Fips204.Main
/-! # Verification and assembly -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

@[step] theorem public_expand_spec (set : params.Set) (pk : Slice U8) :
    verify.PublicKey.expand set pk ⦃ r => (r.isSome ↔ pk.val.length = (par set).pkLen ∧
        (expandA (par set) real used (pkDecode (par set) (bytes pk.val)).1).isSome) ∧
      ∀ key ∈ r, key.set = set ∧ IsPublic key (bytes pk.val) ⦄ := by
  unfold verify.PublicKey.expand
  have k8 := (Verifier.sizes set).1
  step as ⟨n, hn⟩
  split <;> rename_i c
  · have : pk.val.length ≠ (par set).pkLen := by intro h; simp at c; apply c; scalar_tac
    simp [this]
  have hl : pk.val.length = (par set).pkLen := by simp at c; scalar_tac
  step as ⟨p, hp⟩
  step as ⟨s, back, hs, hb⟩
  step as ⟨rho, s1, ht, hdec, same⟩
  have e1 := Verifier.back_val hs hb same.1
  step with Verifier.expand_loop_spec (back s1) p.k hp.k k8 (e1 ▸ ht) as ⟨t2, h1, h2⟩
  step as ⟨s2, back2, hs2, hb2⟩
  step with vector_ntt_spec s2 p.k (by rw [hs2, hp.k]; exact h1) as ⟨s3, h3, h4, h5⟩
  have e3 := Verifier.back_val hs2 hb2 h5.1
  generalize hp.k = ek at h3 h4
  generalize p.k.val = k at h3 h4 ek
  subst ek
  step as ⟨a1, good, _, _, hg, hA⟩
  rw [show bytes rho.val = (pkDecode (par set) (bytes pk.val)).1 by rw [← hdec]] at hg hA
  split <;> rename_i g
  · step as ⟨a2, ha2⟩
    obtain ⟨A, eA⟩ := Option.isSome_iff_exists.1 (hg.1 g)
    refine ⟨by simp [hl, eA], ?_⟩
    rintro _ ⟨⟩
    refine ⟨rfl, by simpa using hl, ⟨A, eA, hA A eA⟩, e3 ▸ h3, ?_, ha2⟩
    show vq (back2 s3).val (par set).k = (modq ((pkDecode (par set) (bytes pk.val)).2.map (·.map (· * 2 ^ d)))).map ntt
    rw [e3, h4, hs2, h2, e1, ← hdec]
  · simp [← hg, g]
/-- An array whose cells clone to themselves clones to itself. -/
theorem Verifier.clone_cells {T : Type} {N : Usize} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (a : Array T N) :
    core.array.CloneArray.clone inst a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => hc x)
  exact e
theorem Verifier.clone_polys {N : Usize} (a : Array Poly N) :
    core.array.CloneArray.clone (core.clone.CloneArray 256#usize core.clone.CloneU32) a = ok a :=
  clone_cells _ (clone_cells _ fun _ => rfl) a
@[step] theorem matrix_clone_spec (m : ring.Matrix) : ring.Matrix.Insts.CoreCloneClone.clone m ⦃ r => r = m ⦄ := by
  unfold ring.Matrix.Insts.CoreCloneClone.clone
  rw [Verifier.clone_cells (core.clone.CloneArray 7#usize _) Verifier.clone_polys]
  simp [core.clone.impls.CloneUsize.clone, lift]
@[step] theorem public_clone_spec (key : verify.PublicKey) : verify.PublicKey.Insts.CoreCloneClone.clone key ⦃ r => r = key ⦄ := by
  unfold verify.PublicKey.Insts.CoreCloneClone.clone params.Set.Insts.CoreCloneClone.clone
  rw [Verifier.clone_polys, array_clone]
  simp only [bind_tc_ok]
  step as ⟨m, hm⟩
  rw [hm]
/-- with_matrix and expand shift t1 by the same loop. -/
theorem Verifier.same_loop : @verify.PublicKey.with_matrix_loop = @verify.PublicKey.expand_loop := rfl
@[step] theorem with_matrix_spec (set : params.Set) (pk : Slice U8) (a : ring.Matrix) (tr : Array U8 64#usize) :
    verify.PublicKey.with_matrix set pk a tr ⦃ r =>
      (r.isSome ↔ pk.val.length = (par set).pkLen ∧ a.k.val = (par set).k ∧ a.l.val = (par set).l) ∧
      ∀ key ∈ r, key.set = set ∧ key.a = a ∧ ∀ A : Vector (Vector Rq (par set).l) (par set).k, IsMatrix a A →
        IsPublicOn key (bytes pk.val) A (bytes tr.val) ⦄ := by
  unfold verify.PublicKey.with_matrix
  rw [Verifier.same_loop]
  have k8 := (Verifier.sizes set).1
  step as ⟨p, hp⟩
  step as ⟨n, hn⟩
  have ek := hp.k
  have el := hp.l
  split <;> rename_i c
  · have : pk.val.length ≠ (par set).pkLen := by intro h; simp at c; apply c; scalar_tac
    simp [this]
  have hl : pk.val.length = (par set).pkLen := by simp at c; scalar_tac
  split <;> rename_i ck
  · have : a.k.val ≠ (par set).k := by intro h; simp at ck; apply ck; scalar_tac
    simp [this]
  have hk : a.k.val = (par set).k := by simp at ck; scalar_tac
  split <;> rename_i cl
  · have : a.l.val ≠ (par set).l := by intro h; simp at cl; apply cl; scalar_tac
    simp [this]
  have hl' : a.l.val = (par set).l := by simp at cl; scalar_tac
  step as ⟨s, back, hs, hb⟩
  step as ⟨rho, s1, ht, hdec, same⟩
  have e1 := Verifier.back_val hs hb same.1
  step with Verifier.expand_loop_spec (back s1) p.k hp.k k8 (e1 ▸ ht) as ⟨t2, h1, h2⟩
  step as ⟨s2, back2, hs2, hb2⟩
  step with vector_ntt_spec s2 p.k (by rw [hs2, hp.k]; exact h1) as ⟨s3, h3, h4, h5⟩
  have e3 := Verifier.back_val hs2 hb2 h5.1
  clear ek
  generalize hp.k = ek at h3 h4
  generalize p.k.val = k at h3 h4 ek
  subst ek
  step as ⟨m, hm⟩
  refine ⟨by simp [hl, hk, hl'], ?_⟩
  rintro _ ⟨⟩
  refine ⟨rfl, hm, fun A hA => ⟨by simpa using hl, hm ▸ hA, e3 ▸ h3, ?_, rfl⟩⟩
  show vq (back2 s3).val (par set).k = (modq ((pkDecode (par set) (bytes pk.val)).2.map (·.map (· * 2 ^ d)))).map ntt
  rw [e3, h4, hs2, h2, e1, ← hdec]
/-- IsPublic is IsPublicOn at the matrix of ExpandA and the hash of pk. -/
theorem Verifier.on_of_public {pk} {key : verify.PublicKey} {A} (hk : IsPublic key pk)
    (hA : expandA (par key.set) real used (pkDecode (par key.set) pk).1 = some A) : IsPublicOn key pk A (real.h pk 64) := by
  obtain ⟨l, ⟨A', hA', hm⟩, ht, et, etr⟩ := hk
  obtain rfl : A' = A := Option.some.inj (hA'.symm.trans hA)
  exact ⟨l, hm, ht, et, etr⟩
theorem isPublic_iff (key : verify.PublicKey) (pk : Bytes) : IsPublic key pk ↔
    ∃ A ∈ expandA (par key.set) real used (pkDecode (par key.set) pk).1, IsPublicOn key pk A (real.h pk 64) := by
  refine ⟨fun hk => ?_, fun ⟨A, hA, l, hm, ht, et, etr⟩ => ⟨l, ⟨A, hA, hm⟩, ht, et, etr⟩⟩
  obtain ⟨A, hA, -⟩ := hk.2.1
  exact ⟨A, hA, Verifier.on_of_public hk hA⟩
/-- Assemble is assembleOn at the values of its samplers. -/
theorem assemble_on {P : Fips204.Params} {X : Xof} {b : Bound} {pk ct : Bytes} {A c} (z : Vector Rq P.l) (w1 : Vector R P.k)
    (hA : expandA P X b (pkDecode P pk).1 = some A) (hc : sampleInBall P X b ct = some c) :
    Fips204.assemble P X b pk ct z w1 = assembleOn P A c pk ct z w1 :=
  Verifier.assemble_some hA hc rfl
/-- assembleOn reads the challenge mod q alone. -/
theorem assembleOn_centre1 {P : Fips204.Params} (A : Vector (Vector Rq P.l) P.k) {c : R} {w : Rq} (h : w = toRq c) (pk ct z w1) :
    assembleOn P A (centre1 w) pk ct z w1 = assembleOn P A c pk ct z w1 := by
  simp only [assembleOn, Verifier.approximation_centre1 A _ h]
/-- The estimate under a key that holds the matrix A. -/
theorem estimate_for_on {pk tr} (key : verify.PublicKey) (A : Vector (Vector Rq (par key.set).l) (par key.set).k) (c : Poly)
    (z w : Slice Poly) (hk : IsPublicOn key pk A tr) (hc : Red c) (hz : AllRed z.val (par key.set).l)
    (hw : (par key.set).k ≤ w.val.length) :
    verify.PublicKey.estimate_for key c z w ⦃ r => AllRed r.val (par key.set).k ∧ SameFrom (par key.set).k r.val w.val ∧
      vq r.val _ = approximation (par key.set) A (Fips204.centre (vq z.val _)) (centre1 (rq c)) (pkDecode (par key.set) pk).2 ⦄ := by
  unfold verify.PublicKey.estimate_for
  obtain ⟨-, hm, ht, et, -⟩ := hk
  obtain ⟨k8, l7, -⟩ := Verifier.sizes key.set
  step as ⟨p, hp⟩
  step as ⟨c1, hc1, ec1⟩
  step with Verifier.copy_loop_spec z _ p.l hp.l l7 hz as ⟨hat, h0, e0⟩
  step as ⟨s, back, hs, hb⟩
  step with vector_ntt_spec s p.l (by rw [hs, hp.l]; exact h0) as ⟨s1, h1, h2, h3⟩
  have e1 := Verifier.back_val hs hb h3.1
  generalize hp.l = el at h1 h2
  generalize p.l.val = l at h1 h2 el
  subst el
  step as ⟨s2, hs2⟩
  have e2 : s2.val = s1.val := by rw [hs2]; simpa using e1
  step with times_ntt_spec key.a _ s2 w hm (e2 ▸ h1) hw as ⟨w1, hw1, ew1, sw1⟩
  step with Verifier.rows_loop_spec key.t1_hat w1 c1 p.k hp.k k8 hw1 ht hc1 as ⟨r, r1, r2, r3⟩
  refine ⟨r1, r2.trans sw1, ?_⟩
  rw [r3, ew1, e2, h2, hs, e0, ec1, et, ← approximation_eq, modq_centre, Verifier.toRq_centre1]
@[step] theorem estimate_for_spec {pk} (key : verify.PublicKey) (A) (c : Poly) (z w : Slice Poly)
    (hk : IsPublic key pk) (hA : expandA (par key.set) real used (pkDecode (par key.set) pk).1 = some A)
    (hc : Red c) (hz : AllRed z.val (par key.set).l) (hw : (par key.set).k ≤ w.val.length) :
    verify.PublicKey.estimate_for key c z w ⦃ r => AllRed r.val (par key.set).k ∧ SameFrom (par key.set).k r.val w.val ∧
      vq r.val _ = approximation (par key.set) A (Fips204.centre (vq z.val _)) (centre1 (rq c)) (pkDecode (par key.set) pk).2 ⦄ :=
  estimate_for_on key A c z w (Verifier.on_of_public hk hA) hc hz hw
@[step] theorem estimate_spec {pk} (key : verify.PublicKey) (A) (ct : Slice U8) (z w : Slice Poly)
    (hk : IsPublic key pk) (hA : expandA (par key.set) real used (pkDecode (par key.set) pk).1 = some A)
    (hl : (par key.set).lambda / 4 ≤ ct.val.length) (hz : AllRed z.val (par key.set).l) (hw : (par key.set).k ≤ w.val.length) :
    verify.PublicKey.estimate key ct z w ⦃ r => AllRed r.val (par key.set).k ∧ SameFrom (par key.set).k r.val w.val ∧
      ∀ c ∈ sampleInBall (par key.set) real used ((bytes ct.val).take ((par key.set).lambda / 4)),
        vq r.val _ = approximation (par key.set) A (Fips204.centre (vq z.val _)) c (pkDecode (par key.set) pk).2 ⦄ := by
  unfold verify.PublicKey.estimate
  step as ⟨a, ha, _, _, ea⟩
  step with estimate_for_spec key A a z w hk hA ha hz hw as ⟨r, h1, h2, h3⟩
  exact ⟨h1, h2, fun c hc => by rw [h3, Verifier.approximation_centre1 A _ (ea c hc)]⟩
/-- The recomputed cells under a key that holds the matrix A. -/
theorem recompute_for_on {pk tr} (key : verify.PublicKey) (A : Vector (Vector Rq (par key.set).l) (par key.set).k) (c : Poly)
    (z : Slice Poly) (h : Slice Hint) (w : Slice Poly) (hk : IsPublicOn key pk A tr) (hc : Red c)
    (hz : AllRed z.val (par key.set).l) (hh : (par key.set).k ≤ h.val.length) (hw : (par key.set).k ≤ w.val.length) :
    verify.PublicKey.recompute_for key c z h w ⦃ r => AllUnder ((q - 1) / (2 * (par key.set).gamma2)) r.val (par key.set).k ∧
      SameFrom (par key.set).k r.val w.val ∧ vi r.val _ = Vector.zipWith (Vector.zipWith (useHint (par key.set))) (v2 h.val _)
        (approximation (par key.set) A (Fips204.centre (vq z.val _)) (centre1 (rq c)) (pkDecode (par key.set) pk).2) ⦄ := by
  unfold verify.PublicKey.recompute_for
  step with estimate_for_on key A c z w hk hc hz hw as ⟨w1, h1, h2, h3⟩
  step as ⟨p, hp⟩
  step with Verifier.recompute_loop_spec key.set h w1 p.k hp.k hh h1 as ⟨r, r1, r2, r3⟩
  exact ⟨r1, r2.trans h2, by rw [r3, h3]⟩
@[step] theorem recompute_for_spec {pk} (key : verify.PublicKey) (A) (c : Poly) (z : Slice Poly) (h : Slice Hint) (w : Slice Poly)
    (hk : IsPublic key pk) (hA : expandA (par key.set) real used (pkDecode (par key.set) pk).1 = some A)
    (hc : Red c) (hz : AllRed z.val (par key.set).l) (hh : (par key.set).k ≤ h.val.length) (hw : (par key.set).k ≤ w.val.length) :
    verify.PublicKey.recompute_for key c z h w ⦃ r => AllUnder ((q - 1) / (2 * (par key.set).gamma2)) r.val (par key.set).k ∧
      SameFrom (par key.set).k r.val w.val ∧ vi r.val _ = Vector.zipWith (Vector.zipWith (useHint (par key.set))) (v2 h.val _)
        (approximation (par key.set) A (Fips204.centre (vq z.val _)) (centre1 (rq c)) (pkDecode (par key.set) pk).2) ⦄ :=
  recompute_for_on key A c z h w (Verifier.on_of_public hk hA) hc hz hh hw
@[step] theorem recompute_spec {pk} (key : verify.PublicKey) (A) (ct : Slice U8) (z : Slice Poly) (h : Slice Hint) (w : Slice Poly)
    (hk : IsPublic key pk) (hA : expandA (par key.set) real used (pkDecode (par key.set) pk).1 = some A)
    (hl : (par key.set).lambda / 4 ≤ ct.val.length) (hz : AllRed z.val (par key.set).l)
    (hh : (par key.set).k ≤ h.val.length) (hw : (par key.set).k ≤ w.val.length) :
    verify.PublicKey.recompute key ct z h w ⦃ r => AllUnder ((q - 1) / (2 * (par key.set).gamma2)) r.val (par key.set).k ∧
      SameFrom (par key.set).k r.val w.val ∧ ∀ c ∈ sampleInBall (par key.set) real used ((bytes ct.val).take ((par key.set).lambda / 4)),
        vi r.val _ = Vector.zipWith (Vector.zipWith (useHint (par key.set))) (v2 h.val _)
          (approximation (par key.set) A (Fips204.centre (vq z.val _)) c (pkDecode (par key.set) pk).2) ⦄ := by
  unfold verify.PublicKey.recompute
  step as ⟨a, ha, _, _, ea⟩
  step with recompute_for_spec key A a z h w hk hA ha hz hh hw as ⟨r, h1, h2, h3⟩
  exact ⟨h1, h2, fun c hc => by rw [h3, Verifier.approximation_centre1 A _ (ea c hc)]⟩
/-- The check on a decoded signature. -/
theorem Verifier.check_spec {pk} (key : verify.PublicKey) (mu : Array U8 64#usize) (sig : Slice U8) (z : Slice Poly)
    (h : Slice Hint) (hk : IsPublic key pk) (hs : sig.val.length = (par key.set).sigLen) (hz : AllRed z.val (par key.set).l)
    (ez : vq z.val _ = modq (sigDecode (par key.set) (bytes sig.val)).2.1) (hh : (par key.set).k ≤ h.val.length)
    (eh : some (v2 h.val _) = (sigDecode (par key.set) (bytes sig.val)).2.2) :
    verify.PublicKey.check key mu sig z h ⦃ r =>
      r = true ↔ verifyMu (par key.set) real used pk (bytes mu.val) (bytes sig.val) = some true ⦄ := by
  obtain ⟨k8, -, h64, hls, -, hbg⟩ := sizes key.set
  obtain ⟨A, hA, -⟩ := hk.2.1
  have ez := (congrArg Fips204.centre ez).trans (centre_decoded _ _)
  rw [verifyMu_iff hk.1 (by simpa using hs) hA eh, ← ez]
  unfold verify.PublicKey.check
  step as ⟨p, hp⟩
  step as ⟨c, whole, hc, _, _, hw, ec⟩
  step as ⟨s, back, hs0, hb⟩
  step with recompute_for_spec key A c z h s hk hA hc hz hh (by rw [hs0]; simpa using k8) as ⟨w1, h1, h2, h3⟩
  step as ⟨s2, hs2⟩
  have e2 : s2.val = w1.val := by rw [hs2]; simpa using back_val hs0 hb h2.1
  step with commitment_hash_spec key.set mu s2 (e2 ▸ h1) as ⟨again, ea⟩
  split <;> rename_i g
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hw.1 g)
    rw [e2, h3, approximation_centre1 A _ (ec x hx)] at ea
    step with vector_norm_spec z p.l (hp.l ▸ hz) as ⟨i, hi⟩
    have g1 := hp.gamma1
    have g2 := hp.beta
    step as ⟨i1, hi1⟩
    generalize hp.l = el at hi
    generalize p.l.val = l at hi el
    subst el
    simp only [hx, Option.mem_def, Option.some.injEq, exists_eq_left', ← hi]
    split <;> rename_i lt
    · have := hp.hash
      step with equal_spec sig again p.hash (by omega) (by omega) as ⟨r, hr⟩
      rw [hr, ea, hp.hash, List.take_left' (h_length _ _), and_iff_right (by scalar_tac)]
    · simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
      intro; scalar_tac
  · have := mt hw.2 g
    simp_all
@[step] theorem verify_mu_spec {pk} (key : verify.PublicKey) (mu : Array U8 64#usize) (sig : Slice U8) (hk : IsPublic key pk) :
    verify.PublicKey.verify_mu key mu sig ⦃ r =>
      (r = true ↔ verifyMu (par key.set) real used pk (bytes mu.val) (bytes sig.val) = some true) ⦄ := by
  unfold verify.PublicKey.verify_mu
  obtain ⟨k8, l7, -⟩ := Verifier.sizes key.set
  step as ⟨s, back, hs, hb⟩
  step as ⟨s1, back1, hs1, hb1⟩
  step with sig_decode_spec key.set sig s s1 (by rw [hs]; simpa using l7) (by rw [hs1]; simpa using k8) as
    ⟨b, z, h, lz, lh, eb, hd⟩
  split <;> rename_i g
  · obtain ⟨h1, h2, h3⟩ := hd g
    step as ⟨s4, hs4⟩
    step as ⟨s5, hs5⟩
    have e4 : s4.val = z.val := by rw [hs4]; simpa using Verifier.back_val hs hb lz
    have e5 : s5.val = h.val := by rw [hs5]; simpa using Verifier.back_val hs1 hb1 lh
    exact Verifier.check_spec key mu sig s4 s5 hk (eb.1 g).1 (e4 ▸ h1) (e4 ▸ h2) (by rw [e5, lh, hs1]; simpa using k8) (e5 ▸ h3)
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun e => g (eb.2 ⟨by simpa using (Verifier.verifyMu_needs e).2.1, (Verifier.verifyMu_needs e).2.2.1⟩)
@[step] theorem public_verify_spec {pk} (key : verify.PublicKey) (ctx M sig : Slice U8) (hk : IsPublic key pk) :
    verify.PublicKey.verify key ctx M sig ⦃ r => (r = true ↔
      Fips204.verify (par key.set) real used pk (bytes M.val) (bytes sig.val) (bytes ctx.val) = some (some true)) ⦄ := by
  unfold verify.PublicKey.verify Fips204.verify verifyInternal
  step as ⟨o, h1, h2⟩
  rw [bytes_length, ← hk.2.2.2.2]
  rcases o with _ | mu
  · rw [if_pos (by simpa using h1)]; simp
  · rw [if_neg (by simpa using h1), ← h2 mu rfl]
    step with verify_mu_spec key mu sig hk as ⟨r, hr⟩
    simp [hr]
/-- reduced says whether the words of the first n polynomials are below q. -/
@[step] theorem reduced_spec (v : Slice Poly) (n : Usize) (h : n.val ≤ v.val.length) :
    verify.reduced v n ⦃ r => r = true ↔ AllRed v.val n.val ⦄ := by
  unfold verify.reduced verify.reduced_loop0
  refine spec_mono (all_loop _ (fun i => Under q v.val[i]!) 0#usize n true (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    simp only [verify.reduced_loop0.body, e, bind_tc_ok]
    step with Verifier.reduced_row_spec v i x (by omega) as ⟨y, hy⟩
    exact ⟨y, rfl, hy⟩
  · intro it it' x e; simp [verify.reduced_loop0.body, e]
  · intro r hr
    rw [hr]
    simp [AllUnder, h]
@[step] theorem assemble_for_spec {pk tr} (key : verify.PublicKey) (A : Vector (Vector Rq (par key.set).l) (par key.set).k)
    (c : Poly) (ct : Slice U8) (z w1 : Slice Poly) (sig : Slice U8) (hk : IsPublicOn key pk A tr) (hc : Red c) :
    verify.PublicKey.assemble_for key c ct z w1 sig ⦃ ok r =>
      let s := assembleOn (par key.set) A (centre1 (rq c)) pk ((bytes ct.val).take ((par key.set).lambda / 4)) (vq z.val _)
        (vi w1.val _)
      (ok = true ↔ (par key.set).lambda / 4 ≤ ct.val.length ∧ sig.val.length = (par key.set).sigLen ∧
        AllRed z.val (par key.set).l ∧ (par key.set).k ≤ w1.val.length ∧ s.isSome) ∧
      (ok = false → r = sig) ∧ (ok = true → s = some (bytes r.val)) ⦄ := by
  unfold verify.PublicKey.assemble_for
  obtain ⟨k8, -, -, -, -, hbg⟩ := Verifier.sizes key.set
  step as ⟨p, hp⟩
  have el := hp.l
  have ek := hp.k
  split <;> rename_i lz
  · have : ¬ AllRed z.val (par key.set).l := fun h => by have := h.1; scalar_tac
    simp [this]
  split <;> rename_i lw
  · have : ¬ (par key.set).k ≤ w1.val.length := by scalar_tac
    simp [this]
  have hw : (par key.set).k ≤ w1.val.length := by scalar_tac
  step with reduced_spec z p.l (by scalar_tac) as ⟨b, hb⟩
  rw [hp.l] at hb
  split <;> rename_i g
  swap
  · have : ¬ AllRed z.val (par key.set).l := by simpa [g] using hb
    simp [this]
  have hz := hb.1 g
  step as ⟨s, back, hs, hb'⟩
  step with estimate_for_on key A c z s hk hc hz (by rw [hs]; simpa using k8) as ⟨v, h1, h2, h3⟩
  have ev := Verifier.back_val hs hb' h2.1
  step with Verifier.assemble_loop_spec key.set w1 (back v) _ true p.k hp.k hw (ev ▸ h1) as ⟨h, hit, e1, e2⟩
  rw [ev] at e1 e2
  simp only [← e1] at e2
  simp only [assembleOn, ← h3, ← e1, ← e2]
  split <;> rename_i g2
  · step with vector_norm_spec z p.l (hp.l ▸ hz) as ⟨i, hi⟩
    have g1 := hp.gamma1
    have g3 := hp.beta
    step as ⟨i1, hi1⟩
    generalize hp.l = el at hi
    generalize p.l.val = l at hi el
    subst el
    split <;> rename_i lt
    · have lt : Fips204.norm (Fips204.centre (vq z.val (par key.set).l)) < (par key.set).gamma1 - (par key.set).beta := by
        scalar_tac
      step as ⟨s2, hs2⟩
      have e3 : s2.val = h.val := by rw [hs2]; simp
      step with sig_encode_spec key.set ct z s2 sig hz (centre_within (par_stock _) lt) (by rw [e3]; simpa using k8) as
        ⟨b, r, r1, r2, r3⟩
      rw [e3] at r1 r3
      refine ⟨by simp [r1, hz, hw, g2, lt]; tauto, r2, fun e => ?_⟩
      rw [if_pos ⟨g2, lt, (r1.1 e).2.2⟩, r3 e]
    · have lt : ¬ Fips204.norm (Fips204.centre (vq z.val (par key.set).l)) < (par key.set).gamma1 - (par key.set).beta := by
        scalar_tac
      simp [lt]
  · simp [g2]
/-- assemble on every input: it says true exactly if the lengths fit, z is reduced, w1 has k rows and Assemble gives a value. -/
theorem assemble_total {pk} (key : verify.PublicKey) (ct : Slice U8) (z w1 : Slice Poly) (sig : Slice U8) (hk : IsPublic key pk) :
    verify.PublicKey.assemble key ct z w1 sig ⦃ ok r =>
      let s := assemble (par key.set) real used pk ((bytes ct.val).take ((par key.set).lambda / 4)) (vq z.val _) (vi w1.val _)
      (ok = true ↔ (par key.set).lambda / 4 ≤ ct.val.length ∧ sig.val.length = (par key.set).sigLen ∧
        AllRed z.val (par key.set).l ∧ (par key.set).k ≤ w1.val.length ∧ s.isSome) ∧
      (ok = false → r = sig) ∧ (ok = true → s = some (bytes r.val)) ⦄ := by
  unfold verify.PublicKey.assemble
  obtain ⟨A, hA, -⟩ := hk.2.1
  step as ⟨p, hp⟩
  have eh := hp.hash
  split <;> rename_i lt
  · have : ¬ (par key.set).lambda / 4 ≤ ct.val.length := by scalar_tac
    simp [this]
  have hl : (par key.set).lambda / 4 ≤ ct.val.length := by scalar_tac
  step as ⟨c, whole, hc, _, _, eg, ec⟩
  split <;> rename_i g
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (eg.1 g)
    refine spec_mono (assemble_for_spec key A c ct z w1 sig (Verifier.on_of_public hk hA) hc) ?_
    rintro ⟨ok, r⟩ h
    simpa only [assemble_on _ _ hA hx, assembleOn_centre1 A (ec x hx)] using h
  · have hx : sampleInBall (par key.set) real used ((bytes ct.val).take ((par key.set).lambda / 4)) = none := by
      simpa [g] using eg
    simp [Verifier.assemble_none hx]
@[step] theorem assemble_spec {pk} (key : verify.PublicKey) (ct : Slice U8) (z w1 : Slice Poly) (sig : Slice U8)
    (hk : IsPublic key pk) (hz : AllRed z.val (par key.set).l) (hw : (par key.set).k ≤ w1.val.length) :
    verify.PublicKey.assemble key ct z w1 sig ⦃ ok r =>
      let s := assemble (par key.set) real used pk ((bytes ct.val).take ((par key.set).lambda / 4)) (vq z.val _) (vi w1.val _)
      (ok = true ↔ (par key.set).lambda / 4 ≤ ct.val.length ∧ sig.val.length = (par key.set).sigLen ∧ s.isSome) ∧
      (ok = false → r = sig) ∧ (ok = true → s = some (bytes r.val)) ⦄ :=
  spec_mono (assemble_total key ct z w1 sig hk) fun _ h => by simpa only [hz, hw, true_and] using h
/-- The verifier on a message in four parts is Algorithm 8. -/
theorem Verifier.parts_spec (set : params.Set) (pk a b c d sig : Slice U8) :
    verify.verify_parts set pk a b c d sig ⦃ r => r = true ↔ verifyInternal (par set) real used (bytes pk.val)
      (bytes a.val ++ bytes b.val ++ bytes c.val ++ bytes d.val) (bytes sig.val) = some true ⦄ := by
  unfold verify.verify_parts verifyInternal
  obtain ⟨k8, l7, -⟩ := sizes set
  step as ⟨s, back, hs, hb⟩
  step as ⟨s1, back1, hs1, hb1⟩
  step with sig_decode_spec set sig s s1 (by rw [hs]; simpa using l7) (by rw [hs1]; simpa using k8) as
    ⟨ok, z, h, lz, lh, eb, hd⟩
  split <;> rename_i g
  · obtain ⟨h1, h2, h3⟩ := hd g
    step as ⟨o, eo, ho⟩
    rcases o with _ | key
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact fun e => absurd (eo.2 ⟨by simpa using (verifyMu_needs e).1, (verifyMu_needs e).2.2.2⟩) (by simp)
    obtain ⟨rfl, hk⟩ := ho key rfl
    step as ⟨x, t⟩
    step as ⟨tr, etr⟩
    step with with_spec x tr t as ⟨x, t⟩
    step with with_spec x a t as ⟨x, t⟩
    step with with_spec x b t as ⟨x, t⟩
    step with with_spec x c t as ⟨x, t⟩
    step with with_spec x d t as ⟨x, t⟩
    step with digest64_spec x t as ⟨mu, em⟩
    step as ⟨s4, hs4⟩
    step as ⟨s5, hs5⟩
    have e4 : s4.val = z.val := by rw [hs4]; simpa using back_val hs hb lz
    have e5 : s5.val = h.val := by rw [hs5]; simpa using back_val hs1 hb1 lh
    rw [read_h, etr, to_slice_val, hk.2.2.2.2] at em
    simp only [List.nil_append, List.append_assoc] at em ⊢
    rw [← em]
    exact check_spec key mu sig s4 s5 hk (eb.1 g).1 (e4 ▸ h1) (e4 ▸ h2) (by rw [e5, lh, hs1]; simpa using k8) (e5 ▸ h3)
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun e => g (eb.2 ⟨by simpa using (verifyMu_needs e).2.1, (verifyMu_needs e).2.2.1⟩)
/-- The two bytes that open a formatted message. -/
theorem Verifier.head_bytes (a : U8) (n : Usize) (h : n.val ≤ 255) :
    bytes [a, UScalar.cast .U8 n] = integerToBytes a.val 1 ++ integerToBytes n.val 1 := by
  have e : (UScalar.cast .U8 n).val = n.val := by simp [UScalar.cast_val_eq]; omega
  simp only [integerToBytes, bytes_cons, bytes_nil, List.range_one, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.cons.injEq, and_true]
  exact ⟨Fin.ext (by simp), Fin.ext (by simp [e]; omega)⟩
@[step] theorem verify_spec (set : params.Set) (pk ctx M sig : Slice U8) :
    verify.verify set pk ctx M sig ⦃ r => (r = true ↔
      Fips204.verify (par set) real used (bytes pk.val) (bytes M.val) (bytes sig.val) (bytes ctx.val) = some (some true)) ⦄ := by
  unfold verify.verify Fips204.verify
  by_cases c : ctx.val.length ≤ 255
  · have e := Verifier.head_bytes 0#u8 ctx.len c
    simp only [lift, bind_tc_ok, bytes_length, if_neg (not_lt.2 c), if_pos (show ctx.len ≤ 255#usize by scalar_tac)]
    refine spec_mono (Verifier.parts_spec set pk _ ctx _ M sig) fun r hr => ?_
    simp only [Slice.len_val, Slice.length, UScalar.ofNatCore_val_eq] at e
    rw [hr, ← e]
    simp [Array.make, Std.Array.empty]
  · simp [show ¬ ctx.len ≤ 255#usize by scalar_tac, not_le.1 c]
@[step] theorem verify_hashed_spec (set : params.Set) (pk ctx : Slice U8) (oid : Array U8 11#usize) (M sig : Slice U8) :
    verify.verify_hashed set pk ctx oid M sig ⦃ r => (r = true ↔ hashVerify (par set) real used (bytes pk.val) (bytes sig.val)
      (bytes ctx.val) (bytes oid.val) (bytes M.val) = some (some true)) ⦄ := by
  unfold verify.verify_hashed hashVerify
  by_cases c : ctx.val.length ≤ 255
  · have e := Verifier.head_bytes 1#u8 ctx.len c
    simp only [lift, bind_tc_ok, bytes_length, if_neg (not_lt.2 c), if_pos (show ctx.len ≤ 255#usize by scalar_tac)]
    refine spec_mono (Verifier.parts_spec set pk _ ctx _ M sig) fun r hr => ?_
    simp only [Slice.len_val, Slice.length, UScalar.ofNatCore_val_eq] at e
    rw [hr, ← e]
    simp [Array.make]
  · simp [show ¬ ctx.len ≤ 255#usize by scalar_tac, not_le.1 c]
@[step] theorem verify_internal_spec (set : params.Set) (pk M sig : Slice U8) :
    verify.verify_internal set pk M sig ⦃ r => (r = true ↔
      verifyInternal (par set) real used (bytes pk.val) (bytes M.val) (bytes sig.val) = some true) ⦄ := by
  unfold verify.verify_internal
  simp only [lift, bind_tc_ok]
  simpa [Std.Array.empty] using Verifier.parts_spec set pk (Std.Array.empty U8).to_slice (Std.Array.empty U8).to_slice
    (Std.Array.empty U8).to_slice M sig

end Refine.Mldsa
