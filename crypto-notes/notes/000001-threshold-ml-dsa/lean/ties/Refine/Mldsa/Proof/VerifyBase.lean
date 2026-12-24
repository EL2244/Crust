import Refine.Mldsa.Proof.Basic
import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.Round
import Fips204.Proof.Interface
/-! # Verification and assembly: closed forms of the standard, and the loops of the code -/
namespace Refine.Mldsa.Verifier
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Rust

/-! ## The standard -/

theorem sizes (set : params.Set) : (par set).k ≤ 8 ∧ (par set).l ≤ 7 ∧ (par set).lambda / 4 ≤ 64 ∧
    (par set).lambda / 4 ≤ (par set).sigLen ∧ (par set).gamma1 ≤ 2 ^ 19 ∧ (par set).beta ≤ (par set).gamma1 := by
  cases set <;> decide
theorem toRq_centre1 (w : Rq) : toRq (centre1 w) = w :=
  Vector.ext fun j hj => by simp only [toRq, centre1, Vector.getElem_map, cast_modpm]
/-- The estimate reads the challenge mod q alone. -/
theorem approximation_centre1 {P : Fips204.Params} (A : Vector (Vector Rq P.l) P.k) (z : Vector R P.l) {c : R} {w : Rq}
    (h : w = toRq c) (t1 : Vector R P.k) : approximation P A z (centre1 w) t1 = approximation P A z c t1 := by
  simp only [approximation, toRq_centre1, h]
/-- A decoded response is its own centred residue. -/
theorem centre_decoded (set : params.Set) (sig : Bytes) :
    Fips204.centre (modq (sigDecode (par set) sig).2.1) = (sigDecode (par set) sig).2.1 :=
  centre_modq _ fun i j => by
    have := sigDecode_z_within (par_stock set) sig i j
    have := (sizes set).2.2.2.2.1
    constructor <;> omega

variable {P : Fips204.Params} {X : Xof} {b : Bound} {pk mu sig ct : Bytes} {A : Vector (Vector Rq P.l) P.k}

/-- What each accepted input has. -/
theorem verifyMu_needs (e : verifyMu P X b pk mu sig = some true) : pk.length = P.pkLen ∧ sig.length = P.sigLen ∧
    (sigDecode P sig).2.2.isSome ∧ (expandA P X b (pkDecode P pk).1).isSome := by
  rw [verifyMu_eq] at e
  split at e
  · cases e
  rename_i l; push Not at l
  cases hH : (sigDecode P sig).2.2 with
  | none => rw [hH] at e; cases e
  | some H =>
    rw [hH] at e
    obtain ⟨A, hA, -⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨l.1, l.2, rfl, by rw [hA]; rfl⟩
/-- The last lines of Algorithm 8. -/
theorem verifyMu_iff {H} (hp : pk.length = P.pkLen) (hs : sig.length = P.sigLen)
    (hA : expandA P X b (pkDecode P pk).1 = some A) (hH : some H = (sigDecode P sig).2.2) :
    verifyMu P X b pk mu sig = some true ↔ ∃ c ∈ sampleInBall P X b (sig.take (P.lambda / 4)),
      Fips204.norm (sigDecode P sig).2.1 < P.gamma1 - P.beta ∧ sig.take (P.lambda / 4) = X.h (mu ++ w1Encode P
        (Vector.zipWith (Vector.zipWith (useHint P)) H (approximation P A (sigDecode P sig).2.1 c (pkDecode P pk).2)))
          (P.lambda / 4) := by
  have e : (sigDecode P sig).1 = sig.take (P.lambda / 4) := by rewrite [Fips204.sigDecode_fun]; rfl
  rw [verifyMu_eq, if_neg (by simp [hp, hs]), ← hH, Option.elim_some, hA, Option.bind_some, e, Option.bind_eq_some_iff]
  simp
theorem assemble_none {z w1} (h : sampleInBall P X b ct = none) : assemble P X b pk ct z w1 = none := by
  rw [assemble_eq, h]
  split
  · rfl
  · cases expandA P X b (pkDecode P pk).1 <;> rfl
theorem assemble_some {z w1 c v} (hA : expandA P X b (pkDecode P pk).1 = some A) (hc : sampleInBall P X b ct = some c)
    (hv : v = approximation P A (Fips204.centre z) c (pkDecode P pk).2) : assemble P X b pk ct z w1 =
      if Vector.zipWith (Vector.zipWith (useHint P)) (hintFor P w1 v) v = w1 ∧
        Fips204.norm (Fips204.centre z) < P.gamma1 - P.beta ∧ weight (hintFor P w1 v) ≤ P.omega
      then some (sigEncode P ct (Fips204.centre z) (hintFor P w1 v)) else none := by
  subst hv
  rw [assemble_eq, hA, hc]
  simp only [Option.bind_some]
  split_ifs <;> first | rfl | omega | (simp_all <;> omega)

/-! ## Arrays and slices -/

/-- An array after a call on its slice that keeps the length. -/
theorem back_val {T : Type} {N : Usize} {a : Std.Array T N} {back} {s t : Slice T} (hs : s.val = a.val)
    (hb : back = a.from_slice) (h : t.val.length = s.val.length) : (back t).val = t.val := by
  rw [hb]; exact Array.from_slice_val _ _ (by rw [h, hs]; exact a.property)
theorem slice_read {T : Type} [Inhabited T] (w : Slice T) (i : Usize) (h : i.val < w.val.length) :
    w.index_usize i ⦃ x => x = w.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem set_set {T : Type} (x : Slice T) (i : Usize) (a b : T) : (x.set i a).set i b = x.set i b := by
  simp [Slice.set, Slice.setAtNat]
/-- A loop on 0..n that writes place i of a slice at turn i, from the first value of that place. -/
theorem slice_loop {T : Type} [Inhabited T] (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T)))
    (Q : ℕ → T → Prop) (n : Usize) (s : Slice T) (hn : n.val ≤ s.val.length)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < n.val → nextOf it = ok (some i, it') →
      i.val < x.val.length → x.val[i.val]! = s.val[i.val]! → body (it, x) ⦃ r => ∃ v, Q i.val v ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => (∀ j < n.val, Q j r.val[j]!) ∧ SameFrom n.val r.val s.val ⦄ := by
  refine index_loop body (fun k x => x.val.length = s.val.length ∧ (∀ j < k, Q j x.val[j]!) ∧
    ∀ j, k ≤ j → x.val[j]! = s.val[j]!) _ 0#usize n s (by simp) ⟨rfl, fun j h => by simp at h, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    have hl : i.val < x.val.length := by omega
    refine spec_mono (hs i it it' x hi e hl (h2 _ le_rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simp only [Slice.set_val_eq, List.length_set, h0], fun j hj => ?_, fun j hj => ?_⟩
    · by_cases c : j = i.val
      · subst c; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hv
      · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using h1 j (by omega)
    · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show i.val ≠ j by omega)] using h2 j (by omega)
  · rintro it it' x e ⟨h0, h1, h2⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h1, sameFrom_of h0 fun j hj _ => h2 j hj⟩

/-! ## The loops -/

theorem shift_up_spec (t : Poly) (h : Under 1024 t) :
    verify.shift_up t ⦃ r => Red r ∧ rq r = toRq ((ri t).map (· * 2 ^ d)) ⦄ := by
  unfold verify.shift_up verify.shift_up_loop
  refine spec_mono (fill_loop _ (fun j v => v.val = t.val[j]!.val * 8192) 0#usize 256#usize t (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ rest
    simp only [verify.shift_up_loop.body, e, bind_tc_ok]
    step with read_spec x i hi as ⟨u, hu⟩
    rw [rest i.val (.inr le_rfl)] at hu
    have : u.val < 1024 := hu ▸ h _ hi
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    exact ⟨v, by rw [hv, hu], by rw [hw]⟩
  · intro it it' x e; simp [verify.shift_up_loop.body, e]
  · rintro r ⟨h1, -⟩
    have e : ∀ j < 256, r.val[j]!.val = t.val[j]!.val * 8192 := fun j hj => h1 j (by simp) hj
    refine ⟨fun j hj => by have := h j hj; rw [e j hj]; simp only [q]; omega, Vector.ext fun j hj => ?_⟩
    simp only [rq, ri, toRq, Vector.getElem_ofFn, Vector.getElem_map, e j hj, d]
    push_cast; ring

theorem expand_loop_spec (t : Std.Array Poly 8#usize) (n : Usize) {k : ℕ} (e : n.val = k) (hn : k ≤ 8)
    (h : AllUnder 1024 t.val k) : verify.PublicKey.expand_loop ⟨0#usize, n⟩ t ⦃ r =>
      AllRed r.val k ∧ vq r.val k = modq ((vi t.val k).map (·.map (· * 2 ^ d))) ⦄ := by
  subst e
  unfold verify.PublicKey.expand_loop
  refine spec_mono (fill_loop _ (fun j v => Red v ∧ rq v = toRq ((ri t.val[j]!).map (· * 2 ^ d))) 0#usize n t
    (by simp) (by simpa using hn) ?_ ?_) ?_
  · intro i it it' x _ hi e _ rest
    simp only [verify.PublicKey.expand_loop.body, e, bind_tc_ok]
    have hl : i.val < 8 := by omega
    step as ⟨a, back, ha, hb⟩
    have ha' : a = t.val[i.val]! := by rw [← rest i.val (.inr le_rfl), ha, getElem!_pos]
    step with shift_up_spec a (ha' ▸ h.2 _ hi) as ⟨a1, h1, h2⟩
    exact ⟨a1, h1, by rw [h2, ha'], by simp [hb]⟩
  · intro it it' x e; simp [verify.PublicKey.expand_loop.body, e]
  · rintro r ⟨h1, -⟩
    refine ⟨⟨by simpa using hn, fun j hj => (h1 j (by simp) hj).1⟩, vq_ext fun j hj => ?_⟩
    simp only [(h1 j (by simp) hj).2, modq, vi, Vector.getElem_map, Vector.getElem_ofFn]

theorem copy_loop_spec (z : Slice Poly) (hat : Std.Array Poly 7#usize) (n : Usize) {l : ℕ} (e : n.val = l) (hn : l ≤ 7)
    (hz : AllRed z.val l) : verify.PublicKey.estimate_for_loop0 ⟨0#usize, n⟩ z hat ⦃ r =>
      AllRed r.val l ∧ vq r.val l = vq z.val l ⦄ := by
  subst e
  unfold verify.PublicKey.estimate_for_loop0
  refine spec_mono (fill_loop _ (fun j v => v = z.val[j]!) 0#usize n hat (by simp) (by simpa using hn) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    simp only [verify.PublicKey.estimate_for_loop0.body, e, bind_tc_ok]
    step with slice_read z i (by have := hz.1; omega) as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    rw [ha1, ha]
  · intro it it' x e; simp [verify.PublicKey.estimate_for_loop0.body, e]
  · rintro r ⟨h1, -⟩
    exact ⟨⟨by simpa using hn, fun j hj => h1 j (by simp) hj ▸ hz.2 j hj⟩,
      vq_ext fun j hj => by rw [h1 j (by simp) hj, vq_getElem]⟩

theorem rows_loop_spec (t : Std.Array Poly 8#usize) (w : Slice Poly) (c : Poly) (n : Usize) {k : ℕ} (e : n.val = k) (hn : k ≤ 8)
    (hw : AllRed w.val k) (ht : AllRed t.val k) (hc : Red c) :
    verify.PublicKey.estimate_for_loop1 ⟨0#usize, n⟩ t w c ⦃ r => AllRed r.val k ∧ SameFrom k r.val w.val ∧
      vq r.val k = (Fips204.sub (vq w.val k) (scalarVectorNTT (rq c) (vq t.val k))).map intt ⦄ := by
  subst e
  unfold verify.PublicKey.estimate_for_loop1
  refine spec_mono (slice_loop _ (fun j v => Red v ∧
    rq v = intt (Vector.zipWith (· - ·) (rq w.val[j]!) (multiplyNTT (rq c) (rq t.val[j]!)))) n w hw.1 ?_ ?_) ?_
  · intro i it it' x hi e hl hx
    simp only [verify.PublicKey.estimate_for_loop1.body, e, bind_tc_ok]
    step as ⟨a1, back, ha1, hb⟩
    have ha1' : a1 = w.val[i.val]! := by rw [← hx, ha1, getElem!_pos]
    step with read_spec t i (by simp; omega) as ⟨a2, ha2⟩
    step with sub_product_spec a1 c a2 (ha1' ▸ hw.2 _ hi) hc (ha2 ▸ ht.2 _ hi) as ⟨a3, h3, e3⟩
    subst hb
    step as ⟨a4, back1, ha4, hb1⟩
    obtain rfl : a4 = a3 := by rw [ha4]; simp
    step as ⟨a5, h5, e5⟩
    exact ⟨a5, h5, by rw [e5, e3, ha1', ha2], by rw [hb1, set_set]⟩
  · intro it it' x e; simp [verify.PublicKey.estimate_for_loop1.body, e]
  · rintro r ⟨h1, h2⟩
    refine ⟨⟨h2.1 ▸ hw.1, fun j hj => (h1 j hj).1⟩, h2, vq_ext fun j hj => ?_⟩
    simp only [(h1 j hj).2, Fips204.sub, scalarVectorNTT, Vector.getElem_map, Vector.getElem_zipWith, vq_getElem]

theorem recompute_loop_spec (set : params.Set) (h : Slice Hint) (w : Slice Poly) (n : Usize) {k : ℕ} (e : n.val = k)
    (hh : k ≤ h.val.length) (hw : AllRed w.val k) :
    verify.PublicKey.recompute_for_loop ⟨0#usize, n⟩ set h w ⦃ r => AllUnder ((q - 1) / (2 * (par set).gamma2)) r.val k ∧
      SameFrom k r.val w.val ∧ vi r.val k = Vector.zipWith (Vector.zipWith (useHint (par set))) (v2 h.val k) (vq w.val k) ⦄ := by
  subst e
  unfold verify.PublicKey.recompute_for_loop
  refine spec_mono (slice_loop _ (fun j v => Under ((q - 1) / (2 * (par set).gamma2)) v ∧
    ri v = Vector.zipWith (useHint (par set)) (r2 h.val[j]!) (rq w.val[j]!)) n w hw.1 ?_ ?_) ?_
  · intro i it it' x hi e hl hx
    simp only [verify.PublicKey.recompute_for_loop.body, e, bind_tc_ok]
    step with slice_read h i (by omega) as ⟨a, ha⟩
    step with slice_read x i hl as ⟨a1, ha1⟩
    rw [hx] at ha1
    step with use_hints_spec set a a1 (ha1 ▸ hw.2 _ hi) as ⟨a2, h2, e2⟩
    step as ⟨s1, hs1⟩
    exact ⟨a2, h2, by rw [e2, ha, ha1], by rw [hs1]⟩
  · intro it it' x e; simp [verify.PublicKey.recompute_for_loop.body, e]
  · rintro r ⟨h1, h2⟩
    refine ⟨⟨h2.1 ▸ hw.1, fun j hj => (h1 j hj).1⟩, h2, Vector.ext fun j hj => ?_⟩
    simp only [vi, v2, vq, Vector.getElem_ofFn, Vector.getElem_zipWith, (h1 j hj).2]

theorem take_bytes_eq {a b : List U8} {n : ℕ} (ha : n ≤ a.length) (hb : n ≤ b.length) :
    (bytes a).take n = (bytes b).take n ↔ ∀ j < n, a[j]! = b[j]! := by
  rw [← bytes_take, ← bytes_take, bytes_inj]
  refine ⟨fun h j hj => ?_, fun h => List.ext_getElem (by simp; omega) fun j h1 h2 => ?_⟩
  · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_take, hj] using congrArg (·[j]!) h
  · simp only [List.length_take] at h1
    simpa [getElem!_pos a j (by omega), getElem!_pos b j (by omega)] using h j (by omega)

theorem equal_spec (a : Slice U8) (b : Std.Array U8 64#usize) (n : Usize) (ha : n.val ≤ a.val.length) (hb : n.val ≤ 64) :
    verify.equal a b n ⦃ r => r = true ↔ (bytes a.val).take n.val = (bytes b.val).take n.val ⦄ := by
  unfold verify.equal verify.equal_loop
  refine spec_mono (all_loop _ (fun i => a.val[i]! = b.val[i]!) 0#usize n true (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    simp only [verify.equal_loop.body, e, bind_tc_ok]
    step with slice_read a i (by omega) as ⟨u, hu⟩
    step with read_spec b i (by simp; omega) as ⟨v, hv⟩
    split <;> rename_i c <;> simp only [bne_iff_ne, ne_eq, Decidable.not_not] at c <;> simp [← hu, ← hv, c]
  · intro it it' x e; simp [verify.equal_loop.body, e]
  · intro r h
    rw [h, take_bytes_eq ha (by simp; omega)]
    simp

theorem equal_poly_spec (a b : Poly) : verify.equal_poly a b ⦃ r => r = true ↔ ri a = ri b ⦄ := by
  unfold verify.equal_poly verify.equal_poly_loop
  refine spec_mono (all_loop _ (fun i => a.val[i]! = b.val[i]!) 0#usize 256#usize true (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    simp only [verify.equal_poly_loop.body, e, bind_tc_ok]
    step with read_spec a i hi as ⟨u, hu⟩
    step with read_spec b i hi as ⟨v, hv⟩
    split <;> rename_i c <;> simp only [bne_iff_ne, ne_eq, Decidable.not_not] at c <;> simp [← hu, ← hv, c]
  · intro it it' x e; simp [verify.equal_poly_loop.body, e]
  · intro r h
    rw [h]
    refine ⟨fun e => ri_ext fun j hj => by rw [e.2 j (by simp) hj, ri_getElem], fun e => ⟨rfl, fun j _ hj => ?_⟩⟩
    have hj : j < 256 := hj
    have : (ri a)[j] = (ri b)[j] := by rw [e]
    rw [ri_getElem, ri_getElem, Nat.cast_inj] at this
    exact UScalar.eq_of_val_eq this

theorem assemble_loop_spec (set : params.Set) (w1 : Slice Poly) (w : Std.Array Poly 8#usize) (h : Std.Array Hint 8#usize)
    (b : Bool) (n : Usize) (e : n.val = (par set).k) (h1 : (par set).k ≤ w1.val.length) (hw : AllRed w.val (par set).k) :
    verify.PublicKey.assemble_for_loop ⟨0#usize, n⟩ set w1 w h b ⦃ h' b' =>
      v2 h'.val _ = hintFor (par set) (vi w1.val _) (vq w.val _) ∧ (b' = true ↔ b = true ∧
        Vector.zipWith (Vector.zipWith (useHint (par set))) (hintFor (par set) (vi w1.val _) (vq w.val _)) (vq w.val _) =
          vi w1.val _) ⦄ := by
  have k8 := (sizes set).1
  let row (j : ℕ) : R2 := Vector.zipWith (fun a r => highBits (par set) r ≠ a) (ri w1.val[j]!) (rq w.val[j]!)
  unfold verify.PublicKey.assemble_for_loop
  refine index_loop _ (fun k (x : Std.Array Hint 8#usize × Bool) => (∀ j < k, r2 x.1.val[j]! = row j) ∧ (x.2 = true ↔ b = true ∧
    ∀ j < k, Vector.zipWith (useHint (par set)) (row j) (rq w.val[j]!) = ri w1.val[j]!)) _ 0#usize n (h, b) (by simp)
    (by simp) ?_ ?_
  · rintro i it it' ⟨x, b1⟩ hi en ⟨h2, h3⟩
    have i8 : i.val < (8#usize).val := by simp; omega
    have hr := hw.2 i.val (by omega)
    simp only [verify.PublicKey.assemble_for_loop.body, en, bind_tc_ok]
    step with read_spec w i i8 as ⟨a, ha⟩
    step with high_bits_spec set a (ha ▸ hr) as ⟨a1, _, e1⟩
    step with slice_read w1 i (by omega) as ⟨a2, ha2⟩
    step as ⟨a3, e3⟩
    step as ⟨x1, ex⟩
    step with read_spec x1 i i8 as ⟨a4, ha4⟩
    step with read_spec w i i8 as ⟨a5, ha5⟩
    step with use_hints_spec set a4 a5 (ha5 ▸ hr) as ⟨a6, _, e6⟩
    step with slice_read w1 i (by omega) as ⟨a7, ha7⟩
    step with equal_poly_spec as ⟨c, hc⟩
    have er : r2 a3 = row i.val := by
      rw [e3, e1, ha, ha2]
      exact Vector.ext fun j hj => by simp only [row, Vector.getElem_zipWith, Vector.getElem_map]
    rw [ex, set_get x i a3 _ i8, if_pos rfl] at ha4
    rw [e6, ha4, er, ha5, ha7] at hc
    have rows : ∀ j < i.val + 1, r2 x1.val[j]! = row j := fun j hj => by
      rw [ex, set_get x i a3 _ i8]
      split
      · rename_i c; rw [c, er]
      · exact h2 j (by omega)
    have next (b2 : Bool) (h : b2 = true ↔ b1 = true ∧ c = true) : b2 = true ↔ b = true ∧
        ∀ j < i.val + 1, Vector.zipWith (useHint (par set)) (row j) (rq w.val[j]!) = ri w1.val[j]! := by
      rw [Nat.forall_lt_succ_right, h, ← hc, ← and_assoc, ← h3]
    split <;> rename_i g <;> simp only [spec_ok]
    · exact ⟨(x1, b1), rfl, rows, next b1 (by simp [g])⟩
    · exact ⟨(x1, false), rfl, rows, next false (by simp [g])⟩
  · rintro it it' ⟨x, b1⟩ en ⟨h2, h3⟩
    simp only [verify.PublicKey.assemble_for_loop.body, en, bind_tc_ok]
    rw [e] at h2 h3
    have rows (j : ℕ) (hj : j < (par set).k) : (hintFor (par set) (vi w1.val _) (vq w.val _))[j] = row j := by
      simp only [hintFor, vi, vq, row, Vector.getElem_zipWith, Vector.getElem_ofFn]
    refine (spec_ok _).2 ⟨_, rfl, Vector.ext fun j hj => ?_, h3.trans (and_congr_right fun _ => ?_)⟩
    · rw [rows j hj, ← h2 j hj, v2, Vector.getElem_ofFn]
    · rw [Vector.ext_iff]
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      rw [Vector.getElem_zipWith, rows j hj, vq_getElem, vi, Vector.getElem_ofFn]

/-- The loop of reduced over the words of place i. -/
theorem reduced_row_spec (v : Slice Poly) (i : Usize) (b : Bool) (hi : i.val < v.val.length) :
    verify.reduced_loop0_loop0 ⟨0#usize, 256#usize⟩ v b i ⦃ r => r = true ↔ b = true ∧ Under q v.val[i.val]! ⦄ := by
  unfold verify.reduced_loop0_loop0
  refine spec_mono (all_loop _ (fun j => (v.val[i.val]!.val[j]!).val < q) 0#usize 256#usize b (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e
    simp only [verify.reduced_loop0_loop0.body, e, bind_tc_ok]
    step with slice_read v i hi as ⟨a, ha⟩
    step with read_spec a j hj as ⟨u, hu⟩
    have hq := Q_val
    subst ha hu
    split <;> rename_i c <;> simp only [spec_ok]
    · exact ⟨false, rfl, by simp only [Bool.false_eq_true, false_iff, not_and]; intro; simp only [q]; scalar_tac⟩
    · exact ⟨x, rfl, by simp only [iff_self_and]; intro; simp only [q]; scalar_tac⟩
  · intro it it' x e; simp [verify.reduced_loop0_loop0.body, e]
  · intro r hr
    rw [hr]
    simp [Under]

end Refine.Mldsa.Verifier
