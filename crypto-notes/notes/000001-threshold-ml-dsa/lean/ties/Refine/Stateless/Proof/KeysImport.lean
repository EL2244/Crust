import Refine.Stateless.Proof.KeysDeal
import Refine.Stateless.Proof.SignRing
import Refine.Mldsa.Proof.Exact
/-! # The import of a stock key -/
noncomputable section
namespace Refine.Stateless.Stored
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nunatak_stateless _root_.Stateless
open _root_.Stateless.Sessions
open Refine.Nunatak (IsKey slice_read vec_read vec_write at_array set_at below_iff ints_iff vec_fill vec_zeroize_spec
  array_zeroize_spec flat_vq val_of_cast q_val)

/-- The rows of a hold the vector x. -/
def Rows {n : ℕ} (a : List Mldsa.Poly) (x : Vec n Fq) : Prop :=
  ∀ i : Fin (n * 256), ((a[i.val / 256]!).val[i.val % 256]!).val = (x i).val
theorem rows_of {n : ℕ} {a : List Mldsa.Poly} (h : Mldsa.AllRed a n) : Rows a (Fips204.flat (Mldsa.vq a n)) := fun i => by
  have := i.isLt
  rw [flat_vq, ZMod.val_cast_of_lt (h.2 _ (by omega) _ (by omega))]
theorem Rows.red {n : ℕ} {a : List Mldsa.Poly} {x : Vec n Fq} (h : Rows a x) (l : n ≤ a.length) :
    Mldsa.AllRed a n ∧ Fips204.flat (Mldsa.vq a n) = x := by
  refine ⟨⟨l, fun r hr j hj => ?_⟩, funext fun i => by rw [flat_vq, h i, ZMod.natCast_zmod_val]⟩
  have := h ⟨256 * r + j, by omega⟩
  rw [show (256 * r + j) / 256 = r by omega, show (256 * r + j) % 256 = j by omega] at this
  rw [this]; exact ZMod.val_lt _
theorem whole_spec (x : mldsa.encode.SecretParts) {s : KeyPiece} (h1 : Rows x.s1.val s.1) (h2 : Rows x.s2.val s.2) :
    keys.whole x ⦃ v => IsPiece v.val s ⦄ := by
  have hn := nonce_len; have hc := commit_len
  unfold keys.whole keys.whole_loop0 keys.whole_loop1
  step as ⟨n, en⟩
  step as ⟨z, ez⟩
  have lz : z.val.length = 2816 := by rw [ez, List.length_replicate, en]
  refine spec_bind (vec_fill _ id (x, ·) (fun i w => w = (x.s1.val[i / 256]!).val[i % 256]!) _ _ z (by simp) (by omega)
    (fun i it it' v _ hi e l _ => ?_) fun it it' v e => by simp [keys.whole_loop0.body, e]) ?_
  · simp only [id, keys.whole_loop0.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    step as ⟨j, ej⟩
    step with at_array as ⟨a, ea⟩
    step with at_array as ⟨w, ew⟩
    step with vec_write v i (by omega) as ⟨_, back, _, eb⟩
    exact ⟨w, _, by rw [ew, ea, ep, ej], eb w, rfl⟩
  rintro _ ⟨y, rfl, ly, hy, -⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => v.val.length = 2816 ∧ (∀ i < 1280, v.val[i]! = y.val[i]!) ∧
    ∀ i < k, v.val[1280 + i]! = (x.s2.val[i / 256]!).val[i % 256]!) _ _ _ _ (by simp) ⟨ly.trans lz, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨l, a1, a2⟩
    simp only [keys.whole_loop1.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    step as ⟨j, ej⟩
    step with at_array as ⟨a, ea⟩
    step with at_array as ⟨w, ew⟩
    step as ⟨m, em⟩
    step with vec_write v m (by omega) as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, by rw [eb, List.length_set, l], fun k hk => ?_, fun k hk => ?_⟩ <;> rw [eb, set_at _ _ _ _ (by omega)]
    · rw [if_neg (by omega), a1 k hk]
    · split_ifs with c
      · rw [ew, ea, ep, ej, show k = i.val by omega]
      · exact a2 k (by omega)
  · rintro it it' v e ⟨l, a1, a2⟩
    simp only [keys.whole_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, isPiece_iff.2 ⟨l, fun i => ?_, fun i => ?_⟩⟩ <;> have := i.isLt
    · rw [a1 _ (by omega), hy _ (by simp) (by omega), h1]
    · rw [a2 _ (by omega), h2]
theorem short_iff {x y : ℕ} (hx : x < q) (hy : y < q) (e : (y : Fq) = x + (4 : ℕ)) :
    y < 9 ↔ ((x : Fq).valMinAbs).natAbs ≤ 4 := by
  have e' : y = (x + 4) % q := by
    rw [val_of_cast hy e, ← Nat.cast_add, ZMod.val_natCast]
  rw [ZMod.valMinAbs_def_pos, ZMod.val_cast_of_lt hx, e', q_val] at *
  split <;> omega
theorem long_spec (s : Slice U32) (h : ∀ i < s.val.length, (s.val[i]!).val < q) :
    keys.long s ⦃ r => r.val = 0 ↔ ∀ i < s.val.length, (((s.val[i]!).val : Fq).valMinAbs).natAbs ≤ 4 ⦄ := by
  unfold keys.long keys.long_loop
  refine index_loop _ (fun k (o : U32) => o.val = 0 ↔ ∀ i < k, (((s.val[i]!).val : Fq).valMinAbs).natAbs ≤ 4) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e hI
    have hi : i.val < s.val.length := by simpa using hi
    simp only [keys.long_loop.body, e, bind_tc_ok]
    step with slice_read as ⟨x, ex⟩
    step with Mldsa.add_spec x 4#u32 (ex ▸ h _ hi) (by simp [Fips204.q]) as ⟨y, b, ey⟩
    have b' : y.val < 8380417 := b
    step as ⟨z, ez⟩
    step as ⟨w, ew⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [eo, UScalar.val_or, Nat.or_eq_zero_iff, hI, Nat.forall_lt_succ_right, ← ex, ← short_iff (ex ▸ h _ hi) b ey, ew, ez,
      Nat.shiftRight_eq_div_pow]
    exact and_congr_right fun _ => by omega
  · rintro it it' o e hI
    simp only [keys.long_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩
theorem public_vector_spec (rho : Std.Array U8 32#usize) (v : Slice U32) {s : KeyPiece} (hv : IsPiece v.val s) :
    keys.public_vector rho v ⦃ t b =>
      Rows t.val ((Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (bytes rho.val))).app s.1 + s.2) ∧
      b = (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (bytes rho.val)).isSome ⦄ := by
  have hn := nonce_len; have hc := commit_len
  obtain ⟨lv, -, v2⟩ := isPiece_iff.1 hv
  unfold keys.public_vector keys.public_vector_loop
  step with Mldsa.try_expand_a_exact .MlDsa65 rho as ⟨m, b, hm, _, hb⟩
  step as ⟨u, eu⟩
  step with times_a_spec m u ⟨_, hm, rfl⟩ (x := s.1) (by rw [eu, hn]; simpa [List.slice] using hv.1) as ⟨w, hw⟩
  obtain ⟨lw, hw⟩ := below_iff.1 hw
  refine spec_bind (Sign.fill_rows (n := 6) _ (fun i (x : U32) => ∀ h : i < 6 * 256, x.val = (((Fips204.toMat (Mldsa.matrixOf
    Fips204.ml65 Fips204.real Mldsa.used (bytes rho.val))).app s.1 + s.2) ⟨i, h⟩).val) _ _ hc (by simp)
    (fun i it it' x hi e => ?_) fun it it' x e => by simp [keys.public_vector_loop.body, e]) fun t ht => ?_
  · simp only [keys.public_vector_loop.body, e, bind_tc_ok]
    step with vec_read as ⟨a, ea⟩
    step as ⟨k, ek⟩
    step with slice_read as ⟨c, ec⟩
    have ea' := ea ▸ hw ⟨i, hi⟩
    have ec' : c.val = (s.2 ⟨i, hi⟩).val := by rw [ec, ek, hn]; exact v2 ⟨i, hi⟩
    step with Mldsa.add_spec a c (ea' ▸ ZMod.val_lt _) (ec' ▸ ZMod.val_lt _) as ⟨d, bd, ed⟩
    step as ⟨p, ep⟩
    step as ⟨j, ej⟩
    step as ⟨r, back, er, eb⟩
    step as ⟨r', er'⟩
    refine ⟨p, j, d, ep, ej, fun _ => val_of_cast bd ?_, by rw [eb, er', er, getElem!_pos]⟩
    rw [ed, ea', ec', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; rfl
  · exact spec_bind (vec_zeroize_spec _ w) fun _ _ => (spec_ok _).2 ⟨fun i => ht i i.isLt i.isLt, hb⟩
theorem differ_spec (a b : Slice Mldsa.Poly) (ha : Mldsa.AllRed a.val 6) (hb : Mldsa.AllRed b.val 6) :
    keys.differ a b ⦃ r => r.val = 0 ↔ Mldsa.vq a.val 6 = Mldsa.vq b.val 6 ⦄ := by
  have hk : params.K.val = 6 := by unfold params.K; rfl
  have la := ha.1; have lb := hb.1
  unfold keys.differ keys.differ_loop0
  have key := index_loop (fun x : Span × U32 => keys.differ_loop0.body a b x.1 x.2)
    (fun n d => d.val < 2 ^ 23 ∧ (d.val = 0 ↔ ∀ r < n, ∀ j < 256, (a.val[r]!).val[j]! = (b.val[r]!).val[j]!))
    (fun d => d.val < 2 ^ 23 ∧ (d.val = 0 ↔ ∀ r < 6, ∀ j < 256, (a.val[r]!).val[j]! = (b.val[r]!).val[j]!))
    0#usize params.K 0#u32 (by simp) (by simp) ?_ ?_
  · step with key as ⟨d, h1, h2⟩
    step as ⟨i, ei⟩
    step as ⟨r, er⟩
    have z : (0#u32).val = 0 := rfl
    rw [er, ei, show (core.num.U32.wrapping_sub 0#u32 d).val >>> 31 = _ from top_of_sub (k := 31) rfl (by simp) (by omega)]
    refine Iff.trans (by split <;> omega) (h2.trans ⟨fun h => Fips204.flat_ext (funext fun i => ?_), fun h r hr j hj => ?_⟩)
    · have := i.isLt
      rw [flat_vq, flat_vq, h _ (by omega) _ (by omega)]
    · have x := rows_of ha ⟨256 * r + j, by omega⟩
      have y := rows_of hb ⟨256 * r + j, by omega⟩
      rw [show (256 * r + j) / 256 = r by omega, show (256 * r + j) % 256 = j by omega] at x y
      exact UScalar.eq_of_val_eq (by rw [x, y, h])
  · intro r it it' d hr e ⟨h1, h2⟩
    rw [hk] at hr
    simp only [keys.differ_loop0.body, e, bind_tc_ok]
    unfold keys.differ_loop0_loop0
    refine spec_bind (index_loop _ (fun n d' => d'.val < 2 ^ 23 ∧ (d'.val = 0 ↔ d.val = 0 ∧
      ∀ j < n, (a.val[r.val]!).val[j]! = (b.val[r.val]!).val[j]!)) (fun d' => d'.val < 2 ^ 23 ∧ (d'.val = 0 ↔ d.val = 0 ∧
      ∀ j < 256, (a.val[r.val]!).val[j]! = (b.val[r.val]!).val[j]!)) _ _ _ (by simp) ⟨h1, by simp⟩ ?_ ?_) fun d' h => ?_
    · rintro j it it' d' hj e ⟨g1, g2⟩
      have hj : j.val < 256 := hj
      simp only [keys.differ_loop0_loop0.body, e, bind_tc_ok]
      step with slice_read as ⟨u, eu⟩
      step with at_array as ⟨x, ex⟩
      step with slice_read as ⟨w, ew⟩
      step with at_array as ⟨y, ey⟩
      step as ⟨z, ez⟩
      step as ⟨d2, ed⟩
      have bx : x.val < 2 ^ 23 := lt_trans (ex ▸ eu ▸ ha.2 _ hr _ hj) (by norm_num [Fips204.q])
      have by' : y.val < 2 ^ 23 := lt_trans (ey ▸ ew ▸ hb.2 _ hr _ hj) (by norm_num [Fips204.q])
      refine ⟨_, rfl, by rw [ed, UScalar.val_or, ez, UScalar.val_xor]; exact Nat.or_lt_two_pow g1 (Nat.xor_lt_two_pow bx by'), ?_⟩
      rw [ed, UScalar.val_or, Nat.or_eq_zero_iff, g2, ez, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right,
        ← UScalar.eq_equiv, ex, ey, eu, ew, and_assoc]
    · rintro it it' d' e g
      simp only [keys.differ_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
    · exact (spec_ok _).2 ⟨_, rfl, h.1, by rw [h.2, h2, Nat.forall_lt_succ_right (n := r.val)]⟩
  · intro it it' d e h
    simp only [keys.differ_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
theorem range_blocks (f : ℕ → Bytes) (L n : ℕ) :
    (List.range n).flatMap (fun r => (List.range L).flatMap fun j => f (L * r + j)) = (List.range (L * n)).flatMap f := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.flatMap_append,
      List.flatMap_singleton, List.flatMap_map]
theorem t_bytes_spec (t : Slice Mldsa.Poly) {x : Vec 6 Fq} (h : Rows t.val x) (l : 6 ≤ t.val.length) :
    keys.t_bytes t ⦃ r => bytes r.val = (List.ofFn x).flatMap (le 4 ·.val) ⦄ := by
  have hk : params.K.val = 6 := by unfold params.K; rfl
  have hc := commit_len; have big := usize_big
  unfold keys.t_bytes keys.t_bytes_loop0
  step as ⟨n, en⟩
  refine spec_mono (append_loop _ (fun r => (List.range 256).flatMap fun j =>
    le 4 ((t.val[(256 * r + j) / 256]!).val[(256 * r + j) % 256]!).val) _ _ 1024
    (fun r _ => (length_blocks (L := 4) (by simp)).le) (fun r it it' o hr e lo => ?_)
    fun it it' o e => by simp [keys.t_bytes_loop0.body, e]) fun r er => ?_
  · simp only [keys.t_bytes_loop0.body, e, bind_tc_ok]
    rw [with_capacity_val] at lo
    unfold keys.t_bytes_loop0_loop0
    refine spec_bind (append_loop _ (fun j => le 4 ((t.val[(256 * r.val + j) / 256]!).val[(256 * r.val + j) % 256]!).val)
      256#usize o 4 (by simp) (fun j it it' o' hj e lo' => ?_) fun it it' o e => by
        simp [keys.t_bytes_loop0_loop0.body, e]) fun o' eo => (spec_ok _).2 ⟨_, rfl, eo⟩
    have hj : j.val < 256 := hj
    simp only [keys.t_bytes_loop0_loop0.body, e, bind_tc_ok]
    step with slice_read as ⟨u, eu⟩
    step with at_array as ⟨w, ew⟩
    step as ⟨a, ea⟩
    step as ⟨s, es⟩
    step with extend_spec o' s (by rw [es]; simp at lo ⊢; omega) as ⟨o2, e2⟩
    refine ⟨_, rfl, ?_⟩
    rw [e2, bytes_append, es, Std.Array.val_to_slice, show (256 * r.val + j.val) / 256 = r.val by omega,
      show (256 * r.val + j.val) % 256 = j.val by omega, ← eu, ← ew, ← u32_to_le, ea]
    simp [core.num.U32.to_le_bytes]
  · rw [er, hk, with_capacity_val, bytes_nil, List.nil_append,
      range_blocks (fun i => le 4 ((t.val[i / 256]!).val[i % 256]!).val) 256 6, List.ofFn_eq_map, List.flatMap_map,
      show List.range (256 * 6) = List.range (6 * 256) from rfl, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    exact List.flatMap_congr fun i _ => by rw [h i]
theorem centred_low (low : Std.Array Mldsa.Poly 8#usize) (z : alloc.vec.Vec I32) (lz : z.val.length = 1536) {t : Vec 6 Fq}
    (h : Rows low.val (modq (Common.low t))) :
    keys.import_loop ⟨0#usize, params.COMMIT_LEN⟩ low z ⦃ r => IntsAre r.val (Common.low t) ⦄ := by
  have hc := commit_len
  unfold keys.import_loop
  refine spec_mono (vec_fill _ id id (fun i (w : I32) => ∀ hi : i < 6 * 256, w.val = Common.low t ⟨i, hi⟩) _ _ z (by simp)
    (by omega) (fun i it it' v _ hi e l _ => ?_) fun it it' v e => by simp [keys.import_loop.body, e]) ?_
  · simp only [id, keys.import_loop.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    step as ⟨j, ej⟩
    step with at_array as ⟨a, ea⟩
    step with at_array as ⟨w, ew⟩
    have hw : w.val = (modq (Common.low t) ⟨i, by omega⟩).val := by rw [ew, ea, ep, ej]; exact h ⟨i, by omega⟩
    step with Mldsa.centre_spec w (hw ▸ ZMod.val_lt _) as ⟨c, ec⟩
    step with vec_write v i (by omega) as ⟨_, back, _, eb⟩
    refine ⟨c, _, fun hi => ?_, eb c, rfl⟩
    have s := Nunatak.low_small t ⟨i, hi⟩
    rw [ec, hw, modq, ZMod.val_intCast]
    generalize Common.low t ⟨i, hi⟩ = y at s
    simp only [modpm, Fips204.q, q]
    split <;> omega
  · rintro _ ⟨y, rfl, ly, hy, -⟩
    exact ints_iff.2 ⟨ly.trans lz, fun i => hy i (by simp) (by have := i.isLt; omega) i.isLt⟩
theorem encoded {rho : Bytes} (hr : rho.length = 32) (A : Mat) (t : Vector Fips204.Rq 6) :
    (PK.of (fix 32 rho, A) (Fips204.flat t)).encode =
      Fips204.pkEncode Fips204.ml65 rho (t.map (·.map fun x => (Fips204.power2Round x).1)) ∧
    (Fips204.pkDecode Fips204.ml65 (PK.of (fix 32 rho, A) (Fips204.flat t)).encode).1 = rho := by
  obtain ⟨l, d⟩ := (Fips204.Main.roundTrips Fips204.ml65 (.inr (.inl rfl))).1 rho (t.map (·.map fun x =>
    (Fips204.power2Round x).1)) hr fun i j => by
      have := Fips204.power2Round_spec t[i][j]
      simp only [Fin.getElem_fin, Vector.getElem_map] at this ⊢; omega
  have e : (PK.of (fix 32 rho, A) (Fips204.flat t)).encode =
      Fips204.pkEncode Fips204.ml65 rho (t.map (·.map fun x => (Fips204.power2Round x).1)) := by
    rw [← Fips204.encode_toPK l default, PK.encode_form, PK.encode_form, Fips204.rho_toPK l, d]
    refine congrArg₂ _ (ofFn_fix 32 rho hr) (congrArg _ (funext fun i => ?_))
    simp only [Fips204.toPK, d]
    simp only [PK.of, high_form, Fips204.toVec, Fips204.flat, Fin.getElem_fin, Vector.getElem_map, Fips204.power2Round]
    rfl
  exact ⟨e, by rw [e, d]⟩
theorem size_le {n : ℕ} {v : Fin n → ℤ} {b : ℕ} : size v ≤ b ↔ ∀ i, (v i).natAbs ≤ b := by simp [size]
theorem short_piece {l : List U32} {u : Vec 5 Fq} {v : Vec 6 Fq} (h : IsPiece l (u, v)) :
    (∀ i < l.length, (((l[i]!).val : Fq).valMinAbs).natAbs ≤ 4) ↔ size (centred u) ≤ 4 ∧ size (centred v) ≤ 4 := by
  obtain ⟨lw, w1, w2⟩ := isPiece_iff.1 h
  rw [lw, size_le, size_le]
  refine ⟨fun h => ⟨fun i => ?_, fun i => ?_⟩, fun h i hi => ?_⟩
  · have := h i (by have := i.isLt; omega)
    rwa [w1, ZMod.natCast_zmod_val] at this
  · have := h (1280 + i) (by have := i.isLt; omega)
    rwa [w2, ZMod.natCast_zmod_val] at this
  · by_cases c : i < 1280
    · rw [w1 ⟨i, c⟩, ZMod.natCast_zmod_val]; exact h.1 ⟨i, c⟩
    · have := w2 ⟨i - 1280, by omega⟩
      rw [show 1280 + (i - 1280) = i by omega] at this
      rw [this, ZMod.natCast_zmod_val]; exact h.2 _
/-- Power2Round on the rows of t: the public key, and t0. -/
theorem split_spec (rho : Std.Array U8 32#usize) (s : Slice Mldsa.Poly) (pk : Slice U8) (A : Mat) {t : Vec 6 Fq}
    (ht : Rows s.val t) (ls : s.val.length = 8) (lp : pk.val.length = 1952) :
    mldsa.sign.split_public .MlDsa65 rho s pk ⦃ lo r => lo.val.length = 8 ∧ Rows lo.val (modq (low t)) ∧
      bytes r.val = (PK.of (fix 32 (bytes rho.val), A) t).encode ∧
      (Fips204.pkDecode Fips204.ml65 (bytes r.val)).1 = bytes rho.val ⦄ := by
  obtain ⟨tr, tf⟩ := ht.red (by omega)
  refine spec_mono (Mldsa.split_public_spec .MlDsa65 rho s pk tr (by rw [lp]; decide +kernel)) ?_
  rintro ⟨lo, r⟩ ⟨lr, same, lv, W, -⟩
  obtain ⟨enc, dec⟩ := encoded (rho := bytes rho.val) (by simp) A (Mldsa.vq s.val 6)
  rw [tf] at enc dec
  have e : bytes r.val = (PK.of (fix 32 (bytes rho.val), A) t).encode := by
    have l := PK.length_encode (PK.of (fix 32 (bytes rho.val), A) t)
    have : Fips204.pkEncode (Mldsa.par .MlDsa65) (bytes rho.val) ((Mldsa.vq s.val (Mldsa.par .MlDsa65).k).map
      (·.map fun x => (Fips204.power2Round x).1)) = _ := enc.symm
    rw [W, this, List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by rw [l, bytes_length, lp]), List.append_nil]
  have lf : Fips204.flat (Mldsa.vq lo.val 6) = modq (low t) := by
    rw [← tf]
    have lv' : Mldsa.vq lo.val 6 = Fips204.modq ((Mldsa.vq s.val 6).map (·.map fun x => (Fips204.power2Round x).2)) := lv
    rw [lv', Fips204.flat_modq]
    refine congrArg _ (funext fun i => ?_)
    simp only [Fips204.flat, low_form, Fin.getElem_fin, Vector.getElem_map, Fips204.power2Round]; rfl
  exact ⟨same.1.trans ls, by have := rows_of (n := 6) lr; rwa [lf] at this, e, by rw [e, dec]⟩

open Classical in
/-- The encoded keys b of party e have the short form, and decode to keys that hold K unless a pair key is zero. -/
def Comes [nunatak_stateless.Ext] (K : Keys) (e : Party) (b : alloc.vec.Vec U8) : Prop := b.val.length = 258885 ∧
  if ∃ j : Party, j ≠ e ∧ K.Z.pair e j = List.replicate 32 0 then keys.Keys.decode b.deref = ok (.Err .Key)
  else ∃ k, keys.Keys.decode b.deref = ok (.Ok k) ∧ HoldsKeys K e k ∧ bytes k.pk.val = (PK.of K.a K.t).encode
theorem zero_iff (a : Std.Array U8 32#usize) : (∀ i < 32, (a.val[i]!).val = 0) ↔ bytes a.val = List.replicate 32 0 := by
  have z : List.replicate 32 (0 : Fin 256) = bytes (List.replicate 32 0#u8) := rfl
  rw [z, bytes_inj]
  refine ⟨fun h => ext_at (n := 32) (by simp) (by simp) fun i hi => UScalar.eq_of_val_eq ?_, fun h i hi => ?_⟩
  · rw [h i hi]; interval_cases i <;> rfl
  · rw [h]; interval_cases i <;> rfl
theorem blank_spec (a : Std.Array U8 32#usize) : keys.blank a.to_slice ⦃ b => (b = true ↔ bytes a.val = List.replicate 32 0) ⦄ := by
  have la : a.to_slice.val.length = 32 := by simp
  unfold keys.blank keys.blank_loop
  refine spec_bind (index_loop _ (fun k (o : U8) => o.val = 0 ↔ ∀ i < k, (a.val[i]!).val = 0)
    (fun o => o.val = 0 ↔ ∀ i < 32, (a.val[i]!).val = 0) _ _ _ (by simp) (by simp) ?_ ?_) fun o h => ?_
  · rintro i it it' o hi e hI
    have hi : i.val < a.to_slice.val.length := by simpa using hi
    simp only [keys.blank_loop.body, e, bind_tc_ok]
    step as ⟨y, ey⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [eo, UScalar.val_or, Nat.or_eq_zero_iff, hI, Nat.forall_lt_succ_right, ey, ← getElem!_pos a.to_slice.val i.val hi, Std.Array.val_to_slice]
  · rintro it it' o e hI
    simp only [keys.blank_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩
  · step as ⟨b, eb⟩
    rw [eb, decide_eq_true_eq, ← zero_iff, ← h]
    exact ⟨fun c => by rw [c]; rfl, fun c => UScalar.eq_of_val_eq c⟩
local instance : Inhabited (zeroize.Zeroizing (alloc.vec.Vec U8)) := ⟨⟨default⟩⟩
theorem deal_out_spec [nunatak_stateless.Ext] {O : Oracles} {T : Streams} (hO : Runs O) (hT : Draws T) (d : keys.Dealing)
    (kd : Std.Array U8 64#usize) (pk : Slice U8) (pub) (t0 : Slice I32) {K : Keys} {key : ℕ → Bytes} {v}
    (h : IsDealing d K.piece key) (hv : oracle.RULES = ok v) (hp : mldsa.verify.PublicKey.expand .MlDsa65 pk = ok (some pub))
    (hk : IsKey pub K.a K.t) (e : bytes pk.val = (PK.of K.a K.t).encode) (ht : IntsAre t0.val (low K.t))
    (hK : (K.seed = fun j : Party => key j) ∧ K.rules = v.val ∧ K.Z.kd = bytes kd.val ∧ K.Z.cookie = (key <| 10 + ·) ∧
      (K.Z.pair = fun i l => key (4 + pairAt i l)) ∧
      (K.U = fun P W _ : Party => let y := O.lasting (key P) (bytes kd.val) v.val W; keyTags (y.1, y.2, 0) (K.piece W)) ∧
      K.M = .whole) :
    keys.deal_out d kd pk (some pub) t0 ⦃ r =>
      ∃ out, r = .Ok out ∧ ∀ e : Party, Comes K e (out.val.map (·.val))[e.val]! ⦄ := by
  have h4 := parties
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hK
  obtain ⟨l0, t0'⟩ := ints_iff.1 ht
  unfold keys.deal_out keys.deal_out_loop
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (index_loop _ (fun n (out : Std.Array (zeroize.Zeroizing (alloc.vec.Vec U8)) 4#usize) => ∀ e : Party, e.val < n →
    Comes K e (out.val.map (·.val))[e.val]!) (fun out => ∀ e : Party, Comes K e (out.val.map (·.val))[e.val]!) _ _ _
    (by simp) (by simp) ?_ ?_)
    fun out h => (spec_ok _).2 ⟨out, rfl, h⟩
  · rintro me it it' out hme en hI
    rw [h4] at hme
    simp only [keys.deal_out_loop.body, en, bind_tc_ok]
    step with dealt_keys hO d h me hme kd pk pub t0 hv as ⟨k, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g11', g12⟩
    have pkd : k.pk.deref = pk := Slice.ext _ _ (by rw [deref_val, g4])
    have pr (j : ℕ) (hj : j < 4) : bytes (k.pair.val[j]!).val = if me.val ≠ j then K.Z.pair me.val j else List.replicate 32 0 := by
      rw [g8, h.pairs _ hme _ hj, k5]
    have H : HoldsKeys K ⟨me.val, hme⟩ k := ⟨⟨by rw [g1], by rw [g2, k3], by rw [g3, k2], by rw [g7, k4]⟩,
      ⟨g5 ▸ hk, g6 ▸ ht⟩, fun j hj => by
        have ne : j.val ≠ me.val := fun c => hj (Fin.ext c)
        refine ⟨by rw [(g12 j ne).1, k1], by rw [pr _ j.isLt, if_pos ne.symm], (g12 j ne).2.1, fun g n1 n2 => ?_⟩
        obtain ⟨u, hu, at'⟩ := (g12 j ne).2.2
        obtain rfl : setOf k j g = u := at' g g.isLt (fun c => n1 (Fin.ext c)) fun c => n2 (Fin.ext c)
        rw [k6, k7]
        exact (if_pos rfl).mpr hu,
      fun l => k7 ▸ g11 l l.isLt⟩
    have S : Shaped k := ⟨g1 ▸ hme, by rw [g5, g4, e]; exact ⟨hk.1, hk.2.1⟩, ⟨g6 ▸ l0, fun i hi => by
        rw [g6, t0' ⟨i, hi⟩]; simp only [low_form, modpm]; split <;> omega⟩,
      fun j hj ne => let x := (g12 ⟨j, hj⟩ (g1 ▸ ne)).2.1; ⟨(isPiece_iff.1 x).1, piece_small x⟩, fun j hj g hg => by
        by_cases c : j = me.val ∨ g = me.val ∨ g = j
        · exact .inl (g11' j hj g hg c)
        · obtain ⟨n1, n2, n3⟩ : j ≠ me.val ∧ g ≠ me.val ∧ g ≠ j := by simpa only [not_or] using c
          obtain ⟨u, hu, at'⟩ := (g12 ⟨j, hj⟩ n1).2.2
          obtain rfl : setOf k j g = u := at' g hg n2 n3
          exact .inr ⟨hu.1, tags_small hu⟩⟩
    have W : Short k := by
      refine ⟨fun i hi => ?_, fun l hl => (g11 l hl).2⟩
      unfold mark
      split_ifs with z
      · exact Finset.sum_eq_zero fun w hw => by rw [(g11 w (Finset.mem_range.1 hw)).1]; rfl
      obtain ⟨w, hw, ne, ew⟩ : ∃ w < 4, w ≠ me.val ∧ other me.val (i - 1) = w :=
        ⟨_, by unfold other; split <;> omega, by unfold other; split <;> omega, rfl⟩
      obtain ⟨a1, a2, n1, n2, n3, n4, -⟩ := givers_are hme hw ne
      obtain ⟨u, hu, at'⟩ := (g12 ⟨w, hw⟩ ne).2.2
      have full : u ≠ [] := fun c => absurd ((congrArg List.length c).symm.trans hu.1) (by decide)
      rw [form, g1, ew, at' _ (a1.trans a2) n1 n2, at' _ a2 n3 n4, formOf, if_neg full, if_neg full, if_pos rfl]
    have Z : Zeroed k ↔ ¬ ∃ j : Party, j ≠ ⟨me.val, hme⟩ ∧ K.Z.pair me.val j = List.replicate 32 0 := by
      refine ⟨fun z ⟨j, ne, c⟩ => ?_, fun n j hj => ?_⟩
      · have ne : me.val ≠ j.val := fun c => ne (Fin.ext c.symm)
        have := (z j j.isLt).1 ((zero_iff _).2 (by rw [pr _ j.isLt, if_pos ne, c]))
        rw [(g11 j j.isLt).1, g1] at this
        simpa [ne.symm] using this
      · rw [zero_iff, pr j hj, (g11 j hj).1, g1]
        split_ifs with c
        · exact ⟨fun z => absurd ⟨⟨j, hj⟩, fun u => c (congrArg Fin.val u).symm, z⟩ n, fun z => (z.elim (c ·.symm) nofun).elim⟩
        · exact ⟨fun _ => .inl (not_not.1 c).symm, fun _ => rfl⟩
    have C : Consistent k := fun i hi => by
      have := t1_bits (PK.of K.a K.t) ⟨i, hi⟩
      have b := ZMod.val_lt (K.t ⟨i, hi⟩)
      rw [g4, e, g6, t0' ⟨i, hi⟩, show Nunatak.bitsAt 10 _ 32 i = _ from this]
      simp only [PK.of, high_form, low_form, modpm, Fin.val_ofNat, q] at b ⊢
      split <;> omega
    have early : NoLater k.rules := fun u eu => by rw [g3, Result.ok_injective (hv.symm.trans eu)]
    step with encode_decode hT.others.1 hT.others.2.2 k early S
      ⟨g1 ▸ g9, g1 ▸ ⟨g10, (g11 _ hme).1⟩, g1 ▸ g11', .inl W, by rw [pkd, hp, g5], C⟩ as ⟨b, lb, eb, nb⟩
    step
    step as ⟨_, back, _, eb'⟩
    step as ⟨out', eo⟩
    have at' (m : ℕ) : (out'.val.map (·.val))[m]! = if m = me.val then b.val else (out.val.map (·.val))[m]! := by
      rw [eo, eb', Std.Array.set_val_eq, Std.Array.set_val_eq, List.set_set, List.map_set]
      exact set_at _ _ _ _ (by simpa using hme)
    have pe : bytes k.pk.val = (PK.of K.a K.t).encode := by rw [g4, e]
    refine ⟨_, rfl, fun e he => ?_⟩
    rw [at']
    split_ifs with c
    · obtain rfl : e = ⟨me.val, hme⟩ := Fin.ext c
      refine ⟨lb W, ?_⟩
      split_ifs with u
      exacts [nb fun z => Z.1 z u, ⟨k, eb (Z.2 u), H, pe⟩]
    · exact hI e (by omega)
  · rintro it it' out en hI
    simp only [keys.deal_out_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun e => hI e (by have := e.isLt; omega)⟩

end Refine.Stateless.Stored
