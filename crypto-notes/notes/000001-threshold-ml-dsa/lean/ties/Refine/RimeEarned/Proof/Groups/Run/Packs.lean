import Refine.RimeEarned.Proof.Groups.Run.Points
/-! # Interpolation, packed polynomials and the record of a run -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn
theorem zero_rows (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) (Array.repeat 256#usize 0#u32) n
    ⦃ v => Words n.val v.val 0 ⦄ := by
  obtain ⟨a', e, e'⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 256#usize 0#u32) fun x _ => rfl)
  refine spec_mono (alloc.vec.from_elem_spec _ _ n (by rw [← e'] at e; exact e)) fun v hv => words_of hv.2 fun l hl c hc => ?_
  rw [hv.1, getElem!_pos (List.replicate _ _) l (by simpa using hl), List.getElem_replicate, Array.repeat_val,
    getElem!_pos (List.replicate _ _) c (by rw [List.length_replicate]; exact hc), List.getElem_replicate]; rfl
theorem through_call (pts : Slice U32) (vals : Slice (alloc.vec.Vec Poly)) (hn : (nats pts.val).Nodup) (hb : ∀ u ∈ nats pts.val, u < 64)
    (h0 : 0 < pts.val.length) (hl : vals.val.length = pts.val.length) (V : ℕ → ℕ → ℤ)
    (hv : ∀ a < pts.val.length, Words 7 (vals.val[a]!).val (V (nats pts.val)[a]!)) (x : U32) (hx : x.val < 64) :
    groups.points.through pts vals x ⦃ r => Residues 7 r.val fun p => across (nats pts.val) (V · p) x.val ⦄ := by
  unfold groups.points.through
  refine spec_bind (slice_index vals 0#usize (by rw [hl]; exact h0)) fun w hw => spec_bind (zero_rows _) fun v hz => ?_
  have l7 : (alloc.vec.Vec.len w).val = 7 := by rw [vec_len_val, hw]; exact (hv 0 h0).1
  rw [l7] at hz
  simp only [wipe.Wiped.new, bind_tc_ok]
  unfold groups.points.through_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => Residues 7 r.val fun p => (((nats pts.val).take k).map fun u =>
    (((nats pts.val).filter (· ≠ u)).map fun w : ℕ => ((x.val : ZMod prime) - w) * ((u : ZMod prime) - w)⁻¹).prod * (V u p : ZMod prime)).sum)
    _ _ _ _ (by simp) ⟨hz.1, fun p hp => by simpa using hz.2 p hp⟩ ?_ ?_
  · rintro a it it' r ha e h
    have ha : a.val < pts.val.length := by simpa using ha
    unfold groups.points.through_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (weight_call pts hn hb a ha x hx) fun i hi => spec_bind (slice_index vals a (by omega)) fun y hy =>
      spec_bind (add_times_call _ _ i (n := 7) (b := V (nats pts.val)[a.val]!) h (by rw [deref_val, hy]; exact hv _ ha)) fun s hs => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [hi] at hs
    simp only [take_succ_get (nats pts.val) a.val (by simpa using ha), List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    exact hs
  · rintro it it' r e h
    unfold groups.points.through_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem pack_one {n v X} (h : Words n v X) (e : U32) (he : 1 ≤ e.val ∧ e.val ≤ 32) (hX : ∀ p < 256 * n, X p < 2 ^ e.val) {j : ℕ} (hj : j < n)
    (a : Poly) (ha : a = v[j]!) (y : Slice U8) (i : Usize) {u i0} (hw : Mldsa.Written y.val u i0 (packed e.val j X))
    (hi : i.val = i0 + 32 * e.val * j) (hy : i.val + 32 * e.val ≤ u.length) :
    mldsa.encode.pack a e y i ⦃ r => Mldsa.Written r.val u i0 (packed e.val (j + 1) X) ⦄ := by
  refine spec_mono (Mldsa.pack_spec a e y i he.1 he.2 (fun c hc => ?_) (by rw [hw.length]; exact hy)) fun r hr => ?_
  · have := hX (256 * j + c) (by omega)
    rw [← words_get h hj hc, ← ha] at this; exact_mod_cast this
  · rw [packed_succ]
    rw [ha, words_ri h hj] at hr
    simp only [polys, Vector.getElem_ofFn] at hr
    exact hw.append hr (by rw [hi, packed_length _ _ _ (by omega)])
theorem packed_call (v : Slice Poly) {X} (h : Words 7 v.val X) (hX : ∀ p < 1792, X p < 2 ^ 20) :
    groups.points.packed v ⦃ r => bytes r.val = packed 20 7 X ⦄ := by
  have := @usize_big
  have l := h.1
  unfold groups.points.packed groups.points.SHORT
  step as ⟨i, hi⟩
  step as ⟨o, ho, lo⟩
  simp only [wipe.Wiped.new, bind_tc_ok]
  unfold groups.points.packed_loop
  have lo : o.val.length = 4480 := by simp [l] at hi; simpa [hi] using lo
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => Mldsa.Written r.val o.val 0 (packed 20 k X)) _ _ _ _ (by simp)
    (Mldsa.Written.nil _ (by simp)) ?_ ?_
  · rintro j it it' r hj e hw
    have hj : j.val < 7 := by simpa [l] using hj
    unfold groups.points.packed_loop.body groups.points.SHORT
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (slice_index v j (by omega)) fun a ha => ?_
    step as ⟨i1, h1⟩
    exact spec_bind (pack_one h 20#u32 (by simp) hX hj a ha _ i1 hw (by simpa using h1) (by simp at h1 ⊢; omega)) fun s hs =>
      (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro it it' r e hw
    unfold groups.points.packed_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [Slice.len_val, Slice.length, l] at hw
    exact hw.whole (by rw [packed_length _ _ _ (by norm_num), lo])
theorem pack_call (v : Slice Poly) {X} (h : Words 8 v.val X) (hX : ∀ p < 2048, X p < 2 ^ 23) (o : Slice U8) (i : Usize)
    (hi : i.val + 5888 ≤ o.val.length) : groups.public.pack v o i ⦃ r => Mldsa.Written r.val o.val i.val (packed 23 8 X) ⦄ := by
  have := o.property
  have l := h.1
  unfold groups.public.pack groups.public.pack_loop
  refine index_loop _ (fun k (r : Slice U8) => Mldsa.Written r.val o.val i.val (packed 23 k X)) _ _ _ _ (by simp)
    (Mldsa.Written.nil _ (by omega)) ?_ ?_
  · rintro j it it' r hj e hw
    have hj : j.val < 8 := by simpa [l] using hj
    unfold groups.public.pack_loop.body groups.public.PACKED
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slice_index v j (by omega)) fun a ha => ?_
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    exact spec_bind (pack_one h 23#u32 (by simp) hX hj a ha _ i2 hw (by simp at h1 ⊢; omega) (by simp at h1 ⊢; omega)) fun s hs =>
      (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro it it' r e hw
    unfold groups.public.pack_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [l] using hw⟩
theorem unpack_one (b : Slice U8) (i : Usize) (e : U32) (he : 1 ≤ e.val ∧ e.val ≤ 32) (i0 l : ℕ) (hi : i.val = i0 + 32 * e.val * l)
    (hb : i.val + 32 * e.val ≤ b.val.length) : mldsa.encode.unpack b i e
      ⦃ w => ∀ c < 256, ((w.val[c]!).val : ℤ) = unpacked e.val ((bytes b.val).drop i0) (256 * l + c) ⦄ := by
  refine spec_mono (Mldsa.unpack_spec b i e he.1 he.2 hb) fun w hw c hc => ?_
  rw [← unpack_entry _ e.val l c (by omega) hc, ← Mldsa.ri_getElem _ _ hc, hw.2, co, getElem!_pos _ c hc, hi, part, part, List.drop_drop]
omit [rime_earned.Ext] in
theorem push_words {k} {r : List Poly} {X} (h : Words k r X) (w : Poly) (hw : ∀ c < 256, ((w.val[c]!).val : ℤ) = X (256 * k + c)) :
    Words (k + 1) (r ++ [w]) X := words_of (by simp [h.1]) fun m hm c hc => by
  have := h.1
  by_cases q : m = k
  · subst q; rw [getElem!_pos (r ++ [w]) _ (by simp; omega), List.getElem_append_right (by omega), ← hw c hc]; simp [this]
  · rw [getElem!_pos (r ++ [w]) _ (by simp; omega), List.getElem_append_left (by omega), ← words_get h (by omega) hc,
      getElem!_pos r m (by omega)]
theorem unpack_call (b : Slice U8) (i n : Usize) (hn : n.val = 8) (hb : i.val + 5888 ≤ b.val.length) :
    groups.public.unpack b i n ⦃ r => Words 8 r.val (unpacked 23 ((bytes b.val).drop i.val)) ⦄ := by
  have := b.property
  have := @usize_big
  unfold groups.public.unpack groups.public.unpack_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => Words k r.val (unpacked 23 ((bytes b.val).drop i.val))) _ _ _ _ (by simp)
    ⟨rfl, fun p hp => by simp at hp⟩ ?_ ?_
  · rintro j it it' r hj e h
    unfold groups.public.unpack_loop.body groups.public.PACKED
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    refine spec_bind (unpack_one b i2 23#u32 (by simp) i.val j.val (by simp at h1 ⊢; omega) (by simp at h1 ⊢; omega)) fun w hw => ?_
    have := h.1
    step as ⟨r', hr⟩
    exact ⟨_, rfl, hr ▸ push_words h w hw⟩
  · rintro it it' r e h
    unfold groups.public.unpack_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
theorem reduced_call (a : Poly) : groups.points.reduced a ⦃ r => r = true ↔ ∀ c < 256, (a.val[c]!).val < prime ⦄ := by
  unfold groups.points.reduced groups.points.reduced_loop
  refine spec_mono (all_loop _ (fun c => (a.val[c]!).val < prime) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro c it it' y _ hc e
    unfold groups.points.reduced_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (array_index a c hc) fun z hz => spec_bind prime_val fun P hP => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_iff, UScalar.lt_equiv, hP, hz]
  · intro it it' y e
    unfold groups.points.reduced_loop.body
    simp [e]
theorem unpacked_call (b : Slice U8) (n : ℕ) (hn : n ≤ 7) (hb : b.val.length = 640 * n) : groups.points.unpacked b
    ⦃ r all => Words n r.val (unpacked 20 (bytes b.val)) ∧ (all = true ↔ ∀ p < 256 * n, unpacked 20 (bytes b.val) p < prime) ⦄ := by
  have := @usize_big
  unfold groups.points.unpacked groups.points.SHORT
  step as ⟨i, hi⟩
  step as ⟨i3, h3⟩
  have h3 : i3.val = n := by simp [hb] at h3; omega
  unfold groups.points.unpacked_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec Poly × Bool) => Words k y.1.val (unpacked 20 (bytes b.val)) ∧
    (y.2 = true ↔ ∀ l < k, ∀ c < 256, unpacked 20 (bytes b.val) (256 * l + c) < prime)) _ _ _ _ (by simp)
    ⟨⟨rfl, fun p hp => by simp at hp⟩, by simp⟩ ?_ ?_
  · rintro j it it' ⟨r, all⟩ hj e ⟨h, h'⟩
    dsimp only at h h'
    unfold groups.points.unpacked_loop.body groups.points.SHORT
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, h1⟩
    refine spec_bind (unpack_one b i1 20#u32 (by simp) 0 j.val (by simp at h1 ⊢; omega) (by simp at h1 ⊢; omega)) fun w hw => ?_
    have := h.1
    step as ⟨r', hr⟩
    have hw' := hr ▸ push_words h w (by simpa using hw)
    refine spec_bind (vec_index r' j (by rw [hw'.1]; omega)) fun a ha => spec_bind (reduced_call a) fun z hz => (spec_ok _).2 ⟨_, rfl, hw', ?_⟩
    dsimp only
    rw [Bool.and_eq_true, h', hz, Nat.forall_lt_succ_right (n := j.val)]
    refine and_congr_right fun _ => forall₂_congr fun c hc => ?_
    rw [← words_get hw' (by omega) hc, ha, Nat.cast_lt]
  · rintro it it' ⟨r, all⟩ e ⟨h, h'⟩
    unfold groups.points.unpacked_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h3 ▸ h, h'.trans ⟨fun q p hp => ?_, fun q l hl c hc => q _ (by omega)⟩⟩
    have := q (p / 256) (by omega) (p % 256) (by omega)
    rwa [Nat.div_add_mod] at this
omit [rime_earned.Ext] in
theorem red_iff {n v X} (h : Words n v X) : AllRed v n ↔ ∀ p < 256 * n, X p < q :=
  ⟨fun r p hp => by rw [← h.2 p hp]; exact_mod_cast r.2 _ (by omega) _ (Nat.mod_lt _ (by norm_num)),
    fun r => ⟨h.1.ge, fun l hl c hc => by have := r (256 * l + c) (by omega); rw [← words_get h hl hc] at this; exact_mod_cast this⟩⟩
omit [rime_earned.Ext] in
theorem rq_entry {a : Poly} (h : Red a) {c : ℕ} (hc : c < 256) {z : ℤ} (e : (rq a)[c] = (z : Fq)) : ((a.val[c]!).val : ℤ) = z % q := by
  have np : NeZero q := ⟨by decide⟩
  rw [← ZMod.val_intCast, ← e, rq, Vector.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt (h c hc)]
omit [rime_earned.Ext] in
/-- One polynomial takes the sum or the difference modulo q. -/
theorem moved {t y : List Poly} {X Y : ℕ → ℤ} {s : ℤ} {j : ℕ} (hj : j < 8) (ht : t.length = 8) (hy : Words 8 y Y)
    (h : ∀ m < 8, ∀ c < 256, (((t[m]!).val[c]!).val : ℤ) = (if m < j then X (256 * m + c) + s * Y (256 * m + c) else X (256 * m + c)) % q)
    (a : Poly) (ha : Red a) (e : ∀ c (hc : c < 256), (rq a)[c] = (rq t[j]!)[c] + (s : Fq) * (rq y[j]!)[c]) :
    ∀ m < 8, ∀ c < 256, ((((t.set j a)[m]!).val[c]!).val : ℤ) =
      (if m < j + 1 then X (256 * m + c) + s * Y (256 * m + c) else X (256 * m + c)) % q := fun m hm c hc => by
  rw [get_set _ _ _ _ (by omega)]
  split_ifs with z z' z'
  · have := h j hj c hc
    rw [if_neg (by omega)] at this
    refine rq_entry ha hc ?_
    rw [e c hc, z, ← words_get hy hj hc]
    simp only [rq, Vector.getElem_ofFn]
    rw [← Int.cast_natCast (R := Fq) ((t[j]!).val[c]!).val, this, ZMod.intCast_mod]; push_cast; rfl
  · omega
  · rw [h m hm c hc, if_pos (by omega)]
  · rw [h m hm c hc, if_neg (by omega)]
omit [rime_earned.Ext] in
theorem red_of {t : List Poly} {m : ℕ} {Z : ℕ → ℤ} (h : ∀ c < 256, (((t[m]!).val[c]!).val : ℤ) = Z c % q) : Red t[m]! := fun c hc => by
  have := Int.emod_lt_of_pos (Z c) (show (0 : ℤ) < q by decide)
  rw [← h c hc] at this; exact_mod_cast this
end Rn
end Refine.RimeEarned.Groups
