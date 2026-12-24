import Refine.MoulinUnaided.Proof.Engine.Params
import Refine.MoulinUnaided.Proof.Engine.Bridge
/-! # Sums, multiples and parts of elements of O on residues -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.relations ring.residues
variable {d n : ℕ} {r s : Residues} {m m' : Modulus} {v w : ℕ → O}
theorem Stride.pos (h : Stride d) : 0 < 16384 / d := by rcases h with rfl | rfl | rfl <;> norm_num
theorem within_refl (m : Modulus) : Within m m := ⟨le_rfl, le_rfl⟩
theorem Residues.eq {x y} (h : Ring.Residues r m n x) (e : ∀ i < n, x i = y i) : Ring.Residues r m n y :=
  h.congr fun i hi => by rw [e i hi]
theorem coefs_eq (hd : Stride d) (e : ∀ k < n, v k = w k) {i : ℕ} (hi : i < 16384 / d * n) : coefs d v i = coefs d w i := by
  rw [coefs, coefs, e _ ((Nat.div_lt_iff_lt_mul hd.pos).2 (mul_comm n _ ▸ hi))]
theorem Holds.eq (hd : Stride d) (h : Holds r m d n v) (e : ∀ k < n, v k = w k) : Holds r m d n w :=
  ⟨Residues.eq h.res fun _ hi => coefs_eq hd e hi, fun k hk => e k hk ▸ h.inside k hk⟩
theorem Short.eq {l b} (hd : Stride d) (h : Short l d n v b) (e : ∀ k < n, v k = w k) : Short l d n w b :=
  ⟨⟨h.ints.1, fun i hi => (h.ints.2 i hi).trans (coefs_eq hd e hi)⟩, fun k hk => e k hk ▸ h.inside k hk,
    fun k hk => e k hk ▸ h.small k hk⟩
theorem in_any (x : O) : In 1 x := (In_iff (one_dvd _)).2 fun _ h => absurd (one_dvd _) h
theorem Holds.one {x : O} (h : Ring.Residues r m 16384 (co x)) : Holds r m 1 1 fun _ => x := holds_one.2 h
theorem coefs_small {l b} (hd : Stride d) (h : Short l d n v b) {i : ℕ} (hi : i < 16384 / d * n) : |coefs d v i| ≤ b := by
  have := (Moulin.Engine.natAbs_le_size _ (d * (i % (16384 / d)))).trans (h.small _ ((Nat.div_lt_iff_lt_mul hd.pos).2 (mul_comm n _ ▸ hi)))
  rw [coefs, Int.abs_eq_natAbs]; exact_mod_cast this
theorem size_mul_small {x y : O} {a b : ℕ} (hx : size x ≤ a) (hy : size y ≤ b) : size (x * y) ≤ 16384 * a * b :=
  (size_mul_le x y).trans (Nat.mul_le_mul ((sum_le_card_nsmul _ _ a fun i _ => (Moulin.Engine.natAbs_le_size x i).trans hx).trans_eq (by simp)) hy)

variable [X : Ext]
theorem holds_add (hd : Stride d) (h : Holds r m d n v) (h' : Holds s m' d n w) (hm : Within m m') :
    Residues.add r s ⦃ r => Holds r m d n fun k => v k + w k ⦄ :=
  spec_mono (residues_add h.res h'.res hm) fun _ e => ⟨Residues.eq e fun _ _ => (co_add ..).symm,
    fun k hk => (h.inside k hk).add hd.dvd (h'.inside k hk)⟩
theorem holds_sub (hd : Stride d) (h : Holds r m d n v) (h' : Holds s m' d n w) (hm : Within m m') :
    Residues.sub r s ⦃ r => Holds r m d n fun k => v k - w k ⦄ :=
  spec_mono (residues_sub h.res h'.res hm) fun _ e => ⟨Residues.eq e fun _ _ => (co_sub ..).symm,
    fun k hk => (h.inside k hk).sub hd.dvd (h'.inside k hk)⟩
theorem holds_integers (hd : Stride d) (h : Holds r m d n v) {l : Slice I64} {b} (hl : Short l.val d n w b) :
    Residues.add_integers r l ⦃ r => Holds r m d n fun k => v k + w k ⦄ :=
  spec_mono (add_integers_spec h.res l hl.ints) fun _ e => ⟨Residues.eq e fun _ _ => (co_add ..).symm,
    fun k hk => (h.inside k hk).add hd.dvd (hl.inside k hk)⟩
theorem holds_of (m) {l : Slice I64} {b} (hl : Short l.val d n v b) (hn : 16384 / d * n < 2 ^ 26) :
    Residues.of m l ⦃ r => Holds r m d n v ⦄ := spec_mono (residues_of m l hl.ints hn) fun _ e => ⟨e, hl.inside⟩
theorem gapped_spec (hd : Stride d) (m) (gap) {l : Slice I64} {b} (hl : Short l.val d n v b) (hn : 16384 / d * n < 2 ^ 26) :
    gapped m gap l ⦃ r => Holds r m d n fun k => big gap • v k ⦄ :=
  spec_bind (holds_of m hl hn) fun _ h => spec_mono (residues_scale h.res gap) fun _ e =>
    ⟨Residues.eq e fun _ _ => by rw [coefs, coefs, co_smul, mul_comm], fun k hk => (hl.inside k hk).smul hd.dvd _⟩
theorem factor_one {l : alloc.vec.Vec I64} {x b} (h : Short l.val 1 1 (fun _ => x) b) (bits : U32) (hb : Nominal bits b) :
    Factor.new ring.N l.deref bits ⦃ f => FactorOf f 1 1 fun _ => x ⦄ := factor_of (.inl ⟨rfl, rfl⟩) (l := l.deref) (by simpa using h) _ n_val bits hb
theorem times_one {f a x} (h : Holds r m 1 1 fun _ => a) (hf : FactorOf f 1 1 fun _ => x) :
    Residues.times r f ⦃ r => Holds r m 1 1 fun _ => a * x ⦄ :=
  spec_mono (holds_times (rows := 1) (.inl ⟨rfl, rfl⟩) h hf (by norm_num)) fun _ e => e.eq (.inl rfl) fun _ _ => by simp
/-- A loop that writes place i of a vector of integers at turn i. -/
theorem ints_loop {σ β : Type} (val : σ → List I64) (z : ℕ → ℤ) (body : Span × σ → Result (ControlFlow (Span × σ) β)) {s : σ}
    (h : (val s).length = n) {b : Usize} (hb : b.val = n) {post : β → Prop}
    (hs : ∀ (i : Usize) it it' s, i.val < n → nextOf it = ok (some i, it') → (val s).length = n →
      body (it, s) ⦃ t => ∃ s' w, t = .cont (it', s') ∧ val s' = (val s).set i w ∧ w.val = z i ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → Ints (val s) n z → body (it, s) ⦃ t => ∃ y, t = .done y ∧ post y ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k s => (val s).length = n ∧ ∀ i < k, ((val s)[i]!).val = z i) _ _ b s (by simp)
    ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ fun it it' s e h => hd it it' s e ⟨h.1, hb ▸ h.2⟩
  rintro i it it' s hi e ⟨h1, h2⟩
  refine spec_mono (hs i it it' s (by omega) e h1) ?_
  rintro _ ⟨s', w, rfl, k1, k2⟩
  refine ⟨s', rfl, by simp [k1, h1], fun j hj => ?_⟩
  rw [k1, At.get_set]
  split
  · rename_i c; rw [← c.1]; exact k2
  · exact h2 j (by omega)
theorem zeros_spec (k : Usize) : alloc.vec.from_elem core.clone.CloneI64 0#i64 k ⦃ v => Ints v.val k.val 0 ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ k rfl) fun v hv => ⟨by simp [hv.1], fun i hi => by
    rw [getElem!_pos _ _ (by simp [hv.1, hi])]; simp [hv.1]⟩
theorem put_spec {β} (v : alloc.vec.Vec I64) (i : Usize) (hi : i.val < v.val.length) {f : _ → Result β} {post}
    (h : ∀ a back, a = v.val[i.val]! → (∀ w, (back w : alloc.vec.Vec I64).val = v.val.set i w) → f (a, back) ⦃ post ⦄) :
    (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice I64) v i >>= f) ⦃ post ⦄ := by
  have at' := alloc.vec.Vec.index_mut_usize_spec v i hi
  rw [← alloc.vec.Vec.index_mut_slice_index] at at'
  refine spec_bind at' ?_
  rintro ⟨a, back⟩ ⟨h1, h2⟩
  exact h a back (by rw [getElem!_pos v.val i.val hi]; simpa using h1) fun w => by simp [h2]
theorem put_spec' {β} (v : alloc.vec.Vec I64) (i : Usize) (hi : i.val < v.val.length) {f : _ → Result β} {post}
    (h : ∀ a back, a = v.val[i.val]! → (∀ w, (back w : alloc.vec.Vec I64).val = v.val.set i w) → f (a, back) ⦃ post ⦄) :
    (v.index_mut_usize i >>= f) ⦃ post ⦄ := alloc.vec.Vec.index_mut_slice_index .. ▸ put_spec v i hi h
theorem integers_spec {x : O} {b : ℕ} (h : Holds r .Q3 1 1 fun _ => x) (small : size x ≤ b) (hb : b ≤ 2 ^ 60) :
    integers r ⦃ l => Short l.val 1 1 (fun _ => x) b ⦄ := by
  unfold integers integers_loop
  refine spec_bind (zeros_spec _) fun z hz => ?_
  simp only [secret_new, bind_tc_ok]
  refine ints_loop (fun v : alloc.vec.Vec I64 => v.val) (coefs 1 fun _ => x) _ (hz.1.trans h.res.len) h.res.len
    (fun i it it' s hi e len => ?_) fun it it' s e hs => ?_
  · simp only [integers_loop.body, e, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine spec_bind (centred_spec h.res i hi) fun c hc => spec_bind (low_i64_spec c) fun a ha => ?_
    refine put_spec s i (by omega) fun _ back _ hback => (spec_ok _).2 ⟨_, a, rfl, hback a, ?_⟩
    have bound : |coefs 1 (fun _ => x) i| ≤ 2 ^ 60 := by
      have := ((Moulin.Engine.natAbs_le_size x (1 * (i % (16384 / 1)))).trans small).trans hb
      rw [coefs, Int.abs_eq_natAbs]; exact_mod_cast this
    have q3 : Ring.value .Q3 = 17179869041 * 17179868977 := by simp [Ring.value, count, first, prime, prod_range_succ]
    rw [abs_le] at bound
    rw [q3, Int.bmod_eq_of_le (by omega) (by omega)] at hc
    rw [ha, hc, Int.bmod_eq_of_le (by omega) (by omega)]
  · simp only [integers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs, fun _ _ => in_any _, fun _ _ => small⟩
theorem low_spec {x : O} (h : Holds r m 1 1 fun _ => x) : engine.relations.low r ⦃ o => Holds o m 128 42 (nth (Moulin.Engine.low x)) ⦄ := by
  have hb : ring.BASE.val = 128 := by simp [ring.BASE]
  have hn := n_val
  have h := holds_one.1 h
  unfold engine.relations.low low_loop0
  simp only [counts.2.2.2.2, bind_tc_ok]
  step as ⟨k, hk⟩
  have ek : k.val = 16384 / 128 * 42 := by rw [hk, hb]
  refine spec_bind (residues_zero r.modulus k (by omega)) fun z hz => ?_
  rw [h.modulus] at hz ⊢
  refine spec_bind (first_spec m) fun a ha => spec_bind (end_spec m) fun b hb' => ?_
  refine spec_mono (rows_loop (fun g z => ∀ i < k.val, z i = co x (i % 128 * 128 + i / 128) % prime (first m + g)) _
    (residues_iff.1 hz) ha hb' (fun g it it' s F hg e hs _ => ?_) fun it it' s e => ?_) ?_
  · simp only [low_loop0.body, e, bind_tc_ok, counts.2.2.2.2]
    rw [show (⟨m, r.len, r.rows⟩ : Residues) = r by rw [← h.modulus]]
    refine spec_bind (row_spec (residues_iff.1 h) g hg) fun src hsrc => spec_bind (row_mut_spec hs g hg) ?_
    rintro ⟨dst, back⟩ ⟨hdst, hback⟩
    step as ⟨k', hk'⟩
    unfold low_loop0_loop0
    refine spec_bind (map_loop (fun i => co x (i % 128 * 128 + i / 128) % prime (first m + (g - first m))) _ hdst (by rw [hk', hk])
      (fun i it it' s hi e len _ => ?_) fun it it' s e => ?_) fun t ht => (spec_ok _).2 ⟨_, _, rfl, hback t _ ht, fun _ _ => rfl⟩
    · simp only [low_loop0_loop0.body, e, bind_tc_ok]
      have := hsrc.1
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      have e5 : i5.val = i % 128 * 128 + i / 128 := by rw [h5, h3, h4, h1, h2, hb, hn]
      step as ⟨y, hy⟩
      step as ⟨s', hs'⟩
      refine ⟨_, y, rfl, by simp [hs'], ?_⟩
      rw [hy, ← getElem!_pos src.val i5.val (by omega), hsrc.2 _ (by omega), e5]
    · simp only [low_loop0_loop0.body, e, bind_tc_ok]; rfl
  · simp only [low_loop0.body, e, bind_tc_ok]; rfl
  · rintro o ⟨F, h1, h2⟩
    refine ⟨ek ▸ h1.residues fun g hg i hi => ?_, fun j hj => ?_⟩
    · rw [h2 g hg i hi, coefs, nth, dif_pos (by omega), Moulin.Engine.low, co_strand (by norm_num), if_pos ⟨by omega, by omega⟩]
      congr 2; simp; omega
    · rw [nth, dif_pos hj]; exact In_strand (by norm_num) ..
end Refine.MoulinUnaided.Engine
