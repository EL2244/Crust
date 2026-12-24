import Refine.Glaze.Proof.Rotation.Entries
/-! # Expand -/
noncomputable section
namespace Refine.Glaze.Rotation
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze Classical Finset
open Common (Bytes)
open Mldsa (Gives read)

theorem sq_cons (a : ℤ) (x : List ℤ) : sq (a :: x) = a * a + sq x := by simp [sq, pow_two]
/-- The rounded norm. -/
def norm (x : List ℤ) : ℤ := (Nat.sqrt (4 * sq x).toNat + 1) / 2
theorem norm_le {x : List ℤ} (h : Short x) (l : x.length ≤ 257) : 0 ≤ norm x ∧ norm x ≤ 233 * 2 ^ 28 := by
  have bd := h.sq_le
  have : sq x ≤ 257 * (29 * 2 ^ 27) ^ 2 := bd.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by norm_num))
  have : Nat.sqrt (4 * sq x).toNat < 465 * 2 ^ 28 := by rw [Nat.sqrt_lt']; omega
  unfold norm; omega
theorem head_le (x : List ℤ) : |x[0]!| ≤ norm x := by
  have a := entry_le x 0
  have b := sq_nonneg' x
  have : (2 * |x[0]!|).toNat ≤ Nat.sqrt (4 * sq x).toNat := by
    rw [Nat.le_sqrt']
    zify
    rw [Int.toNat_of_nonneg (by positivity), Int.toNat_of_nonneg (by omega), mul_pow, sq_abs]
    omega
  have := abs_nonneg x[0]!
  unfold norm; omega
/-- The sign of the first entry, and the vector of the reflection. -/
def sign (x : List ℤ) : ℤ := if 0 ≤ x[0]! then 1 else -1
def lifted (x : List ℤ) : List ℤ := x.set 0 (x[0]! + sign x * norm x)
theorem lifted_sq {x : List ℤ} (h : 1 ≤ x.length) : sq (lifted x) = sq x + 2 * |x[0]!| * norm x + norm x ^ 2 := by
  obtain ⟨a, x, rfl⟩ := List.exists_cons_of_length_pos h
  unfold lifted sign
  generalize norm (a :: x) = r
  simp only [List.getElem!_cons_zero, List.set_cons_zero, sq_cons]
  split
  · rename_i c; rw [abs_of_nonneg c]; ring
  · rename_i c; rw [abs_of_neg (by omega)]; ring
theorem lifted_le {x : List ℤ} (h : Short x) (l1 : 1 ≤ x.length) (l : x.length ≤ 257) : sq x ≤ sq (lifted x) ∧ sq (lifted x) < 2 ^ 74 := by
  obtain ⟨n0, n1⟩ := norm_le h l
  have bd := h.sq_le
  have s : sq x ≤ 257 * (29 * 2 ^ 27) ^ 2 := bd.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by norm_num))
  have a := head_le x
  have a0 := abs_nonneg x[0]!
  rw [lifted_sq l1]
  generalize |x[0]!| = A, norm x = N at *
  have p1 := mul_nonneg a0 n0
  have p2 : A * N ≤ (233 * 2 ^ 28) * (233 * 2 ^ 28) := mul_le_mul (a.trans n1) n1 n0 (by norm_num)
  have p3 : N * N ≤ (233 * 2 ^ 28) * (233 * 2 ^ 28) := mul_le_mul n1 n1 n0 (by norm_num)
  have p4 := mul_self_nonneg N
  rw [mul_assoc, pow_two N]
  omega
theorem reflection_eq (m : ℕ) (f : Flow) (i : ℕ) : reflection m f i =
    (retry (entries m f) (fun x => m * 2 ^ 56 ≤ 4 * sq x) i).map fun p => ((lifted p.1, sign p.1), p.2) := rfl
/-- What a reflection on m coordinates meets. -/
def Fine (m : ℕ) (x : List ℤ × ℤ) : Prop := x.1.length = m ∧ (m : ℤ) * 2 ^ 54 ≤ sq x.1 ∧ sq x.1 < 2 ^ 74 ∧ (x.2 = 1 ∨ x.2 = -1)
theorem reflection_fine {m f i p} (h1 : 1 ≤ m) (h2 : m ≤ 257) (h : reflection m f i = some p) : Fine m p.1 := by
  rw [reflection_eq] at h
  obtain ⟨⟨x, j⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨k, j', e'⟩ := retry_mem e
  obtain ⟨l, s⟩ := entries_le e'
  dsimp only at k l s
  obtain ⟨a, b⟩ := lifted_le s (by omega) (by omega)
  refine ⟨by simp [lifted, l], by dsimp only; omega, b, ?_⟩
  dsimp only [sign]; split <;> simp
/-- The reflections of the first n places. -/
def made (f : Flow) (n : ℕ) : Option (List (List ℤ × ℤ) × ℕ) :=
  (List.range' 0 n).foldlM (fun (p : List (List ℤ × ℤ) × ℕ) t => (reflection (257 - t) f p.2).map fun x => (p.1 ++ [x.1], x.2)) ([], 0)
theorem made_fine {f n p} (hn : n ≤ 257) (h : made f n = some p) : p.1.length = n ∧ ∀ t < n, Fine (257 - t) p.1[t]! := by
  induction n generalizing p with
  | zero => cases h; exact ⟨rfl, nofun⟩
  | succ n ih =>
    rw [made, List.range'_concat, List.foldlM_append] at h
    obtain ⟨q, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, a⟩ := ih (by omega) e
    simp only [List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul, bind_pure] at h
    obtain ⟨x, e', rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨by simp [l], fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos q.1 t (by omega)]
      exact a t ht
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
      simpa [l] using reflection_fine (by omega) (by omega) e'
theorem expand_eq (H : Hash) (s : Bytes) (i k : ℕ) : expand H s i k = (made (stream H "glaze/rotation" [s, eight i, eight k]) 257).map
    fun p => ⟨p.1.map (·.1), p.1.map (sq ·.1), p.1.map (·.2), [s, eight i, eight k].flatMap fun b => eight b.length ++ b⟩ := by
  rw [expand, made, List.range_eq_range']
theorem expand_in {H} {s : Bytes} {i k r} (hs : s.length = 64) (h : expand H s i k = some r) : ranges.rotation r := by
  rw [expand_eq] at h
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨l, a⟩ := made_fine le_rfl e
  refine ⟨by simp [l], by simp, by simp [l], fun v hv => ?_, by simp [eight, hs], fun t ht => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    have := a t (l ▸ ht)
    rw [getElem!_pos p.1 _ ht] at this
    exact this.2.2.2
  · have := a t ht
    rw [getElem!_pos p.1 _ (l ▸ ht)] at this
    rw [getElem!_pos _ _ (by simpa [l] using ht), List.getElem_map]
    exact ⟨this.1, by have := this.2.1; rwa [Nat.cast_sub ht.le] at this, this.2.2.1⟩

theorem part_le (x : List ℤ) (k : ℕ) (hk : k ≤ x.length) : 0 ≤ ∑ i ∈ range k, x[i]! ^ 2 ∧ ∑ i ∈ range k, x[i]! ^ 2 ≤ sq x := by
  refine ⟨by positivity, ?_⟩
  rw [sq_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => by positivity
theorem ints_at (x : Vec I64) {i : ℕ} (h : i < x.val.length) : (ints x.val)[i]! = (x.val[i]).val := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp [ints]
theorem wide (a : I64) : (IScalar.cast .I128 a).val = a.val := by
  rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; scalar_tac) (by simp; scalar_tac)
theorem squares_spec (v : Vec I64) (m : Usize) (hm : m.val = v.val.length) (h : sq (ints v.val) < 2 ^ 100) :
    rotation.Rotation.expand_loop1_loop2 ⟨0#usize, m⟩ v 0#i128 ⦃ r => r.val = sq (ints v.val) ⦄ := by
  unfold rotation.Rotation.expand_loop1_loop2
  refine index_loop _ (fun k s => s.val = ∑ i ∈ range k, (ints v.val)[i]! ^ 2) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' s hi e hs
    have hi : i.val < v.val.length := hm ▸ hi
    have a := part_le (ints v.val) i.val (by simp; omega)
    have b := part_le (ints v.val) (i.val + 1) (by simp; omega)
    rw [sum_range_succ, ← hs, ints_at v hi, pow_two] at b
    rw [← hs] at a
    have := mul_self_nonneg (v.val[i.val]).val
    simp only [rotation.Rotation.expand_loop1_loop2.body, e, bind_tc_ok, lift]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have p : (IScalar.cast .I128 x).val * (IScalar.cast .I128 y).val = (v.val[i.val]).val * (v.val[i.val]).val := by
      rw [wide, wide, ex, ey]
    step as ⟨z, ez⟩
    step as ⟨s1, es⟩
    exact ⟨_, rfl, by rw [sum_range_succ, ← hs, ints_at v hi, pow_two, es, ez, p]⟩
  · rintro it it' s e hs
    simp only [rotation.Rotation.expand_loop1_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, sq_eq_sum, hm, ints_length]⟩
theorem squares_spec' (v : Vec I64) (m : Usize) (hm : m.val = v.val.length) (h : sq (ints v.val) < 2 ^ 100) :
    rotation.Rotation.expand_loop1_loop1 ⟨0#usize, m⟩ v 0#u128 ⦃ r => (r.val : ℤ) = sq (ints v.val) ⦄ := by
  unfold rotation.Rotation.expand_loop1_loop1
  refine index_loop _ (fun k s => (s.val : ℤ) = ∑ i ∈ range k, (ints v.val)[i]! ^ 2) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' s hi e hs
    have hi : i.val < v.val.length := hm ▸ hi
    have b := part_le (ints v.val) (i.val + 1) (by simp; omega)
    rw [sum_range_succ, ← hs, ints_at v hi, pow_two] at b
    have := mul_self_nonneg (v.val[i.val]).val
    simp only [rotation.Rotation.expand_loop1_loop1.body, e, bind_tc_ok, lift]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    have p : (IScalar.cast .I128 x).val * (IScalar.cast .I128 y).val = (v.val[i.val]).val * (v.val[i.val]).val := by
      rw [wide, wide, ex, ey]
    step as ⟨z, ez⟩
    have q : ((IScalar.hcast .U128 z).val : ℤ) = z.val := by
      rw [IScalar.hcast_val_eq]
      show ((_ % 2 ^ 128 : ℤ).toNat : ℤ) = _
      omega
    have : s.val + (IScalar.hcast .U128 z).val < 2 ^ 100 := by omega
    step as ⟨s1, es⟩
    exact ⟨_, rfl, by rw [sum_range_succ, ← hs, ints_at v hi, pow_two, es, Nat.cast_add, q, ez, p]⟩
  · rintro it it' s e hs
    simp only [rotation.Rotation.expand_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, sq_eq_sum, hm, ints_length]⟩
theorem half_up (x : U128) : core.num.U128.div_ceil x 2#u128 ⦃ r => r.val = (x.val + 1) / 2 ⦄ := by
  exact spec_mono (Rust.roundUp_spec _ _ (by simp)) fun r hr => by scalar_tac

abbrev Lists := Vec (Vec I64) × Vec I128 × Vec I8
/-- The three lists hold the reflections l. -/
def Built (s : Lists) (l : List (List ℤ × ℤ)) : Prop :=
  s.1.val.map (ints ·.val) = l.map (·.1) ∧ ints s.2.1.val = l.map (sq ·.1) ∧ ints s.2.2.val = l.map (·.2)
theorem made_runs {f} (d : draw.Draw) (g : Gives d f 0) (scale : I128) (hs : scale.val = 2 ^ 28) (a b c) (h : Built (a, b, c) []) :
    Runs (rotation.Rotation.expand_loop1 ⟨0#usize, rotation.DIM⟩ d a b c scale) (made f 257) fun r p => Built r p.1 := by
  have dim : rotation.DIM.val = 257 := by simp [rotation.DIM]
  have e : made f 257 = (List.range' (0#usize).val (rotation.DIM.val - (0#usize).val)).foldlM (fun (p : List (List ℤ × ℤ) × ℕ) t =>
      (reflection (257 - t) f p.2).map fun x => (p.1 ++ [x.1], x.2)) ([], 0) := by rw [dim]; rfl
  rw [e]
  unfold rotation.Rotation.expand_loop1
  refine Runs.index_loop _ _ (fun k (s : draw.Draw × Lists) p => Gives s.1 f p.2 ∧ Built s.2 p.1 ∧ p.1.length = k) _ _ _ _ _
    (by simp) ⟨g, h, rfl⟩ ?_ ?_
  · rintro t it it' ⟨d, a, b, c⟩ ⟨l, j⟩ - ht e ⟨g, ⟨h1, h2, h3⟩, len⟩
    dsimp only at g h1 h2 h3 len
    rw [dim] at ht
    have la : a.val.length = t.val := by simpa [len] using congrArg List.length h1
    have lb : b.val.length = t.val := by simpa [len] using congrArg List.length h2
    have lc : c.val.length = t.val := by simpa [len] using congrArg List.length h3
    simp only [rotation.Rotation.expand_loop1.body, e, bind_tc_ok, uncurry_apply_pair, reflection_eq, Option.map_map]
    refine Runs.step ?_
    step as ⟨m, hm⟩
    rw [dim] at hm
    rw [← hm]
    refine Runs.map (kept_runs d scale m hs (by omega) g) ?_
    rintro ⟨d1, x⟩ ⟨y, j'⟩ hy ⟨g1, rfl⟩
    obtain ⟨-, j0, e0⟩ := retry_mem hy
    obtain ⟨lx, sh⟩ := entries_le e0
    dsimp only at lx sh g1
    have lx' : x.val.length = m.val := by simpa using lx
    obtain ⟨n0, n1⟩ := norm_le sh (by omega)
    obtain ⟨s0, s1⟩ := lifted_le sh (by omega) (by omega)
    have q0 := sq_nonneg' (ints x.val)
    have x0 := ints_at x (i := 0) (by omega)
    have hd := abs_le.1 (head_le (ints x.val))
    simp only [uncurry_apply_pair]
    step as ⟨u, eu⟩
    have eu' : u.val = (ints x.val)[0]! := by rw [x0, eu]
    have sg : (if u ≥ 0#i64 then ok 1#i8 else ok (-1)#i8 : Result I8) ⦃ s => s.val = sign (ints x.val) ⦄ := by
      rw [sign, ← eu']
      split
      · rw [spec_ok, if_pos (by scalar_tac)]; rfl
      · rw [spec_ok, if_neg (by scalar_tac)]; rfl
    have sg' : sign (ints x.val) = 1 ∨ sign (ints x.val) = -1 := by unfold sign; split <;> simp
    refine spec_bind sg fun s es => ?_
    step with squares_spec' x m lx'.symm (by omega) as ⟨n2, e2⟩
    step as ⟨i1, e1⟩
    step with isqrt_val i1 as ⟨i2, e3⟩
    step with half_up i2 as ⟨r, er⟩
    have er' : (r.val : ℤ) = norm (ints x.val) := by
      rw [er, e3, e1, norm, ← e2, show (4 * (n2.val : ℤ)).toNat = 4 * n2.val by omega]; push_cast; rfl
    step as ⟨i3, e4⟩
    have e4' : i3.val = sign (ints x.val) := by
      rw [e4, IScalar.cast_val_eq, es]; exact bmod_small (k := 7) (by rcases sg' with h | h <;> simp [h])
    step as ⟨i4, e5⟩
    have e5' : i4.val = norm (ints x.val) := by
      rw [e5, UScalar.hcast_val_eq, er']; exact bmod_small (k := 63) (by rw [abs_lt]; omega)
    have p : -(233 * 2 ^ 28) ≤ i3.val * i4.val ∧ i3.val * i4.val ≤ 233 * 2 ^ 28 := by
      rw [e4', e5']; rcases sg' with h | h <;> rw [h] <;> omega
    step as ⟨i5, e6⟩
    step as ⟨i6, back, e7, e8⟩
    have e7' : i6.val = (ints x.val)[0]! := by rw [x0, e7]
    step as ⟨i7, e9⟩
    have ev : ints (back i7).val = lifted (ints x.val) := by
      rw [lifted, ← e7', ← e4', ← e5', ← e6, ← e9, e8]; simp [ints, List.map_set]
    have lv : (back i7).val.length = m.val := by rw [← ints_length, ev]; simp [lifted, lx']
    step with squares_spec (back i7) m lv.symm (by rw [ev]; omega) as ⟨sq1, e10⟩
    step as ⟨a1, f1⟩
    step as ⟨b1, f2⟩
    step as ⟨c1, f3⟩
    refine ⟨_, rfl, g1, ⟨?_, ?_, ?_⟩, by simp [len]⟩
    · simp [f1, h1, ev]
    · rw [ev] at e10; simp only [ints] at h2 e10 ⊢; simp [f2, h2, e10]
    · simp only [ints] at h3 es ⊢; simp [f3, h3, es]
  · rintro it it' ⟨d, a, b, c⟩ p e ⟨-, h, -⟩
    simp only [rotation.Rotation.expand_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem tag_spec (hw : Words64) (l : List (Slice U8)) (hl : ∀ s ∈ l, s.val.length ≤ 64) (h3 : l.length ≤ 3) (v : Vec U8) (hv : v.val = []) :
    rotation.Rotation.expand_loop0 ⟨l⟩ v ⦃ r => bytes r.val = (parts l).flatMap fun b => eight b.length ++ b ⦄ := by
  have := hw.max
  unfold rotation.Rotation.expand_loop0
  refine yields_loop _ l (fun pre r => bytes r.val = ((parts pre).flatMap fun b => eight b.length ++ b) ∧ r.val.length ≤ 72 * pre.length)
    _ ?_ ?_ (yields_array l) [] v rfl (by simp [hv, parts])
  · rintro s s' r e hy
    simp only [rotation.Rotation.expand_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy.1⟩
  · rintro pre x rest s s' r hp e ⟨h1, h2⟩
    have hx := hl x (by simp [hp])
    have : pre.length < 3 := by have := congrArg List.length hp; simp at this; omega
    simp only [rotation.Rotation.expand_loop0.body, e, bind_tc_ok, lift]
    step as ⟨n1, e1⟩
    have l1 : n1.val.length = r.val.length + 8 := by simp [e1]
    step as ⟨n2, e2⟩
    refine .inl ⟨_, rfl, ?_, by simp [e2, l1]; omega⟩
    rw [e2, e1, bytes_append, bytes_append, h1, to_slice_val, eight_bytes]
    simp [parts]
theorem expand_spec (hw : Words64) (s : Slice U8) (i k : Usize) (hs : s.length = 64) :
    Runs (rotation.Rotation.expand s i k) (expand cshake (bytes s.val) i.val k.val) fun r y => rotOf r = y := by
  have := hw.max
  have hs' : s.val.length = 64 := hs
  have eb : rotation.ENTRY_BITS.val = 28 := by simp [rotation.ENTRY_BITS]
  have nm : Named (Rust.toStr "glaze/rotation") "glaze/rotation" :=
    ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  rw [expand_eq]
  unfold rotation.Rotation.expand
  simp only [lift, bind_tc_ok, Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter]
  generalize ha : (core.num.U64.to_le_bytes (UScalar.cast .U64 i)).to_slice = a
  generalize hb : (core.num.U64.to_le_bytes (UScalar.cast .U64 k)).to_slice = b
  have ea : bytes a.val = eight i.val := by rw [← ha, to_slice_val, eight_bytes]
  have eb' : bytes b.val = eight k.val := by rw [← hb, to_slice_val, eight_bytes]
  have la : a.val.length = 8 := by rw [← ha]; simp
  have lb : b.val.length = 8 := by rw [← hb]; simp
  have ps : parts [s, a, b] = [bytes s.val, eight i.val, eight k.val] := by simp [parts, ea, eb']
  refine Runs.step ?_; step as ⟨n, _⟩
  refine Runs.step (spec_mono (tag_spec hw [s, a, b] (by simp [hs', la, lb]) (by simp) _ rfl) fun tag et => ?_)
  refine Runs.step (spec_mono (draw_new_spec nm _ (by simp [hs', la, lb])) fun d g => ?_)
  refine Runs.step ?_; step as ⟨scale, es⟩
  rw [to_slice_val, show (Array.make 3#usize [s, a, b]).val = [s, a, b] from rfl, ps] at g
  refine Runs.map (made_runs d g scale (by rw [es, eb, shl128 (by norm_num)]; norm_num) _ _ _ ⟨rfl, rfl, rfl⟩) ?_
  rintro ⟨v, q, z⟩ p - ⟨h1, h2, h3⟩
  simp only [uncurry_apply_pair, spec_ok, rotOf]
  rw [et, ps]
  exact congr (congr (congr (congrArg _ h1) h2) h3) rfl

end Refine.Glaze.Rotation
