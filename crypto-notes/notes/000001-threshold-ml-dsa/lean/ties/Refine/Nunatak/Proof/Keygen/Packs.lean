import Refine.Nunatak.Proof.Keygen.Words
import Refine.Nunatak.Proof.Bits
import Refine.Mldsa.Proof.Pack
/-! # Values modulo q at 23 bits -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

/-- The bytes of block p. -/
def block (f : ℕ → Fq) (p : ℕ) : Bytes := bitPack 23 fun j : Fin 256 => (f (256 * p + j)).val
theorem packQ_blocks (m : ℕ) (v : Fin (m * 256) → Fq) (f : ℕ → Fq) (e : ∀ i : Fin (m * 256), f i.val = v i) :
    packQ v = (List.range m).flatMap (block f) := by
  rw [packQ, ← Fips204.flatMap_bitPack 23 (fun i => (v i).val) fun i => (ZMod.val_lt _).trans (by decide),
    ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun i _ => congrArg _ (funext fun k => ?_)
  show (v _).val = (f _).val
  rw [← e]; congr 2
  simp [finProdFinEquiv]; ring
theorem packQ_blocks' {n : ℕ} (m : ℕ) (h : n = m * 256) (v : Fin n → Fq) (f : ℕ → Fq) (e : ∀ i : Fin n, f i.val = v i) :
    packQ v = (List.range m).flatMap (block f) := by subst h; exact packQ_blocks m v f e
theorem pack_pair (s : ModPair) : packQ s.1 ++ packQ s.2 = packQ (pairVals s) := by
  have e : packQ (pairVals s) = (List.range 11).flatMap (block (coeff s)) :=
    packQ_blocks' 11 (by norm_num) _ (coeff s) fun _ => rfl
  have t (i : Fin (6 * 256)) : coeff s (1280 + i.val) = s.2 i := by
    have := i.2
    rw [coeff, dif_neg (by omega), dif_pos (by omega)]
    exact congrArg s.2 (Fin.ext (by dsimp only; omega))
  rw [e, packQ_blocks 5 s.1 (coeff s) fun i => dif_pos i.2, packQ_blocks 6 s.2 (fun i => coeff s (1280 + i)) t,
    show List.range 11 = List.range 5 ++ (List.range 6).map (5 + ·) from rfl, List.flatMap_append, List.flatMap_map]
  have b (p : ℕ) : block (fun i => coeff s (1280 + i)) p = block (coeff s) (5 + p) := by
    unfold block
    simp only [show ∀ j, 1280 + (256 * p + j) = 256 * (5 + p) + j from fun j => by omega]
  simp only [funext b]
theorem copy_block (values : Slice U32) (poly : Mldsa.Poly) (p : Usize) (h : 256 * (p.val + 1) ≤ values.val.length) :
    nunatak.keygen.pack_loop0_loop0 ⟨0#usize, 256#usize⟩ values poly p ⦃ r => ∀ j < 256, r.val[j]! = values.val[256 * p.val + j]! ⦄ := by
  unfold nunatak.keygen.pack_loop0_loop0
  refine spec_mono (fill_loop _ (fun j (w : U32) => w = values.val[256 * p.val + j]!) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r h j hj => h.1 j (by simp) hj
  · intro j it it' x _ hj e _ _
    have hj : j.val < 256 := hj
    have := values.property
    simp only [nunatak.keygen.pack_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with at_slice as ⟨w, hw⟩
    step as ⟨a, ha⟩
    rw [ha, hw, hi1, hi]
  · intro it it' x e; simp [nunatak.keygen.pack_loop0_loop0.body, e]
theorem pack_has {n : ℕ} (values : Slice U32) (out : alloc.vec.Vec U8) {f : ℕ → Fq} (h : Has values.val n f)
    (hm : out.val.length + n / 256 * 736 ≤ Usize.max) :
    nunatak.keygen.pack values out ⦃ r => bytes r.val = bytes out.val ++ (List.range (n / 256)).flatMap (block f) ⦄ := by
  unfold nunatak.keygen.pack nunatak.keygen.pack_loop0
  have l := h.1
  step as ⟨m, hm'⟩
  have em : m.val = n / 256 := by rw [hm']; simp [l]
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U8 × Mldsa.Poly × Std.Array U8 736#usize) =>
    bytes z.1.val = bytes out.val ++ (List.range k).flatMap (block f) ∧ z.1.val.length = out.val.length + k * 736)
    (fun z => bytes z.1.val = bytes out.val ++ (List.range (n / 256)).flatMap (block f)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro p it it' ⟨o, poly, b⟩ hp e ⟨h1, h2⟩
    dsimp only at h1 h2
    have hp : p.val < n / 256 := em ▸ hp
    simp only [nunatak.keygen.pack_loop0.body, e, bind_tc_ok]
    refine spec_bind (copy_block values poly p (by omega)) fun w hw => ?_
    step as ⟨s, back, es, eb⟩
    have ls : s.val.length = 736 := by rw [es]; simp
    have cell (j : ℕ) (hj : j < 256) := h.2 (256 * p.val + j) (by omega)
    refine spec_bind (Mldsa.pack_spec w 23#u32 s 0#usize (by decide) (by decide)
      (fun j hj => by rw [hw j hj]; exact (cell j hj).1.trans (by decide)) (by simp [ls])) fun s1 h3 => ?_
    have e1 : bytes s1.val = block f p.val := by
      have bl : Fips204.bitlen (2 ^ 23 - 1) = 23 := by decide
      have hr (j : Fin 256) : (Mldsa.ri w)[j].toNat = (f (256 * p.val + j)).val := by
        simp only [Mldsa.ri, Fin.getElem_fin, Vector.getElem_ofFn, Int.toNat_natCast]
        rw [hw j j.2]; exact val_of_cast (cell j j.2).1 (cell j j.2).2
      have w1 := h3.1
      rw [show (23#u32 : U32).val = 23 from rfl, Fips204.simpleBitPack_eq _ _ fun j => by
        rw [hr, bl]; exact (ZMod.val_lt _).trans (by decide), bl] at w1
      simp only [hr] at w1
      rw [w1, List.drop_eq_nil_of_le (by simp [ls])]; simp [block]
    have l1 : s1.val.length = 736 := by simpa [block] using congrArg List.length e1
    have e2 : (back s1).val = s1.val := by rw [eb]; exact Array.from_slice_val _ _ l1
    step as ⟨s2, es2⟩
    have e3 : s2.val = s1.val := by rw [es2, ← e2]; simp
    have : (p.val + 1) * 736 ≤ n / 256 * 736 := Nat.mul_le_mul_right _ hp
    refine spec_bind (extend_spec o s2 (by rw [e3, l1]; omega)) fun o' ho => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · dsimp only; rw [ho, bytes_append, h1, e3, e1, List.range_succ]; simp
    · dsimp only; rw [ho, List.length_append, h2, e3, l1]; ring
  · rintro it it' ⟨o, poly, b⟩ e ⟨h1, -⟩
    simp only [nunatak.keygen.pack_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, em ▸ h1⟩
  · rintro ⟨o, poly, b⟩ hz
    dsimp only at hz ⊢
    step*
theorem pack_spec {n : ℕ} (values : Slice U32) (out : alloc.vec.Vec U8) {v : Fin n → Fq} (h : Below q values.val v)
    (hn : 256 ∣ n) (hm : out.val.length + n / 256 * 736 ≤ Usize.max) :
    nunatak.keygen.pack values out ⦃ r => bytes r.val = bytes out.val ++ packQ v ⦄ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m * 256 := ⟨n / 256, (Nat.div_mul_cancel hn).symm⟩
  let f (i : ℕ) : Fq := if c : i < m * 256 then v ⟨i, c⟩ else 0
  have e (i : Fin (m * 256)) : f i.val = v i := dif_pos i.2
  refine spec_mono (pack_has values out (has_of_below h e) hm) fun r hr => ?_
  rw [hr, packQ_blocks m v f e, Nat.mul_div_cancel _ (by decide)]

theorem number_drop (x : Bytes) (a : ℕ) : number (x.drop a) = number x / 256 ^ a := by
  by_cases h : a ≤ x.length
  · conv_rhs => rw [← List.take_append_drop a x, number_append, List.length_take, min_eq_left h]
    have := number_lt (x.take a)
    rw [List.length_take, min_eq_left h] at this
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]
  · rw [List.drop_eq_nil_of_le (by omega), Nat.div_eq_of_lt ((number_lt x).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl
theorem number_take (x : Bytes) (n : ℕ) (h : n ≤ x.length) : number (x.take n) = number x % 256 ^ n := by
  conv_rhs => rw [← List.take_append_drop n x, number_append, List.length_take, min_eq_left h]
  have := number_lt (x.take n)
  rw [List.length_take, min_eq_left h] at this
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
theorem bits_block (x : Bytes) (p j : ℕ) (hj : j < 256) (h : 736 * (p + 1) ≤ x.length) :
    number (Fips204.part x (736 * p) 736) / 2 ^ (23 * j) % 2 ^ 23 = bitsAt 23 x 0 (256 * p + j) := by
  have c (k : ℕ) : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; rfl
  rw [Fips204.part, number_take _ _ (by simp; omega), c, window_mod _ _ _ _ (by omega), number_drop, c, bitsAt,
    List.drop_zero, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring
theorem unpack_block (x : Bytes) (p : ℕ) (out : alloc.vec.Vec U32) (above : U32) (poly : Mldsa.Poly) (hp : p < 2 ^ 12)
    (hw : ∀ j < 256, (poly.val[j]!).val = bitsAt 23 x 0 (256 * p + j))
    (h : out.val.length = 256 * p ∧ (∀ i < 256 * p, (out.val[i]!).val = bitsAt 23 x 0 i) ∧
      (above.val = 0 ↔ ∀ i < 256 * p, bitsAt 23 x 0 i < q)) :
    nunatak.keygen.unpack_loop0_loop0 ⟨0#usize, 256#usize⟩ out above poly ⦃ o a => o.val.length = 256 * (p + 1) ∧
      (∀ i < 256 * (p + 1), (o.val[i]!).val = bitsAt 23 x 0 i) ∧ (a.val = 0 ↔ ∀ i < 256 * (p + 1), bitsAt 23 x 0 i < q) ⦄ := by
  unfold nunatak.keygen.unpack_loop0_loop0
  have big := usize_big
  have hq := Mldsa.q_val
  have hQ := Mldsa.Q_val
  refine index_loop _ (fun k (z : alloc.vec.Vec U32 × U32) => z.1.val.length = 256 * p + k ∧
    (∀ i < 256 * p + k, (z.1.val[i]!).val = bitsAt 23 x 0 i) ∧ (z.2.val = 0 ↔ ∀ i < 256 * p + k, bitsAt 23 x 0 i < q))
    _ _ _ _ (by simp) h ?_ ?_
  · rintro j it it' ⟨o, a⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hj : j.val < 256 := hj
    simp only [nunatak.keygen.unpack_loop0_loop0.body, e, bind_tc_ok, Std.lift]
    step as ⟨i, hi⟩
    step with at_array as ⟨y, hy⟩
    step as ⟨t, ht⟩
    have ey : y.val = bitsAt 23 x 0 (256 * p + j.val) := hy ▸ hw j hj
    have ly : y.val < 2 ^ 23 := ey ▸ bitsAt_lt ..
    have et : t.val = if i.val < y.val then 1 else 0 :=
      ht.trans (Scalar.top_of_sub (k := 31) rfl (by omega) (by omega))
    step with at_array as ⟨y', hy'⟩
    step as ⟨o', ho⟩
    refine ⟨_, rfl, by simp [ho, h1]; omega, fun k hk => ?_, ?_⟩
    · dsimp only
      by_cases c : k < 256 * p + j.val
      · rw [← h2 k c, ho]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h1 ▸ c)]
      · obtain rfl : k = o.val.length := by omega
        rw [ho, h1, ← ey, hy, ← hy', ← h1]; simp
    · dsimp only
      rw [UScalar.val_or, Nat.or_eq_zero_iff, h3, ← Nat.add_assoc, Nat.forall_lt_succ_right, ← ey, et]
      split <;> simp <;> omega
  · rintro it it' ⟨o, a⟩ e h
    simp only [nunatak.keygen.unpack_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem unpack_spec (n : ℕ) (x : Slice U8) (count : Usize) (hc : count.val = n) (hn : 256 ∣ n) (h : n ≤ 2 ^ 20) :
    nunatak.keygen.unpack x count ⦃ r => Gives r (if x.val.length = n / 256 * 736 then
      (unpackQ n (bytes x.val) 0).elim (.error .Malformed) .ok else .error .Malformed) fun y v => Below q y.val v ⦄ := by
  unfold nunatak.keygen.unpack nunatak.keygen.unpack_loop0
  step as ⟨m, hm⟩
  rw [hc] at hm
  split
  · rename_i c
    rw [spec_ok, if_neg (by scalar_tac)]; rfl
  rename_i c
  have l : x.val.length = n / 256 * 736 := by scalar_tac
  step as ⟨k, hk⟩
  rw [hc] at hk
  have P := PACKED_val
  have big := usize_big
  refine spec_bind (index_loop _ (fun p (z : alloc.vec.Vec U32 × U32) => z.1.val.length = 256 * p ∧
    (∀ i < 256 * p, (z.1.val[i]!).val = bitsAt 23 (bytes x.val) 0 i) ∧ (z.2.val = 0 ↔ ∀ i < 256 * p, bitsAt 23 (bytes x.val) 0 i < q))
    (fun z => z.1.val.length = n ∧ (∀ i < n, (z.1.val[i]!).val = bitsAt 23 (bytes x.val) 0 i) ∧
      (z.2.val = 0 ↔ ∀ i < n, bitsAt 23 (bytes x.val) 0 i < q)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro p it it' ⟨o, a⟩ hp e h'
    have hp : p.val < n / 256 := hk ▸ hp
    simp only [nunatak.keygen.unpack_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [P] at hi
    refine spec_bind (Mldsa.unpack_spec x i 23#u32 (by decide) (by decide) (by simp only [show (23#u32 : U32).val = 23 from rfl]; omega)) ?_
    rintro w ⟨-, hw⟩
    refine spec_bind (unpack_block (bytes x.val) p.val o a w (by omega) (fun j hj => ?_) h') ?_
    · have := congrArg (·[(⟨j, hj⟩ : Fin 256)]) hw
      simp only [Fips204.simpleBitUnpack_get, show (23#u32 : U32).val = 23 from rfl,
        show Fips204.bitlen (2 ^ 23 - 1) = 23 by decide, hi] at this
      have b := bits_block (bytes x.val) p.val j hj (by rw [bytes_length]; omega)
      simp only [Mldsa.ri, Fin.getElem_fin, Vector.getElem_ofFn, Nat.cast_inj] at this
      exact this.trans b
    · rintro ⟨o', a'⟩ h''
      step
      exact ⟨_, rfl, h''⟩
  · rintro it it' ⟨o, a⟩ e h'
    simp only [nunatak.keygen.unpack_loop0.body, e, bind_tc_ok, spec_ok]
    rw [hk, Nat.mul_div_cancel' hn] at h'
    exact ⟨_, rfl, h'⟩
  · rintro ⟨o, a⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    step as ⟨z, hz⟩
    rw [if_pos l, unpackQ]
    split
    · rename_i c
      have := h3.1 (by scalar_tac)
      rw [spec_ok, if_pos this]
      exact below_iff.2 ⟨h1, fun i => (h2 i i.2).trans (ZMod.val_cast_of_lt (this i i.2)).symm⟩
    · rename_i c
      rw [if_neg fun w => c (by have := h3.2 w; scalar_tac)]
      step*
      all_goals rfl

end Refine.Nunatak.Keygen
