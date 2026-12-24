import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Params
import Refine.Mldsa.Proof.Pack
import Fips204.Proof.Sample
/-! # The samplers on secret seeds -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust
open Rust.Scalar

/-! ## Half-bytes below a limit -/

/-- The masked write puts the value into place gap and leaves the other places. -/
theorem keep_below_loop_spec (kept : Array U8 256#usize) (value gap : U8) :
    sample.keep_below_loop ⟨0#usize, 256#usize⟩ kept value gap ⦃ k => ∀ j < 256,
      (k.val[j]!).val = (kept.val[j]!).val ||| if j = gap.val then value.val else 0 ⦄ := by
  unfold sample.keep_below_loop
  refine range_loop _ 256 (fun m (s : Array U8 256#usize × U8) => (s.2.val + m) % 256 = gap.val ∧ ∀ j < 256,
    (s.1.val[j]!).val = (kept.val[j]!).val ||| if j < m ∧ j = gap.val then value.val else 0) _ _ _ rfl (by simp)
    ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨k, g⟩ hi e ⟨hg, hk⟩
    dsimp only at hg hk ⊢
    unfold sample.keep_below_loop.body
    simp only [e, lift, bind_tc_ok]
    step with read_spec as ⟨x, ex⟩
    step as ⟨k1, ek⟩
    have gl : g.val < 256 := by scalar_tac
    have m : Mask (core.num.U8.wrapping_sub 0#u8 (UScalar.cast_fromBool .U8 (decide (g = 0#u8)))) (i.val = gap.val) := by
      refine mask_of_neg rfl ?_
      by_cases c : g = 0#u8
      · rw [if_pos (by subst c; simp at hg; omega)]; simp [c]
      · rw [if_neg (by have : g.val ≠ 0 := fun h => c (by scalar_tac); omega)]; simp [c]
    refine ⟨_, rfl, ?_, fun j hj => ?_⟩ <;> dsimp only
    · rw [core.num.U8.wrapping_sub_val_eq, size_eq]; simp; omega
    · rw [ek, set_get _ _ _ _ hi]
      split_ifs with c c' c'
      · rw [UScalar.val_or, m.and_right, ex, hk _ hi, if_neg (by omega), if_pos (by omega), Nat.or_zero, c]
      · rw [UScalar.val_or, m.and_right, ex, hk _ hi, if_neg (by omega), if_neg (by omega), Nat.or_zero, c]
      · rw [hk j hj, if_pos (by omega)]
      · rw [hk j hj, if_neg (by omega)]
  · rintro it ⟨k, g⟩ e ⟨-, hk⟩
    dsimp only at hk ⊢
    unfold sample.keep_below_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨k, rfl, fun j hj => by rw [hk j hj]; simp [hj]⟩
/-- kept holds the first 256 values of L, with zeros after them, and count is the length of L. -/
def HoldsKept (kept : Array U8 256#usize) (count : U32) (L : List ℕ) : Prop :=
  count.val = L.length ∧ ∀ j < 256, (kept.val[j]!).val = L.getD j 0
theorem keep_below_spec {L : List ℕ} (kept : Array U8 256#usize) (count : U32) (b : U8) (limit : U32) (h : HoldsKept kept count L)
    (hL : L.length < 2 ^ 31) (hl : limit.val < 2 ^ 31) :
    sample.keep_below kept count b limit ⦃ c k => HoldsKept k c (L ++ [b.val].filter (· < limit.val)) ⦄ := by
  obtain ⟨hc, hk⟩ := h
  have eb : (UScalar.cast .U32 b).val = b.val := by scalar_tac
  unfold sample.keep_below
  simp only [lift, bind_tc_ok]
  step as ⟨good, eg, _⟩
  step as ⟨room, er, _⟩
  have eg : good.val = if b.val < limit.val then 1 else 0 :=
    eg.trans (eb ▸ top_of_sub (k := 31) rfl (by scalar_tac) hl)
  have er : room.val = if count.val < 256 then 1 else 0 := er.trans (top_of_sub (k := 31) rfl (hc ▸ hL) (by simp))
  have m : Mask (core.num.U8.wrapping_sub 0#u8 (UScalar.cast .U8 (good &&& room))) (b.val < limit.val ∧ count.val < 256) := by
    refine mask_of_neg rfl ?_
    rw [UScalar.cast_val_eq, UScalar.val_and, eg, er]
    split_ifs <;> first | rfl | omega
  step with keep_below_loop_spec as ⟨k, ek⟩
  have eg2 : (UScalar.cast .U8 count).val = L.length % 256 := by rw [UScalar.cast_val_eq, hc]; rfl
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, size32, eg, hc, List.filter_cons, List.length_append]
    by_cases b.val < limit.val <;> simp [*] <;> omega
  · rw [ek j hj, hk j hj, m.and_right, eg2, hc]
    rcases lt_trichotomy j L.length with c | c | c
    · rw [List.getD_append _ _ _ _ c]
      split_ifs <;> first | omega | exact Nat.or_zero _
    · subst c
      rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_eq_default _ _ le_rfl, if_pos (by omega)]
      by_cases b.val < limit.val <;> simp [*]
    · rw [List.getD_eq_default _ _ c.le, if_neg (by omega), List.getD_eq_default]; · rfl
      have := List.length_filter_le (fun x => decide (x < limit.val)) [b.val]
      rw [List.length_append]; simp only [List.length_singleton] at this; omega
/-- The half-bytes of z that are below the limit, the low half of a byte first. -/
def halvesBelow (limit : ℕ) (z : Bytes) : List ℕ := z.flatMap fun x => [x.val % 16, x.val / 16].filter (· < limit)
theorem bounded_loop0_spec (z : Array U8 481#usize) (limit : U32) (hl : limit.val < 2 ^ 31) :
    sample.bounded_loop0 ⟨0#usize, sample.BOUNDED_BYTES⟩ z limit (Array.repeat 256#usize 0#u8) 0#u32 ⦃ k c =>
      HoldsKept k c (halvesBelow limit.val (bytes z.val)) ⦄ := by
  unfold sample.bounded_loop0
  have zl : z.val.length = 481 := z.property
  refine range_loop _ 481 (fun m (s : Array U8 256#usize × U32) => s.2.val ≤ 2 * m ∧
    HoldsKept s.1 s.2 (halvesBelow limit.val (bytes (z.val.take m)))) _ _ _ (by simp [sample.BOUNDED_BYTES]) (by simp)
    ⟨by simp, rfl, fun j hj => by
      rw [Array.repeat_val, getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨k, c⟩ hi e ⟨hc, h⟩
    dsimp only at hc h ⊢
    unfold sample.bounded_loop0.body
    simp only [e, lift, bind_tc_ok]
    step as ⟨x, ex⟩
    have len (L : List ℕ) (a : ℕ) : (L ++ [a].filter (· < limit.val)).length ≤ L.length + 1 := by
      rw [List.length_append]; exact Nat.add_le_add_left (List.length_filter_le _ _) _
    have l0 := h.1
    apply spec_bind (keep_below_spec k c _ limit h (by omega) hl)
    rintro ⟨c1, k1⟩ h1
    have l1 := h1.1.le.trans (len ..)
    step as ⟨x', ex'⟩
    obtain rfl : x' = x := ex'.trans ex.symm
    step as ⟨y, ey, _⟩
    apply spec_bind (keep_below_spec k1 c1 _ limit h1 (by have := len (halvesBelow limit.val (bytes (z.val.take i.val))) (x' &&& 15#u8).val; omega) hl)
    rintro ⟨c2, k2⟩ h2
    have l2 := h2.1.le.trans (len ..)
    rw [← h1.1] at l2
    refine (spec_ok _).2 ⟨_, rfl, by dsimp only at *; omega, ?_⟩
    rw [and_low (k := 4) rfl, ey, Nat.shiftRight_eq_div_pow] at h2
    rw [List.take_succ_eq_append_getElem (by omega), ← ex, bytes_append, halvesBelow, List.flatMap_append]
    simpa [halvesBelow, ← List.filter_append] using h2
  · rintro it ⟨k, c⟩ e ⟨-, h⟩
    unfold sample.bounded_loop0.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le zl.le] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The coefficient that a kept half-byte gives. -/
def coeffOf (eta x : ℕ) : ℤ := if eta = 2 then 2 - (x % 5 : ℕ) else 4 - x
theorem halvesBelow_map {P : Fips204.Params} (h : P.eta = 2 ∨ P.eta = 4) (z : Bytes) :
    (z.flatMap fun x => [x.val % 16, x.val / 16].filterMap (coeffFromHalfByte P)) =
      (halvesBelow (if P.eta = 2 then 15 else 9) z).map (coeffOf P.eta) := by
  have one (l : List ℕ) : l.filterMap (coeffFromHalfByte P) = (l.filter (· < if P.eta = 2 then 15 else 9)).map (coeffOf P.eta) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.filterMap_cons, List.filter_cons, ih]
      rcases h with h | h <;> simp only [coeffFromHalfByte, h] <;> split_ifs <;> simp_all [coeffOf] <;> omega
  simp only [one, halvesBelow, List.map_flatMap]
theorem coefficient_spec (eta b : U32) (hb : b.val < 256) :
    sample.coefficient eta b ⦃ r => r.val < q ∧ (r.val : Fq) = (coeffOf eta.val b.val : ℤ) ⦄ := by
  unfold sample.coefficient coeffOf
  split
  · rw [if_pos (by scalar_tac)]
    simp only [lift, bind_tc_ok]
    step as ⟨x, ex, _⟩
    have e : (core.num.U32.wrapping_sub b (core.num.U32.wrapping_mul x 5#u32)).val = b.val % 5 := by
      simp only [core.num.U32.wrapping_sub, core.num.U32.wrapping_mul, UScalar.wrapping_sub_val_eq, UScalar.wrapping_mul_val_eq,
        size32, Nat.shiftRight_eq_div_pow] at ex ⊢
      simp at ex ⊢
      rw [Nat.mod_eq_of_lt (by omega)] at ex
      obtain ex : x.val = b.val / 5 := by omega
      rw [Nat.mod_eq_of_lt (a := x.val * 5) (by omega), show b.val + (4294967296 - x.val * 5) = b.val % 5 + 4294967296 by omega,
        Nat.add_mod_right]; omega
    refine spec_mono (sub_spec _ _ (by decide) (by rw [e, q_val]; omega)) fun r h => ⟨h.1, ?_⟩
    rw [h.2, e]; push_cast; rfl
  · rw [if_neg (by scalar_tac)]
    refine spec_mono (sub_spec _ _ (by decide) (by rw [q_val]; omega)) fun r h => ⟨h.1, ?_⟩
    rw [h.2]; push_cast; rfl
theorem bounded_loop1_spec (eta : U32) (kept : Array U8 256#usize) (a : Poly) :
    sample.bounded_loop1 ⟨0#usize, 256#usize⟩ eta kept a ⦃ r => ∀ j < 256,
      (r.val[j]!).val < q ∧ fv r j = (coeffOf eta.val (kept.val[j]!).val : ℤ) ⦄ := by
  unfold sample.bounded_loop1
  refine spec_mono (fill_loop _ (fun j (x : U32) => x.val < q ∧ (x.val : Fq) = (coeffOf eta.val (kept.val[j]!).val : ℤ)) _ _ _
    (by simp) (by simp) ?_ ?_) fun v h j hj => h.1 j (by simp) hj
  · intro j it it' v _ hj e _ _
    dsimp only
    unfold sample.bounded_loop1.body
    simp only [e, lift, bind_tc_ok]
    step with read_spec as ⟨x, ex⟩
    step with coefficient_spec as ⟨r, r1, r2⟩
    step as ⟨v1, ev⟩
    exact ⟨r, r1, by rw [r2, ← ex, show (UScalar.cast .U32 x).val = x.val by scalar_tac], by rw [ev]⟩
  · intro it it' v e
    dsimp only
    unfold sample.bounded_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
/-- The two low bytes of n. -/
theorem bytes_two (n m : U32) (h : m.val = n.val >>> 8) :
    bytes (Array.make 2#usize [UScalar.cast .U8 n, UScalar.cast .U8 m]).to_slice.val = integerToBytes n.val 2 := by
  rw [integerToBytes_two, show n.val / 256 = m.val by rw [h, Nat.shiftRight_eq_div_pow]]; rfl

/-- The words of bounded are the coefficients of the kept half-bytes, padded with the half-byte 0, and the flag says that
at least 256 were kept. -/
theorem bounded_words (P : Fips204.Params) (eta : U32) (rho : Array U8 64#usize) (n : U32) (he : eta.val = P.eta)
    (hn : n.val < 2 ^ 16) :
    sample.bounded eta rho n ⦃ a b => (∀ j < 256, (a.val[j]!).val < q ∧ fv a j = (coeffOf P.eta
      ((halvesBelow (if P.eta = 2 then 15 else 9) (real.h (bytes rho.val ++ integerToBytes n.val 2) 481)).getD j 0) : ℤ)) ∧
      (b = true ↔ 256 ≤ (halvesBelow (if P.eta = 2 then 15 else 9) (real.h (bytes rho.val ++ integerToBytes n.val 2) 481)).length) ⦄ := by
  unfold sample.bounded
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step
  step as ⟨x, hx⟩
  step as ⟨x1, h1⟩
  step as ⟨m, em, _⟩
  step as ⟨x2, h2⟩
  step as ⟨s, hs⟩
  step as ⟨_, z, zl, ez, _⟩
  generalize Array.repeat 481#usize 0#u8 = z0 at *
  have l0 : z0.to_slice.val.length = 481 := by rw [to_slice_val]; exact z0.property
  rw [l0] at zl
  rw [bytes_two n m em, List.nil_append, to_slice_val, l0, read_h] at ez
  apply spec_bind (Pₘ := fun r : Array U8 481#usize × U32 => r.1.val = z.val ∧ r.2.val = if P.eta = 2 then 15 else 9)
  · split
    · exact (spec_ok _).2 ⟨Array.from_slice_val _ _ zl, by rw [if_pos (by scalar_tac)]; rfl⟩
    · exact (spec_ok _).2 ⟨Array.from_slice_val _ _ zl, by rw [if_neg (by scalar_tac)]; rfl⟩
  rintro ⟨y, limit⟩ ⟨ey, el⟩
  dsimp only at ey el
  apply spec_bind (bounded_loop0_spec y limit (by rw [el]; split_ifs <;> norm_num))
  rintro ⟨k, c⟩ ⟨hc, hk⟩
  apply spec_bind (bounded_loop1_spec eta k _)
  intro a ha
  rw [ey, ez, el] at hc hk
  refine (spec_ok _).2 ⟨fun j hj => ⟨(ha j hj).1, by rw [(ha j hj).2, hk j hj, he]⟩, ?_⟩
  rw [← hc]
  constructor <;> intro x <;> simp at x ⊢ <;> scalar_tac
@[step] theorem bounded_spec (P : Fips204.Params) (eta : U32) (rho : Array U8 64#usize) (n : U32) (he : eta.val = P.eta)
    (h : P.eta = 2 ∨ P.eta = 4) (hn : n.val < 2 ^ 16) :
    sample.bounded eta rho n ⦃ a b => Red a ∧
      (b = true ↔ (rejBoundedPoly P real used (bytes rho.val ++ integerToBytes n.val 2)).isSome) ∧
      ∀ x ∈ rejBoundedPoly P real used (bytes rho.val ++ integerToBytes n.val 2), rq a = toRq x ⦄ := by
  refine spec_mono (bounded_words P eta rho n he hn) ?_
  rintro ⟨a, c⟩ ⟨ha, hc⟩
  rw [rejBoundedPoly, halvesBelow_map h, show used.bounded = 481 from rfl]
  generalize halvesBelow _ _ = L at ha hc ⊢
  refine ⟨fun j hj => (ha j hj).1, ?_, fun v hv => rq_ext fun j => ?_⟩
  · rw [hc, first256, List.length_map]
    split_ifs <;> simp [*]
  · obtain ⟨l, e⟩ := (first256_eq_some _ _).1 hv
    have hj : j.val < L.length := j.isLt.trans_le (by simpa using l)
    show _ = (toRq v)[j.val]
    rw [(ha j j.isLt).2, toRq, Vector.getElem_map, show v[j.val] = _ from e j,
      List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]

/-! ## Vectors, one polynomial at a time -/

/-- t is s with its first n places written, and place r meets P r. -/
def RowsWritten (P : ℕ → Poly → Prop) (s : List Poly) (n : ℕ) (t : List Poly) : Prop :=
  t.length = s.length ∧ (∀ r < n, P r t[r]!) ∧ ∀ j, n ≤ j → t[j]! = s[j]!
theorem RowsWritten.start {P s} : RowsWritten P s 0 s := ⟨rfl, by simp, fun _ _ => rfl⟩
theorem RowsWritten.set {P s n t a} (h : RowsWritten P s n t) (hn : n < s.length) (ha : P n a) : RowsWritten P s (n + 1) (t.set n a) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, fun r hr => ?_, fun j hj => ?_⟩
  · by_cases c : r = n
    · subst c; simp_lists; exact ha
    · have := h2 r (by omega); simp_lists at this ⊢; exact this
  · simp_lists; exact h3 j (by omega)
theorem RowsWritten.same {P s n t} (h : RowsWritten P s n t) : SameFrom n t s := sameFrom_of h.1 fun j hj _ => h.2.2 j hj
theorem every_isSome {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → Option α) : (every f).isSome ↔ ∀ i, (f i).isSome := by
  simp only [every]
  split_ifs with h <;> simp only [Vector.all_eq_true, Vector.getElem_ofFn] at h
  · exact iff_of_true rfl fun i => h i i.isLt
  · exact iff_of_false (by simp) fun e => h fun i hi => e ⟨i, hi⟩
/-- A loop that writes a sampled polynomial at each turn and clears a flag where the sampler f passed its bound. -/
theorem rows_loop (body : Span × Slice Poly × Bool → Result (ControlFlow (Span × Slice Poly × Bool) (Slice Poly × Bool)))
    (f : ℕ → Option R) {n : ℕ} (m : Usize) (hm : m.val = n) (s : Slice Poly) (g : Bool) (hn : n ≤ s.val.length)
    (hs : ∀ (i : Usize) it it' (t : Slice Poly) b, i.val < n → nextOf it = ok (some i, it') → i.val < t.val.length →
      body (it, t, b) ⦃ r => ∃ a c, r = .cont (it', t.set i a, b && c) ∧ Red a ∧ (c = true ↔ (f i.val).isSome) ∧
        ∀ x ∈ f i.val, rq a = toRq x ⦄)
    (hd : ∀ it it' t b, nextOf it = ok (none, it') → body (it, t, b) ⦃ r => r = .done (t, b) ⦄) :
    loop body (⟨0#usize, m⟩, s, g) ⦃ t b => AllRed t.val n ∧ SameFrom n t.val s.val ∧
      (b = true ↔ g = true ∧ (every fun i : Fin n => f i).isSome) ∧ ∀ v ∈ every fun i : Fin n => f i, vq t.val n = modq v ⦄ := by
  subst hm
  refine index_loop body (fun k x => RowsWritten (fun r a => Red a ∧ ∀ x ∈ f r, rq a = toRq x) s.val k x.1.val ∧
    (x.2 = true ↔ g = true ∧ ∀ r < k, (f r).isSome)) _ _ _ _ (by simp) ⟨RowsWritten.start, by simp⟩ ?_ ?_
  · rintro i it it' ⟨t, b⟩ hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' t b hi e (h1.1 ▸ hi.trans_le hn)) ?_
    rintro _ ⟨a, c, rfl, a1, a2, a3⟩
    refine ⟨_, rfl, by simpa using h1.set (hi.trans_le hn) ⟨a1, a3⟩, ?_⟩
    rw [Bool.and_eq_true, h2, a2, Nat.forall_lt_succ_right, and_assoc]
  · rintro it it' ⟨t, b⟩ e ⟨h1, h2⟩
    refine spec_mono (hd it it' t b e) fun _ h => ⟨_, h, ⟨h1.1 ▸ hn, fun i hi => (h1.2.1 i hi).1⟩, h1.same, ?_,
      fun v hv => vq_ext fun i hi => ?_⟩
    · rw [every_isSome]; exact h2.trans (and_congr_right' ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩)
    · rw [modq, Vector.getElem_map]; exact (h1.2.1 i hi).2 _ ((every_eq_some _ _).1 hv ⟨i, hi⟩)
@[step] theorem expand_s_spec (set : params.Set) (rho : Array U8 64#usize) (s1 s2 : Slice Poly)
    (h1 : (par set).l ≤ s1.val.length) (h2 : (par set).k ≤ s2.val.length) :
    sample.expand_s set rho s1 s2 ⦃ b t1 t2 => AllRed t1.val (par set).l ∧ AllRed t2.val (par set).k ∧
      SameFrom (par set).l t1.val s1.val ∧ SameFrom (par set).k t2.val s2.val ∧
      (b = true ↔ (expandS (par set) real used (bytes rho.val)).isSome) ∧
      ∀ x ∈ expandS (par set) real used (bytes rho.val), vq t1.val _ = modq x.1 ∧ vq t2.val _ = modq x.2 ⦄ := by
  have he : (par set).eta = 2 ∨ (par set).eta = 4 := by cases set <;> decide
  have hs : (par set).k ≤ 8 ∧ (par set).l ≤ 7 := by cases set <;> decide
  unfold sample.expand_s sample.expand_s_loop0 sample.expand_s_loop1
  step as ⟨p, hp⟩
  apply spec_bind (rows_loop _ (fun r => rejBoundedPoly (par set) real used (bytes rho.val ++ integerToBytes r 2)) _ hp.l s1 true h1 ?_ ?_)
  rintro ⟨t1, b1⟩ ⟨a1, a2, a3, a4⟩
  apply spec_bind (rows_loop _ (fun r => rejBoundedPoly (par set) real used (bytes rho.val ++ integerToBytes (r + (par set).l) 2))
    _ hp.k s2 b1 h2 ?_ ?_)
  · rintro ⟨t2, b2⟩ ⟨c1, c2, c3, c4⟩
    refine (spec_ok _).2 ⟨a1, c1, a2, c2, ?_⟩
    rw [c3, a3, expandS]
    generalize every (α := R) (n := (par set).k) _ = v at c4 ⊢
    generalize every (α := R) _ = u at a4 ⊢
    cases u <;> cases v <;> simp_all
  · intro i it it' t b hi e hl
    dsimp only
    unfold sample.expand_s_loop1.body
    simp only [e, lift, bind_tc_ok]
    have := hp.l
    step as ⟨j, ej⟩
    have ec : (UScalar.cast .U32 j).val = i.val + (par set).l := by scalar_tac
    apply spec_bind (bounded_spec (par set) _ rho _ hp.eta he (by omega))
    rintro ⟨a, c⟩ h
    step as ⟨t', et⟩
    exact ⟨a, c, by rw [et], ec ▸ h⟩
  · intro it it' t b e
    dsimp only
    unfold sample.expand_s_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · intro i it it' t b hi e hl
    dsimp only
    unfold sample.expand_s_loop0.body
    simp only [e, lift, bind_tc_ok]
    have ec : (UScalar.cast .U32 i).val = i.val := by scalar_tac
    apply spec_bind (bounded_spec (par set) _ rho _ hp.eta he (by omega))
    rintro ⟨a, c⟩ h
    step as ⟨t', et⟩
    exact ⟨a, c, by rw [et], ec ▸ h⟩
  · intro it it' t b e
    dsimp only
    unfold sample.expand_s_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
@[step] theorem expand_mask_spec (set : params.Set) (rho : Array U8 64#usize) (kappa : U32) (y : Slice Poly)
    (hk : kappa.val + (par set).l ≤ 2 ^ 16) (hy : (par set).l ≤ y.val.length) :
    sample.expand_mask set rho kappa y ⦃ r => AllRed r.val (par set).l ∧
      vq r.val _ = modq (expandMask (par set) real (bytes rho.val) kappa.val) ∧ SameFrom (par set).l r.val y.val ⦄ := by
  have hs : (par set).l ≤ 7 := by cases set <;> decide
  unfold sample.expand_mask sample.expand_mask_loop
  step as ⟨p, hp⟩
  have hb : 1 ≤ p.z_bits.val ∧ p.z_bits.val ≤ 20 ∧ 2 ^ p.z_bits.val = 2 * p.gamma1.val ∧ 0 < p.gamma1.val := by
    rw [hp.z_bits, hp.gamma1]; cases set <;> decide +kernel
  have := hp.l
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step
  refine index_loop _ (fun k (x : Slice Poly × Array U8 640#usize) => RowsWritten (fun r a => Red a ∧ rq a = toRq (bitUnpack
    (real.h (bytes rho.val ++ integerToBytes (kappa.val + r) 2) (32 * p.z_bits.val)) (p.gamma1.val - 1) p.gamma1.val)) y.val k x.1.val)
    _ _ _ _ (by simp) RowsWritten.start ?_ ?_
  · rintro r it it' ⟨t, z⟩ hr e h
    dsimp only at h ⊢
    unfold sample.expand_mask_loop.body
    simp only [e, lift, bind_tc_ok]
    step as ⟨n, en⟩
    step as ⟨x, hx⟩
    step as ⟨x1, h1⟩
    step as ⟨m, em, _⟩
    step as ⟨x2, h2⟩
    step as ⟨s, hs⟩
    step as ⟨c, ec⟩
    step as ⟨s2, back, _, l2, hback⟩
    step as ⟨_, s3, l3, e3, _⟩
    have ec : c.val = 32 * p.z_bits.val := by scalar_tac
    have l2 : s2.val.length = 32 * p.z_bits.val := by scalar_tac
    have en : n.val = kappa.val + r.val := by scalar_tac
    rw [bytes_two n m em, List.nil_append, to_slice_val, l2, read_h, en] at e3
    apply spec_bind (unpack_centred_spec _ _ _ _ hb.1 (by omega) (by omega) (by have := hb.2.1; simp; omega))
    rintro a ⟨a1, a2⟩
    have l := h.1
    step as ⟨t', et⟩
    have e4 : part (bytes (back s3).to_slice.val) (0#usize).val (32 * p.z_bits.val) = bytes s3.val := by
      have zl : z.val.length = 640 := z.property
      rw [to_slice_val, hback, List.setSlice!]
      simp [part, zl, l3, l2, Nat.min_eq_left (show 32 * p.z_bits.val ≤ 640 by omega), List.take_of_length_le]
    rw [e4, e3, show 2 ^ p.z_bits.val - 1 - p.gamma1.val = p.gamma1.val - 1 by omega] at a2
    exact ⟨_, rfl, by simpa [et] using h.set (by omega) ⟨a1, a2⟩⟩
  · rintro it it' ⟨t, z⟩ e h
    dsimp only at h ⊢
    unfold sample.expand_mask_loop.body
    simp only [e, bind_tc_ok]
    rw [hp.l, hp.z_bits, hp.gamma1] at h
    refine (spec_ok _).2 ⟨_, rfl, ⟨h.1 ▸ hy, fun i hi => (h.2.1 i hi).1⟩, vq_ext fun i hi => ?_, h.same⟩
    rw [(h.2.1 i hi).2, modq, Vector.getElem_map, expandMask, Vector.getElem_ofFn]

end Refine.Mldsa
