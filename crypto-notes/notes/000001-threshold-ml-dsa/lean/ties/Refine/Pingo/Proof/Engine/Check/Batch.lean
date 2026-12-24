import Refine.Pingo.Proof.Engine.Check.Weights
/-! # The batch -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
variable (τ : Tower)

theorem flat_at {α β : Type} (l : List α) (f : α → List β) (p : ℕ) (hp : p < l.length) (j : ℕ) (hj : j < (f l[p]).length) :
    (l.flatMap f)[((l.take p).map fun x => (f x).length).sum + j]? = (f l[p])[j]? := by
  conv_lhs => rw [← List.take_append_drop p l, List.drop_eq_getElem_cons hp, List.flatMap_append, List.flatMap_cons]
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, min_self, List.getElem?_append_right (by simp [List.length_flatMap]),
    List.length_flatMap, Nat.add_sub_cancel_left, List.getElem?_append_left hj]
/-- The products before row p. -/
def before (rows : List (Row τ)) (p : ℕ) : ℕ := ((rows.take p).map (·.1.length)).sum
theorem before_succ (rows : List (Row τ)) (p : ℕ) (hp : p < rows.length) : before τ rows (p + 1) = before τ rows p + rows[p].1.length := by
  simp only [before, List.take_succ_eq_append_getElem hp, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton]
theorem before_le (rows : List (Row τ)) (p : ℕ) : before τ rows p ≤ (rows.map (·.1.length)).sum := by
  conv_rhs => rw [← List.take_append_drop p rows, List.map_append, List.sum_append]
  exact Nat.le_add_right ..
def listOf (n : ℕ) (rows : List (Row τ)) (w : ℕ → ℕ → τ.E) : List (τ.E × τ.E) :=
  rows.zipIdx.flatMap fun x => x.1.1.flatMap fun t => (List.range n).map fun a => (w x.2 a * t.1 a, t.2 a)
theorem part_length (n : ℕ) (l : List ((ℕ → τ.E) × (ℕ → τ.E))) (g : (ℕ → τ.E) × (ℕ → τ.E) → ℕ → τ.E × τ.E) :
    (l.flatMap fun t => (List.range n).map (g t)).length = l.length * n := by simp [List.length_flatMap]
theorem sum_lengths (n : ℕ) (l : List (Row τ × ℕ)) (w : ℕ → ℕ → τ.E) :
    (l.map fun x => (x.1.1.flatMap fun t => (List.range n).map fun a => (w x.2 a * t.1 a, t.2 a)).length).sum =
      ((l.map (·.1)).map (·.1.length)).sum * n := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.sum_cons, ih, part_length, List.map_cons, List.map_cons, List.sum_cons, add_mul]
theorem listOf_length (n rows w) : (listOf τ n rows w).length = (rows.map (·.1.length)).sum * n := by
  rw [listOf, List.length_flatMap, sum_lengths, List.zipIdx_map_fst]
theorem listOf_at (n rows w) (p : ℕ) (hp : p < rows.length) (t : ℕ) (ht : t < rows[p].1.length) (a : ℕ) (ha : a < n) :
    (listOf τ n rows w)[before τ rows p * n + (t * n + a)]? = some (w p a * (rows[p].1[t]).1 a, (rows[p].1[t]).2 a) := by
  have e := flat_at rows.zipIdx (fun x => x.1.1.flatMap fun t => (List.range n).map fun a => (w x.2 a * t.1 a, t.2 a)) p (by simpa using hp) (t * n + a)
    (by rw [part_length]; simp; nlinarith)
  rw [sum_lengths, List.map_take, List.zipIdx_map_fst] at e
  have e2 := flat_at rows[p].1 (fun t => (List.range n).map fun a => (w p a * t.1 a, t.2 a)) t ht a (by simpa using ha)
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, List.length_take, min_eq_left ht.le, smul_eq_mul] at e2
  rw [listOf, before, e, List.getElem_zipIdx, zero_add, e2]; simp [ha]

/-- Position i holds the pair v. -/
def Batched (x : check.Vector) (y : alloc.vec.Vec U8) (i : ℕ) (v : τ.E × τ.E) : Prop :=
  planes τ (fun c => (vat x c i).val) = v.1 ∧ τ.byte (y.val[i]!).val = v.2
/-- Position i is as before. -/
def Kept (x x' : check.Vector) (y y' : alloc.vec.Vec U8) (i : ℕ) : Prop := (∀ c < 8, vat x' c i = vat x c i) ∧ y'.val[i]! = y.val[i]!
theorem Batched.kept {τ x x' y y' i v} (h : Batched τ x y i v) (k : Kept x x' y y' i) : Batched τ x' y' i v :=
  ⟨(planes_congr τ fun c hc => by rw [k.1 c hc]).trans h.1, k.2 ▸ h.2⟩
theorem Kept.trans {x x' x'' y y' y'' i} (h : Kept x x' y y' i) (k : Kept x' x'' y' y'' i) : Kept x x'' y y'' i :=
  ⟨fun c hc => (k.1 c hc).trans (h.1 c hc), k.2.trans h.2⟩

variable {τ} (lines : Slice check.Line) (n : Usize) (p : Usize) (hp : p.val < lines.length) {row : Row τ} {N : ℕ} (A : Usize)
  (hl : IsLine τ ((n.val + 63) / 64) n.val lines.val[p.val] row) (hA : A.val + row.1.length * n.val < N) (hN : N < 2 ^ 30)
include hp hl hA hN
set_option maxHeartbeats 400000 in
theorem products_loop (k here : Usize) (hk : 32 ∣ k.val) (hk' : k.val < n.val) (hh : here.val = min 32 (n.val - k.val)) (mul : Std.Array Runs 8#usize)
    {w : ℕ → τ.E} (hw : ∀ c < 8, ∀ i < 32, runAt τ mul.val[c]! i = τ.z ^ c * if i < here.val then w (k.val + i) else 0)
    (x y) (lx : Long x N) (ly : y.length = N) (m : Usize) (hm : m.val = row.1.length) :
    check.Claim.batch_loop1_loop0_loop0 ⟨0#usize, m⟩ lines n x y A p k here mul ⦃ x' y' => Long x' N ∧ y'.length = N ∧
      (∀ t (ht : t < row.1.length) a, k.val ≤ a → a < k.val + here.val → Batched τ x' y' (A.val + (t * n.val + a)) (w a * row.1[t].1 a, row.1[t].2 a)) ∧
      ∀ i, (∀ t < row.1.length, ∀ a, k.val ≤ a → a < k.val + here.val → i ≠ A.val + (t * n.val + a)) → Kept x x' y y' i ⦄ := by
  have big := @usize_big
  have lp := hl.1.length_eq
  unfold check.Claim.batch_loop1_loop0_loop0
  refine index_loop _ (fun q (s : check.Vector × alloc.vec.Vec U8) => Long s.1 N ∧ s.2.length = N ∧
    (∀ t (ht : t < row.1.length) a, t < q → k.val ≤ a → a < k.val + here.val → Batched τ s.1 s.2 (A.val + (t * n.val + a)) (w a * row.1[t].1 a, row.1[t].2 a)) ∧
    ∀ i, (∀ t < row.1.length, ∀ a, k.val ≤ a → a < k.val + here.val → i ≠ A.val + (t * n.val + a)) → Kept x s.1 y s.2 i) _ _ _ _ (by simp)
    ⟨lx, ly, by simp, fun _ _ => ⟨fun _ _ => rfl, rfl⟩⟩ ?_ ?_
  · rintro t it it' ⟨u, v⟩ ht e ⟨i1, i2, i3, i4⟩
    rw [hm] at ht
    dsimp only at i1 i2 i3 i4
    obtain ⟨q1, q2⟩ := hl.1.get (i := t.val) (by omega) ht
    simp only [List.get_eq_getElem] at q1 q2
    have fit : t.val * n.val + n.val ≤ row.1.length * n.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
    simp only [check.Claim.batch_loop1_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨l, h0⟩; subst h0
    step as ⟨a, b, h1⟩
    have hb : b = (lines.val[p.val].products.val[t.val]).2 := by rw [← h1]
    step with wire_masks_spec τ b _ (hb ▸ q2.1) k hk (by omega) as ⟨right, hr⟩
    step as ⟨l, h0⟩; subst h0
    step as ⟨a', b', h2⟩
    have ha : a' = (lines.val[p.val].products.val[t.val]).1 := by rw [← h2]
    step with wire_masks_spec τ a' _ (ha ▸ q1.1) k hk (by omega) as ⟨lm, hlm⟩
    step with add_weighed_spec τ _ mul lm hw hlm as ⟨left, hleft⟩
    step as ⟨i, hi⟩
    step as ⟨i', hi'⟩
    step as ⟨tt, hto⟩
    step with vector_put_spec i1 tt left here (by omega) (by omega) as ⟨u', l1, hu⟩
    step as ⟨e', he⟩
    step as ⟨s, bk, s1, s2, s3⟩
    step with small_of_spec τ hr as ⟨by', hby⟩
    step as ⟨s', s4, s5⟩
    have lt : s.length = s'.length := by rw [s2, s5, he]; simp
    step as ⟨z, hz⟩
    have lz : z.val.length = here.val := by rw [hz]; simpa using s5
    have yat (j) : (bk z).val[j]! = if tt.val ≤ j ∧ j < tt.val + here.val then by'.val[j - tt.val]! else v.val[j]! := by
      rw [s3, vec_setSlice, setSlice_bang _ _ _ _ (by rw [lz]; show _ ≤ v.length; omega), lz]
      split
      · rw [hz, s4, List.getElem!_slice _ _ _ _ ⟨by simp; omega, by omega⟩, Array.val_to_slice, zero_add]
      · rfl
    have keep (j) (c : ¬ (tt.val ≤ j ∧ j < tt.val + here.val)) : Kept u u' v (bk z) j :=
      ⟨fun d hd => by rw [hu d hd, if_neg c], by rw [yat, if_neg c]⟩
    refine ⟨_, rfl, l1, by rw [s3]; show (alloc.vec.Vec.setSlice! ..).val.length = _; rw [vec_setSlice]; simpa using i2, fun t' ht' a hq h3 h4 => ?_, fun j hj => ?_⟩
    · by_cases c : t' = t.val
      · subst c
        have at' : A.val + (t.val * n.val + a) - tt.val = a - k.val := by omega
        refine ⟨?_, ?_⟩
        · have := hleft (a - k.val) (by omega)
          rw [zero_runs τ _ (by omega), zero_add, if_pos (by omega), show k.val + (a - k.val) = a by omega, ha, q1.2 a (by omega)] at this
          refine Eq.trans ?_ this
          unfold runAt
          exact planes_congr τ fun d hd => by rw [hu d hd, if_pos (by omega), at', g2]
        · rw [yat, if_pos (by omega), at', hby _ (by omega), show k.val + (a - k.val) = a by omega, hb, q2.2 a (by omega)]
      · have : t' * n.val + n.val ≤ t.val * n.val := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        exact (i3 t' ht' a (by omega) h3 h4).kept (keep _ (by omega))
    · refine (i4 j hj).trans (keep j fun c => hj t.val ht (j - tt.val + k.val) (by omega) (by omega) (by omega))
  · rintro it it' ⟨u, v⟩ e ⟨i1, i2, i3, i4⟩
    simp only [check.Claim.batch_loop1_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, i1, i2, fun t ht a => i3 t ht a (hm ▸ ht), i4⟩
theorem row_loop {s f j} (hs : Gives s f j) (x y z) (lx : Long x N) (ly : y.length = N) :
    check.Claim.batch_loop1_loop0 ⟨⟨0#usize, n⟩, check.SIDE⟩ lines n s x y z A p ⦃ s' x' y' z' => Gives s' f (j + 32 * n.val) ∧ Long x' N ∧ y'.length = N ∧
      (∀ t (ht : t < row.1.length) a, a < n.val → Batched τ x' y' (A.val + (t * n.val + a)) (τ.get (read f (j + 32 * a) 32) * row.1[t].1 a, row.1[t].2 a)) ∧
      (∀ i, i < A.val ∨ A.val + row.1.length * n.val ≤ i → Kept x x' y y' i) ∧
      ∑ i ∈ range 32, runAt τ z' i = ∑ i ∈ range 32, runAt τ z i + ∑ a ∈ range n.val, τ.get (read f (j + 32 * a) 32) * row.2 a ⦄ := by
  unfold check.Claim.batch_loop1_loop0
  refine Sq.step_loop _ (fun k (q : mldsa.keccak.Stream × check.Vector × alloc.vec.Vec U8 × Runs) => (32 ∣ k ∨ k = n.val) ∧ Gives q.1 f (j + 32 * k) ∧
    Long q.2.1 N ∧ q.2.2.1.length = N ∧
    (∀ t (ht : t < row.1.length) a, a < k → Batched τ q.2.1 q.2.2.1 (A.val + (t * n.val + a)) (τ.get (read f (j + 32 * a) 32) * row.1[t].1 a, row.1[t].2 a)) ∧
    (∀ i, i < A.val ∨ A.val + row.1.length * n.val ≤ i → Kept x q.2.1 y q.2.2.1 i) ∧
    ∑ i ∈ range 32, runAt τ q.2.2.2 i = ∑ i ∈ range 32, runAt τ z i + ∑ a ∈ range k, τ.get (read f (j + 32 * a) 32) * row.2 a)
    _ _ _ _ _ (by simp [side]) (by simp) ⟨.inl (by simp), hs, lx, ly, by simp, fun _ _ => ⟨fun _ _ => rfl, rfl⟩, by simp⟩ ?_ ?_
  · rintro k it it' ⟨s1, u, v, w⟩ hk e ⟨i0, i1, i2, i3, i4, i5, i6⟩
    dsimp only at i1 i2 i3 i4 i5 i6
    have i0 : 32 ∣ k.val := i0.resolve_right (by omega)
    simp only [check.Claim.batch_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← bind_assoc]
    refine spec_bind (here_spec n k hk) fun here hh => ?_
    step with multiples_spec τ i1 here (by omega) as ⟨mul, s2, g2', hm⟩
    step as ⟨l, h0⟩; subst h0
    step with wire_masks_spec τ _ _ hl.2.1 k i0 (by omega) as ⟨rm, hrm⟩
    step with add_weighed_spec τ w mul rm hm hrm as ⟨w', hw⟩
    step as ⟨l, h0⟩; subst h0
    step with products_loop lines n p hp A hl hA hN k here i0 hk hh mul (w := fun a => τ.get (read f (j + 32 * a) 32))
      (fun c hc i hi => by rw [hm c hc i hi, mul_add, add_assoc]) u v i2 i3 (lines.val[p.val]).products.len (by simpa using hl.1.length_eq) as ⟨u', v', j1, j2, j3, j4⟩
    rw [side, show min (k.val + 32) n.val = k.val + here.val by omega]
    refine ⟨_, rfl, by omega, by rw [mul_add, ← add_assoc]; exact g2', j1, j2, fun t ht a ha => ?_, fun i hi => ?_, ?_⟩
    · by_cases c : a < k.val
      · refine (i4 t ht a c).kept (j4 _ fun t' _ a' h1 h2 e => ?_)
        have := congrArg (· % n.val) (Nat.add_left_cancel e)
        simp only [Nat.mul_add_mod_of_lt (show a < n.val by omega), Nat.mul_add_mod_of_lt (show a' < n.val by omega)] at this
        omega
      · exact j3 t ht a (by omega) ha
    · refine (i5 i hi).trans (j4 i fun t ht a h1 h2 e => ?_)
      have : t * n.val + n.val ≤ row.1.length * n.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
      omega
    · dsimp only
      rw [Finset.sum_congr rfl fun i hi => hw i (Finset.mem_range.1 hi), Finset.sum_add_distrib, i6, Finset.sum_range_add, add_assoc]
      congr 2
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (show here.val ≤ 32 by omega)) fun i _ hi => by
        rw [if_neg (by simpa using hi), zero_mul]]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [if_pos hi, hl.2.2 _ (by omega), mul_add, add_assoc]
  · rintro it it' ⟨s1, u, v, w⟩ e ⟨_, ih⟩
    simp only [check.Claim.batch_loop1_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ih⟩
omit hp hl hA hN
theorem wipe_array {Z : Type} {M : Usize} (i : zeroize.Zeroize Z) (h : ∀ x, ∃ y, i.zeroize x = ok y) (a : Std.Array Z M) :
    ∃ y, (Array.Insts.ZeroizeZeroize M i).zeroize a = ok y := Mldsa.array_zeroize_returns i h a
theorem wipe_runs (a : Runs) : ∃ y, Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a = ok y :=
  Mldsa.array_zeroize_returns _ (wipe_array _ fun _ => ⟨_, rfl⟩) a
theorem total_spec (z : Runs) : check.Claim.batch_loop2 ⟨0#usize, 8#usize⟩ z (Array.repeat 8#usize 0#u32) ⦃ r => extVal τ r = ∑ i ∈ range 32, runAt τ z i ⦄ := by
  have inner (o : Std.Array U32 8#usize) (c : Usize) (hc : c.val < 8) : check.Claim.batch_loop2_loop0 ⟨0#usize, check.SIDE⟩ z o c ⦃ r =>
      ∀ d, plane τ (r.val[d]!).val = plane τ (o.val[d]!).val + if d = c.val then ∑ i ∈ range 32, plane τ (g2 z d i).val else 0 ⦄ := by
    unfold check.Claim.batch_loop2_loop0
    refine index_loop _ (fun k (r : Std.Array U32 8#usize) => ∀ d, plane τ (r.val[d]!).val = plane τ (o.val[d]!).val +
      if d = c.val then ∑ i ∈ range k, plane τ (g2 z d i).val else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' r hk e ih
      rw [side] at hk
      simp only [check.Claim.batch_loop2_loop0.body, e, bind_tc_ok, lift]
      iterate 3 (step with idx as ⟨_, h0⟩; subst h0)
      step with upd as ⟨v, hv⟩
      refine ⟨_, rfl, fun d => ?_⟩
      rw [hv, row_set _ _ (by simpa using hc)]
      split
      · subst d; rw [UScalar.val_xor, plane_xor, ih, if_pos rfl, Finset.sum_range_succ, add_assoc]; rfl
      · rw [ih d, if_neg ‹_›]
    · intro it it' r e ih
      simp only [check.Claim.batch_loop2_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun d => by rw [ih d, side]⟩
  unfold check.Claim.batch_loop2
  refine index_loop _ (fun k (r : Std.Array U32 8#usize) => ∀ d < 8, plane τ (r.val[d]!).val = if d < k then ∑ i ∈ range 32, plane τ (g2 z d i).val else 0)
    _ _ _ _ (by simp) (fun d hd => by rw [repeat_bang (N := 8#usize) _ _ hd]; simpa using plane_zero τ) ?_ ?_
  · intro k it it' r hk e ih
    have hk : k.val < 8 := by simpa using hk
    simp only [check.Claim.batch_loop2.body, e, bind_tc_ok]
    step with inner as ⟨r', hr⟩
    refine ⟨_, rfl, fun d hd => ?_⟩
    rw [hr d, ih d hd]
    by_cases c : d = k.val
    · rw [if_neg (by omega), if_pos c, if_pos (by omega), zero_add]
    · rw [if_neg c, add_zero]; congr 1; simp; omega
  · intro it it' r e ih
    simp only [check.Claim.batch_loop2.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [extVal, runAt, planes]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d hd => by rw [ih d (Finset.mem_range.1 hd), if_pos (show d < (8#usize).val from Finset.mem_range.1 hd), Finset.mul_sum]; rfl
theorem batch_ok (τ : Tower) (lines : Slice check.Line) (rows : List (Row τ)) (n : Usize) (s f i) (last : ext.Ext) (hn' : n.val ≤ 2 ^ 16)
    (h : List.Forall₂ (IsLine τ ((n.val + 63) / 64) n.val) lines.val rows) (hp : (rows.map (·.1.length)).sum ≤ 2 ^ 10) (hs : Gives s f i) :
    check.Claim.batch lines n s last ⦃ r _ => ∃ c, r = .Ok c ∧ IsSmall c.y ∧ IsClaim τ c ((rows.map (·.1.length)).sum * n.val + 1)
      (batchOf τ n.val rows (fun p a => τ.get (read f (i + 32 * (p * n.val + a)) 32)) (extVal τ last)) ⦄ := by
  have big := @usize_big
  have ll : lines.val.length = rows.length := h.length_eq
  have line (p : ℕ) (h1 : p < lines.val.length) (h2 : p < rows.length) : IsLine τ ((n.val + 63) / 64) n.val lines.val[p] rows[p] := h.get h1 h2
  set P := (rows.map (·.1.length)).sum with hP
  have most (p) : before τ rows p * n.val ≤ P * n.val := Nat.mul_le_mul_right _ (before_le τ rows p)
  have top : P * n.val ≤ 2 ^ 10 * 2 ^ 16 := Nat.mul_le_mul hp hn'
  have all : before τ rows rows.length = P := by rw [before, List.take_length]
  have count : check.Claim.batch_loop0 ⟨0#usize, lines.len⟩ lines n 1#usize ⦃ r => r.val = P * n.val + 1 ⦄ := by
    unfold check.Claim.batch_loop0
    refine index_loop _ (fun k (r : Usize) => r.val = before τ rows k * n.val + 1) _ _ _ _ (by simp) (by simp [before]) ?_ ?_
    · intro k it it' r hk e ih
      have hk : k.val < lines.val.length := by simpa using hk
      have := most (k.val + 1)
      have e1 := before_succ τ rows k.val (by omega)
      have e2 := (line k.val hk (by omega)).1.length_eq
      simp only [check.Claim.batch_loop0.body, e, bind_tc_ok]
      step as ⟨l, h0⟩; subst h0
      have e3 : n.val * (lines.val[k.val]).products.len.val = (rows[k.val]).1.length * n.val := by rw [mul_comm]; simp [e2]
      rw [e1, add_mul] at this
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      exact ⟨_, rfl, by rw [e1, add_mul]; omega⟩
    · intro it it' r e ih
      simp only [check.Claim.batch_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rw [ih, ← all, ← ll]; simp⟩
  let w (p a : ℕ) := τ.get (read f (i + 32 * (p * n.val + a)) 32)
  unfold check.Claim.batch
  step with count as ⟨N, hN⟩
  obtain ⟨_, e0, x, rfl, lx, zx⟩ := spec_imp_exists (vector_zero_spec N)
  obtain ⟨_, e1, y, rfl, hy⟩ := spec_imp_exists (room_spec (inst := core.marker.CopyU8) (d := core.default.DefaultU8) (x := 0#u8) rfl rfl N)
  have hN : N.val = P * n.val + 1 := hN
  simp only [e0, e1, branch_ok, bind_tc_ok]
  have main : check.Claim.batch_loop1 ⟨0#usize, lines.len⟩ lines n s x y (Array.repeat 8#usize (Array.repeat 32#usize 0#u32)) 0#usize ⦃ _ x' y' z' =>
      Long x' N.val ∧ y'.length = N.val ∧ (∀ j < P * n.val, ∃ v ∈ (listOf τ n.val rows w)[j]?, Batched τ x' y' j v) ∧ y'.val[P * n.val]! = 0#u8 ∧
      ∑ j ∈ range 32, runAt τ z' j = (rows.zipIdx.map fun x => ∑ a ∈ range n.val, w x.2 a * x.1.2 a).sum ⦄ := by
    unfold check.Claim.batch_loop1
    refine index_loop _ (fun k (q : mldsa.keccak.Stream × check.Vector × alloc.vec.Vec U8 × Runs × Usize) => Gives q.1 f (i + 32 * (k * n.val)) ∧
      Long q.2.1 N.val ∧ q.2.2.1.length = N.val ∧ q.2.2.2.2.val = before τ rows k * n.val ∧
      (∀ j < before τ rows k * n.val, ∃ v ∈ (listOf τ n.val rows w)[j]?, Batched τ q.2.1 q.2.2.1 j v) ∧ q.2.2.1.val[P * n.val]! = 0#u8 ∧
      ∑ j ∈ range 32, runAt τ q.2.2.2.1 j = ((rows.zipIdx.take k).map fun x => ∑ a ∈ range n.val, w x.2 a * x.1.2 a).sum) _ _ _ _ (by simp)
      ⟨by simpa using hs, lx, by simp [hy], by simp [before], by simp [before], by rw [hy, getElem!_pos _ _ (by simp; omega)]; simp,
        Finset.sum_eq_zero fun j hj => zero_runs τ j (Finset.mem_range.1 hj)⟩ ?_ ?_
    · rintro k it it' ⟨s1, u, v, z, A⟩ hk e ⟨i1, i2, i3, i4, i5, i6, i7⟩
      dsimp only at i1 i2 i3 i4 i5 i6 i7
      have hk : k.val < lines.val.length := by simpa using hk
      have hk' : k.val < rows.length := by omega
      have := most (k.val + 1)
      have e1 := before_succ τ rows k.val hk'
      have e2 := (line k.val hk hk').1.length_eq
      rw [e1, add_mul] at this
      simp only [check.Claim.batch_loop1.body, e, bind_tc_ok, steps n check.SIDE (by simp [side])]
      step with row_loop lines n k hk A (line k.val hk hk') (N := N.val) (by omega) (by omega) i1 u v z i2 i3 as ⟨s2, u', v', z', j1, j2, j3, j4, j5, j6⟩
      step as ⟨l, h0⟩; subst h0
      have e3 : n.val * (lines.val[k.val]).products.len.val = (rows[k.val]).1.length * n.val := by rw [mul_comm]; simp [e2]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      refine ⟨_, rfl, by rw [add_mul, mul_add, one_mul, ← add_assoc]; exact j1, j2, j3, by dsimp only; rw [e1, add_mul]; omega, fun j hj => ?_,
        (j5 _ (.inr (by omega))).2.trans i6, ?_⟩
      · by_cases c : j < A.val
        · obtain ⟨q, h1, h2⟩ := i5 j (i4 ▸ c)
          exact ⟨q, h1, h2.kept (j5 j (.inl c))⟩
        · rw [e1, add_mul] at hj
          have p0 : 0 < n.val := Nat.pos_of_ne_zero fun z => by simp [z] at hj
          have ej : j = A.val + ((j - A.val) / n.val * n.val + (j - A.val) % n.val) := by rw [Nat.div_add_mod']; omega
          have ht : (j - A.val) / n.val < (rows[k.val]).1.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
          have ha := Nat.mod_lt (j - A.val) p0
          have g := j4 _ ht _ ha
          have l := listOf_at τ n.val rows w _ hk' _ ht _ ha
          rw [← i4, ← ej] at l
          rw [← ej] at g
          exact ⟨_, l, by simpa only [w, mul_add, add_assoc] using g⟩
      · dsimp only
        rw [j6, i7, List.take_succ_eq_append_getElem (by simpa using hk'), List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_singleton, List.getElem_zipIdx, zero_add, w, mul_add, add_assoc]
    · rintro it it' ⟨s1, u, v, z, A⟩ e ⟨i1, i2, i3, i4, i5, i6, i7⟩
      have : lines.len.val = rows.length := by simpa using ll
      rw [this] at i5 i7
      simp only [check.Claim.batch_loop1.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, i2, i3, all ▸ i5, i6, by rwa [List.take_of_length_le (by simp)] at i7⟩
  step with main as ⟨s', x', y', z', m1, m2, m3, m4, m5⟩
  step as ⟨q, hq⟩
  step with vector_set_spec m1 q last (by omega) as ⟨x2, l2, h2⟩
  step with total_spec (τ := τ) as ⟨t, ht⟩
  obtain ⟨_, e2⟩ := wipe_runs z'
  rw [e2, bind_tc_ok, spec_ok]
  have lo := listOf_length τ n.val rows w
  rw [← hP] at lo
  have past (j) (hj : P * n.val ≤ j) : (listOf τ n.val rows w)[j]? = none := List.getElem?_eq_none (by omega)
  have bx (j) : (batchOf τ n.val rows w (extVal τ last)).X j =
      ((listOf τ n.val rows w)[j]?.map (·.1)).getD (if j = (listOf τ n.val rows w).length then extVal τ last else 0) := rfl
  have by' (j) : (batchOf τ n.val rows w (extVal τ last)).Y j = ((listOf τ n.val rows w)[j]?.map (·.2)).getD 0 := rfl
  refine ⟨_, rfl, trivial, ⟨hN ▸ l2, fun j hj => ?_, fun j hj => ?_⟩, ⟨hN ▸ m2, fun j hj => ?_, fun j hj => ?_⟩, ht.trans m5⟩
  all_goals first | rw [bx] | rw [by']
  · by_cases c : j < P * n.val
    · obtain ⟨v, h3, h4⟩ := m3 j c
      rw [h3, Option.map_some, Option.getD_some, ← h4.1]
      exact planes_congr τ fun d hd => congrArg (·.val) ((h2 d hd j).trans (if_neg (by omega)))
    · rw [past j (by omega), Option.map_none, Option.getD_none, if_pos (by omega)]
      exact planes_congr τ fun d hd => congrArg (·.val) ((h2 d hd j).trans (if_pos (by omega)))
  · rw [past j (by omega), Option.map_none, Option.getD_none, if_neg (by omega)]
  · by_cases c : j < P * n.val
    · obtain ⟨v, h3, h4⟩ := m3 j c
      rw [h3, Option.map_some, Option.getD_some, h4.2]
    · rw [past j (by omega), show j = P * n.val by omega, m4]; exact byte_zero τ
  · rw [past j (by omega)]; rfl

end Refine.Pingo.Eng
