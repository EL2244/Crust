import Refine.Nunatak.Proof.Keygen.Bytes
import Refine.Nunatak.Proof.Fill
import Refine.Nunatak.Proof.Wipe
import Refine.Nunatak.Proof.ValuesBase
import Refine.Mldsa.Proof.Scalar
/-! # Lists of values below q, and the functions on words of src/keygen.rs -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

/-- The list holds n values below q, which are f 0, …, f (n - 1). -/
def Has (l : List U32) (n : ℕ) (f : ℕ → Fq) : Prop := l.length = n ∧ ∀ i < n, (l[i]!).val < q ∧ ((l[i]!).val : Fq) = f i
section Has
variable {l : List U32} {n : ℕ} {f : ℕ → Fq}
theorem Has.nil (f : ℕ → Fq) : Has [] 0 f := ⟨rfl, fun _ h => by omega⟩
theorem Has.push (h : Has l n f) {x : U32} {l' : List U32} (e' : l' = l ++ [x]) (hx : x.val < q) (e : (x.val : Fq) = f n) :
    Has l' (n + 1) f := by
  subst e'
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  by_cases c : i < n
  · rw [show (l ++ [x])[i]! = l[i]! by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h.1 ▸ c)]]
    exact h.2 i c
  · obtain rfl : i = l.length := by have := h.1; omega
    rw [show (l ++ [x])[l.length]! = x by simp, h.1]; exact ⟨hx, e⟩
theorem Has.below (h : Has l n f) {v : Fin n → Fq} (e : ∀ i : Fin n, f i.val = v i) : Below q l v :=
  below_iff.2 ⟨h.1, fun i => val_of_cast (h.2 i i.2).1 ((h.2 i i.2).2.trans (e i))⟩
theorem has_of_below {v : Fin n → Fq} (h : Below q l v) (e : ∀ i : Fin n, f i.val = v i) : Has l n f := by
  obtain ⟨a, b⟩ := below_iff.1 h
  refine ⟨a, fun i hi => ?_⟩
  rw [show (l[i]!).val = (v ⟨i, hi⟩).val from b ⟨i, hi⟩]
  exact ⟨ZMod.val_lt _, (ZMod.natCast_zmod_val _).trans (e ⟨i, hi⟩).symm⟩
theorem Has.table (h : Has l n f) (z : ∀ i, n ≤ i → f i = 0) : Table l n f := by
  refine ⟨h.1, fun y hy => ?_, funext fun i => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simpa [hi] using (h.2 i (h.1 ▸ hi)).1
  · unfold Check.tab
    by_cases c : i < l.length
    · have := (h.2 i (h.1 ▸ c)).2
      simp only [c, getElem!_pos] at this
      simp only [c, getElem?_pos, Option.elim]; exact this
    · rw [List.getElem?_eq_none (by omega), z i (by have := h.1; omega)]; rfl
theorem Table.has (h : Table l n f) : Has l n f := by
  refine ⟨h.1, fun i hi => ?_⟩
  have c : i < l.length := h.1 ▸ hi
  have := congrFun h.2.2 i
  simp only [Check.tab, c, getElem?_pos, Option.elim] at this
  simp only [c, getElem!_pos]
  exact ⟨h.2.1 _ (List.getElem_mem c), this⟩
theorem has_dealt {o : Dealt} (h : Below q l o) : Has l 11264 (dealtAt o) := has_of_below h fun i => by simp [dealtAt]
theorem IsPiece.has {s : ModPair} (h : IsPiece l s) : Has l 2816 (coeff s) := has_of_below h fun _ => rfl
theorem Has.piece (h : Has l 2816 f) : IsPiece l (ofCoeffs f) := h.below fun i => (coeff_ofCoeffs f i.2).symm
theorem digit_at {x : Digits} (h : Below 3 l x) (d : ℕ) (hd : d < 5632) :
    (l[d]!).val = (digitAt x d).val ∧ (l[d]!).val < 3 := by
  have := (below_iff.1 h).2 ⟨d, hd⟩
  rw [digitAt, dif_pos hd]; exact ⟨this, this ▸ ZMod.val_lt _⟩
end Has

@[step] theorem S1_LEN_spec : nunatak.keygen.S1_LEN ⦃ n => n.val = 1280 ⦄ := by
  unfold nunatak.keygen.S1_LEN nunatak.params.L; step*
@[step] theorem S2_LEN_spec : nunatak.keygen.S2_LEN ⦃ n => n.val = 1536 ⦄ := by
  unfold nunatak.keygen.S2_LEN nunatak.params.K; step*
@[step] theorem COEFFS_spec : nunatak.keygen.COEFFS ⦃ n => n.val = 2816 ⦄ := by unfold nunatak.keygen.COEFFS; step*
@[step] theorem DIGITS_spec : nunatak.keygen.DIGITS ⦃ n => n.val = 5632 ⦄ := by unfold nunatak.keygen.DIGITS; step*
@[step] theorem DEALT_spec : nunatak.keygen.DEALT ⦃ n => n.val = 11264 ⦄ := by unfold nunatak.keygen.DEALT; step*
theorem PACKED_val : nunatak.keygen.PACKED.val = 736 := by unfold nunatak.keygen.PACKED; rfl
@[step] theorem packed_spec (n : Usize) (h : n.val ≤ 2 ^ 20) : nunatak.keygen.packed n ⦃ r => r.val = n.val / 256 * 736 ⦄ := by
  unfold nunatak.keygen.packed
  have := PACKED_val
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [hj, hi, this]
@[step] theorem empty_spec : nunatak.keygen.empty ⦃ a => ∀ j : ℕ, (a.val[j]!).val = [] ⦄ := by
  unfold nunatak.keygen.empty
  rw [spec_ok]
  intro j
  rcases j with _ | _ | _ | j <;> rfl
@[step] theorem mod3_spec (x : U32) (h : x.val < 6) : nunatak.keygen.mod3 x ⦃ r => r.val = x.val % 3 ⦄ := by
  unfold nunatak.keygen.mod3
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i, hi⟩
  simp only [core.num.U32.wrapping_sub, core.num.U32.wrapping_mul, core.num.U32.wrapping_add, UScalar.wrapping_sub_val_eq,
    UScalar.wrapping_mul_val_eq, UScalar.wrapping_add_val_eq, Mldsa.size32] at hi ⊢
  rw [hi]
  generalize x.val = a at h
  interval_cases a <;> decide
@[step] theorem equal_spec (x y : U32) : nunatak.keygen.equal x y ⦃ r => r.val = if x.val = y.val then 1 else 0 ⦄ := by
  unfold nunatak.keygen.equal
  simp only [Std.lift, bind_tc_ok]
  step as ⟨n, hn⟩
  step as ⟨t, ht⟩
  have hd : (x ^^^ y).val < 2 ^ 32 := (x ^^^ y).hBounds
  have z : (x ^^^ y).val = 0 ↔ x.val = y.val := by rw [UScalar.val_xor]; exact Nat.xor_eq_zero_iff
  rw [UScalar.val_xor, ht, UScalar.val_or, hn, Nat.shiftRight_or_distrib]
  generalize (x ^^^ y).val = d at hd z ⊢
  simp only [Nat.shiftRight_eq_div_pow]
  split
  · rename_i e; rw [z.2 e]; rfl
  · rename_i e
    have : d ≠ 0 := fun c => e (z.1 c)
    by_cases c : d < 2 ^ 31
    · rw [Nat.div_eq_of_lt c, show (2 ^ 32 - d) % 2 ^ 32 / 2 ^ 31 = 1 by omega]; rfl
    · rw [show d / 2 ^ 31 = 1 by omega]
      have : (2 ^ 32 - d) % 2 ^ 32 / 2 ^ 31 = 0 ∨ (2 ^ 32 - d) % 2 ^ 32 / 2 ^ 31 = 1 := by omega
      rcases this with w | w <;> rw [w] <;> rfl
theorem diff_zero {ty : UScalarTy} (d a b : UScalar ty) : (d ||| (a ^^^ b)).val = 0 ↔ d.val = 0 ∧ a = b := by
  rw [UScalar.val_or, UScalar.val_xor, Nat.or_eq_zero_iff, Nat.xor_eq_zero_iff, ← UScalar.eq_equiv]
theorem eq_of_at {α : Type} [Inhabited α] {a b : List α} (h : a.length = b.length) :
    (∀ j < a.length, a[j]! = b[j]!) ↔ a = b :=
  ⟨fun e => List.ext_getElem h fun j x y => by simpa [x, y] using e j x, fun e _ _ => e ▸ rfl⟩
@[step] theorem same_spec (a b : Slice U8) : nunatak.keygen.same a b ⦃ r => (r = true ↔ bytes a.val = bytes b.val) ⦄ := by
  unfold nunatak.keygen.same
  dsimp only
  split
  · rename_i h
    have : a.val.length ≠ b.val.length := by scalar_tac
    simp only [spec_ok, bytes_inj, Bool.false_eq_true, false_iff]
    exact fun e => this (e ▸ rfl)
  · rename_i h
    have l : a.val.length = b.val.length := by scalar_tac
    unfold nunatak.keygen.same_loop
    refine spec_bind (index_loop _ (fun k (d : U8) => d.val = 0 ↔ ∀ j < k, a.val[j]! = b.val[j]!)
      (fun d => d.val = 0 ↔ a.val = b.val) _ _ _ (by simp) (by simp) ?_ ?_) fun d hd => ?_
    · intro i it it' d hi e hd
      have hi : i.val < a.val.length := by simpa using hi
      simp only [nunatak.keygen.same_loop.body, e, bind_tc_ok, Std.lift]
      step with at_slice as ⟨x, hx⟩
      step with at_slice as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [diff_zero, hd, hx, hy, Nat.forall_lt_succ_right]
    · intro it it' d e hd
      simp only [nunatak.keygen.same_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hd.trans (by simpa using eq_of_at l)⟩
    · rw [spec_ok, bytes_inj, ← hd, decide_eq_true_iff, UScalar.eq_equiv]; rfl
@[step] theorem same_values_spec (a b : Slice U32) (l : a.val.length = b.val.length) :
    nunatak.keygen.same_values a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold nunatak.keygen.same_values nunatak.keygen.same_values_loop
  simp only [Std.lift, bind_tc_ok]
  have z : (UScalar.cast .U32 (a.len ^^^ b.len)).val = 0 := by simp [UScalar.cast_val_eq, UScalar.val_xor, l]
  refine spec_bind (index_loop _ (fun k (d : U32) => d.val = 0 ↔ ∀ j < k, a.val[j]! = b.val[j]!)
    (fun d => d.val = 0 ↔ a.val = b.val) _ _ _ (by simp) (by simp [z]) ?_ ?_) fun d hd => ?_
  · intro i it it' d hi e hd
    have hi : i.val < a.val.length := by simpa using hi
    simp only [nunatak.keygen.same_values_loop.body, e, bind_tc_ok, Std.lift]
    step with at_slice as ⟨x, hx⟩
    step with at_slice as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [diff_zero, hd, hx, hy, Nat.forall_lt_succ_right]
  · intro it it' d e hd
    simp only [nunatak.keygen.same_values_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hd.trans (by simpa using eq_of_at l)⟩
  · rw [spec_ok, ← hd, decide_eq_true_iff, UScalar.eq_equiv]; rfl
theorem coefficients_spec (xc : U32) (z : ZMod 3) (h : xc.val = z.val) : nunatak.keygen.coefficients xc ⦃ k =>
    (k.val[1]!).val < q ∧ ((k.val[1]!).val : Fq) = (kOf z).2.1 ∧ (k.val[2]!).val < q ∧ ((k.val[2]!).val : Fq) = (kOf z).2.2 ⦄ := by
  unfold nunatak.keygen.coefficients
  simp only [Std.lift, bind_tc_ok]
  step as ⟨c1, h1⟩
  step as ⟨c2, h2⟩
  have a : (core.num.U32.wrapping_mul 3#u32 c2).val = 3 * c2.val := by
    simp only [core.num.U32.wrapping_mul, UScalar.wrapping_mul_val_eq, Mldsa.size32, h2]; split <;> rfl
  have b : (core.num.U32.wrapping_mul 3#u32 (core.num.U32.wrapping_add c1 c2)).val = 3 * (c1.val + c2.val) := by
    simp only [core.num.U32.wrapping_mul, core.num.U32.wrapping_add, UScalar.wrapping_mul_val_eq, UScalar.wrapping_add_val_eq,
      Mldsa.size32, h1, h2]; split <;> split <;> rfl
  have b1 : c1.val ≤ 1 := by rw [h1]; split <;> omega
  have b2 : c2.val ≤ 1 := by rw [h2]; split <;> omega
  have hq := Mldsa.q_val
  refine spec_bind (Mldsa.sub_spec _ _ (by decide) (by omega)) ?_
  rintro k1 ⟨l1, e1⟩
  refine spec_bind (Mldsa.sub_spec _ _ (by decide) (by omega)) ?_
  rintro k2 ⟨l2, e2⟩
  refine (spec_ok _).2 ⟨l1, e1.trans ?_, l2, e2.trans ?_⟩
  · rw [a, h2, h]; fin_cases z <;> decide
  · rw [b, h1, h2, h]; fin_cases z <;> decide
theorem negated_has (x : Slice U32) {n : ℕ} {f : ℕ → Fq} (h : Has x.val n f) :
    nunatak.keygen.negated x ⦃ r => Has r.val n fun i => -f i ⦄ := by
  unfold nunatak.keygen.negated nunatak.keygen.negated_loop
  have l := h.1
  have m := x.property
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => Has v.val k fun i => -f i) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < n := by simpa [l] using hi
    simp only [nunatak.keygen.negated_loop.body, e, bind_tc_ok]
    step with at_slice as ⟨w, hw⟩
    have o := h.2 i hi
    rw [← hw] at o
    refine spec_bind (Mldsa.sub_spec _ _ (by decide) o.1) ?_
    rintro y ⟨ly, ey⟩
    have := hv.1
    step as ⟨v', ev⟩
    exact ⟨_, rfl, hv.push ev ly (by rw [ey, o.2]; simp)⟩
  · intro it it' v e hv
    simp only [nunatak.keygen.negated_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [l] using hv⟩
/-- A wipe whose value no step reads drops out. -/
theorem vec_wiped {Z β : Type} (inst : zeroize.Zeroize Z) [Clears inst] (v : alloc.vec.Vec Z) (k : Result β) :
    (do let _ ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v; k) = k := by
  obtain ⟨_, e, -⟩ := spec_imp_exists (vec_zeroize_spec inst v)
  rw [e, bind_tc_ok]
theorem wipe_spec (parts : Std.Array (alloc.vec.Vec U8) 3#usize) : nunatak.keygen.wipe parts ⦃ _ => True ⦄ := by
  unfold nunatak.keygen.wipe nunatak.keygen.wipe_loop
  refine index_loop (fun y : Span × Std.Array (alloc.vec.Vec U8) 3#usize => nunatak.keygen.wipe_loop.body y.1 y.2)
    (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' v hi en _
    have hi : i.val < 3 := hi
    simp only [nunatak.keygen.wipe_loop.body, en, bind_tc_ok]
    step*
  · intro it it' v en _
    simp [nunatak.keygen.wipe_loop.body, en]
theorem parts_wiped {β : Type} (parts : Std.Array (alloc.vec.Vec U8) 3#usize) (k : Result β) :
    (do let _ ← nunatak.keygen.wipe parts; k) = k := by
  obtain ⟨_, e, -⟩ := spec_imp_exists (wipe_spec parts)
  rw [e, bind_tc_ok]
theorem room_new (T : Type) (n : Usize) : alloc.vec.Vec.with_capacity T n = alloc.vec.Vec.new T := rfl
theorem joined_spec (a b : Slice U8) (h : a.val.length + b.val.length < 2 ^ 31) :
    nunatak.keygen.joined a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold nunatak.keygen.joined
  have := usize_big
  step as ⟨n, _⟩
  refine spec_bind (extend_spec _ a (by simp)) fun v hv => ?_
  refine spec_mono (extend_spec v b (by rw [hv]; simp; omega)) fun w hw => ?_
  rw [hw, hv, with_capacity_val, List.nil_append]

end Refine.Nunatak.Keygen
