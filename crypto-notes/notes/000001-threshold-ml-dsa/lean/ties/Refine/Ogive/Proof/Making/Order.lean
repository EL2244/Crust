import Refine.Ogive.Abs.Making
import Refine.Ogive.Proof.Bytes
import Refine.Ogive.Proof.Sets.Sets
/-! # The first request of a pool -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [X : ogive.Ext] {φ : Fns} {x : making.Order} {o : Order}

theorem seed_eq : params.SEED.val = 48 := consts.2.2.1
theorem le_bytes (x : U16) : bytes (core.num.U16.to_le_bytes x).to_slice.val = le 2 x.val := by rw [to_slice_val, u16_to_le]
theorem one_byte (x : U8) : bytes (Array.make 1#usize [x]).to_slice.val = le 1 x.val := by rw [le_one]; simp
theorem order_bytes_spec (h : IsOrder x o) : making.Order.bytes x ⦃ r => Same r o.bytes ⦄ := by
  have := usize_big
  unfold making.Order.bytes
  simp only [lift, bind_tc_ok, form_eq, h.form, form_three]
  refine spec_bind (join_spec _ _ (by simp; omega)) fun a ha => spec_bind (join_spec _ _ (by simp [ha]; omega)) fun b hb => ?_
  have e : bytes b.val = o.gid ++ le 2 o.set ++ le 2 o.J := by
    rw [hb, deref_val, ha, bytes_append, bytes_append, le_bytes, le_bytes, to_slice_val, h.gid, h.set, h.J]
  by_cases k : o.form = .three
  · simp only [k, decide_true, if_true]
    refine spec_mono (join_spec _ _ (by simp [hb, ha]; omega)) fun c hc => ?_
    rw [Same, hc, deref_val, bytes_append, e, le_bytes, h.kits, Order.bytes, if_pos k]
  · simp only [k, decide_false, Bool.false_eq_true, if_false, spec_ok]
    rw [Same, e, Order.bytes, if_neg k, List.append_nil]
theorem order_read_spec (fm : params.Form) (b : Slice U8) :
    making.Order.read fm b ⦃ r => Gave IsOrder r (Order.read (form fm) (bytes b.val)) ⦄ := by
  have bad (h : b.length ≠ if form fm = .three then 70 else 68) : Gave IsOrder (.Err .Malformed) (Order.read (form fm) (bytes b.val)) := by
    rw [Order.read, need_neg (by simpa using h)]; rfl
  unfold making.Order.read
  refine spec_bind (reader_new _) fun r0 h0 => ?_
  by_cases c1 : 0 + (64#usize).val ≤ b.length
  swap
  · rw [array_err h0 b _ (by omega) c1]; simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by split <;> scalar_tac)
  refine spec_bind (array_ok h0 b _ c1) ?_
  rintro ⟨_, r1⟩ ⟨⟨gid, rfl, eg⟩, h1⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  replace h1 : At r1 64 .Malformed := h1
  by_cases c2 : 64 + 2 ≤ b.length
  swap
  · rw [word_err h1 b (by scalar_tac) c2]; simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by split <;> omega)
  refine spec_bind (word_ok h1 b c2) ?_
  rintro ⟨_, r2⟩ ⟨⟨S, rfl, eS⟩, h2⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  by_cases c3 : 64 + 2 + 2 ≤ b.length
  swap
  · rw [word_err h2 b c2 c3]; simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by split <;> omega)
  refine spec_bind (word_ok h2 b c3) ?_
  rintro ⟨_, r3⟩ ⟨⟨J, rfl, eJ⟩, h3⟩
  have eg : bytes gid.val = (bytes b.val).take 64 := by rw [eg, bytes_part]; rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, form_eq, form_three]
  by_cases k : form fm = .three
  · simp only [k, decide_true, if_true] at bad ⊢
    by_cases c4 : 64 + 2 + 2 + 2 ≤ b.length
    swap
    · rw [word_err h3 b c3 c4]; simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
    refine spec_bind (word_ok h3 b c4) ?_
    rintro ⟨_, r4⟩ ⟨⟨K, rfl, eK⟩, h4⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, done_eq h4 b]
    split
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
      rw [Order.read, need_pos (by rw [bytes_length, if_pos rfl]; scalar_tac)]
      exact ⟨k, eg, eS, eJ, by simpa using eK⟩
    · simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  · simp only [k, decide_false, Bool.false_eq_true, if_false, done_eq h3 b] at bad ⊢
    split
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
      rw [Order.read, need_pos (by rw [bytes_length, if_neg k]; scalar_tac)]
      exact ⟨rfl, eg, eS, eJ, by simp [k]⟩
    · simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
theorem order_fits_spec (h : IsOrder x o) {y : describe.Terms} {τ : Terms} (hy : IsTerms y τ) :
    making.Order.fits x y ⦃ r => r = decide (o.Fits τ) ⦄ := by
  have eP : params.POOL.val = 4096 := consts.2.2.2.2.2.2.2.2.1
  have eJ : (core.convert.num.FromUsizeU16.from x.attempts).val = o.J := by rw [← h.J]; simp
  have eK : (core.convert.num.FromUsizeU16.from x.kits).val = o.kits := by rw [← h.kits]; simp
  unfold making.Order.fits
  simp only [lift, bind_tc_ok, form_ne, h.form, form_three]
  generalize core.convert.num.FromUsizeU16.from x.attempts = j at eJ
  generalize core.convert.num.FromUsizeU16.from x.kits = k at eK
  refine spec_bind (Pₘ := fun c : Bool => c = true ↔ (o.form = .three → 16 ∣ o.J ∧ 16 ∣ o.kits ∧ o.J ≤ o.kits ∧ o.kits ≤ 4096)) ?_ ?_
  · by_cases f : o.form = .three
    · simp only [f, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, forall_const]
      step as ⟨a, ea⟩
      split
      · step as ⟨c, ec⟩
        split
        · split <;> simp only [spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> scalar_tac
        · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
      · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
    · simp [f]
  intro c hc
  refine spec_bind (serves_spec hy _) fun s hs => ?_
  rw [h.set] at hs
  unfold Order.Fits
  rw [← hs, ← hc]; clear hs hc
  split
  · split
    · split
      · simp only [spec_ok]; cases c <;> simp [*] <;> scalar_tac
      · simp only [spec_ok]; symm; simp only [decide_eq_false_iff_not]; scalar_tac
    · simp only [spec_ok]; symm; simp only [decide_eq_false_iff_not]; scalar_tac
  · simp [*]
variable (hX : Computes φ) (h : IsOrder x o)
include hX h
theorem order_digest_spec (i : U16) (toss : U8) (r : Slice U8) :
    making.Order.digest x i toss r ⦃ d => bytes d.val = o.digest φ i.val toss.val (bytes r.val) ⦄ := by
  unfold making.Order.digest
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX _ "toss") fun _ f => spec_bind (part_spec hX f _) fun _ f => spec_bind (word_spec hX f _) fun _ f =>
    spec_bind (word_spec hX f _) fun _ f => spec_bind (word_spec hX f _) fun _ f => spec_bind (word_spec hX f _) fun _ f =>
    spec_bind (part_spec hX f _) fun _ f => spec_bind (part_spec hX f _) fun _ f => spec_mono (public_spec hX f _) fun d e => ?_
  rw [e, one_byte, to_slice_val, h.form, h.gid, h.set, h.J, h.kits]; rfl
theorem order_pid_spec (a b : Slice U8) : making.Order.pid x a b ⦃ d => bytes d.val = o.pid φ (bytes a.val) (bytes b.val) ⦄ := by
  unfold making.Order.pid
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX _ "pool") fun _ f => spec_bind (part_spec hX f _) fun _ f => spec_bind (word_spec hX f _) fun _ f =>
    spec_bind (word_spec hX f _) fun _ f => spec_bind (word_spec hX f _) fun _ f =>
    spec_bind (part_spec hX f _) fun _ f => spec_bind (part_spec hX f _) fun _ f => spec_mono (public_spec hX f _) fun d e => ?_
  rw [e, to_slice_val, h.form, h.gid, h.set, h.J, h.kits]; rfl
theorem order_opens_spec (places : Slice U16) (toss : U8) (digests strings : Slice U8) (hp : places.length = 3) (ht : toss.val ≤ 1)
    (hd : digests.length = 384) (hs : strings.length = 144) : making.Order.opens x places toss digests strings ⦃ r =>
      (r = true ↔ o.Opens φ (nats places.val) toss.val (bytes digests.val) (bytes strings.val)) ⦄ := by
  have := usize_big; have e48 := seed_eq
  have et : (core.convert.num.FromUsizeU8.from toss).val = toss.val := by simp
  unfold making.Order.opens making.Order.opens_loop
  refine range_loop _ 3 (fun n (f : Bool) => f = true ↔ ∀ a < n, o.digest φ (nats places.val)[a]! toss.val
    (part (bytes strings.val) (48 * a) 48) = part (bytes digests.val) (128 * a + 64 * toss.val) 64) _ _ _ (by simpa using hp) (by simp)
    (by simp) ?_ ?_
  · intro i it it' f hi e hf
    unfold making.Order.opens_loop.body
    simp only [e, bind_tc_ok, lift, uncurry_apply_pair]
    step as ⟨a, ea⟩
    step as ⟨c, ec⟩
    step as ⟨p, ep⟩
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    step as ⟨w, ew⟩
    rw [e48] at eu ew
    step as ⟨r, er, _⟩
    have er : bytes r.val = part (bytes strings.val) (48 * i.val) 48 := by
      rw [er, slice_part, bytes_part]; congr 1 <;> omega
    step as ⟨j, ej⟩
    refine spec_bind (order_digest_spec hX h j toss r) fun d ed => ?_
    step as ⟨q, eq⟩
    step as ⟨t, et', _⟩
    have et' : bytes t.val = part (bytes digests.val) (128 * i.val + 64 * toss.val) 64 := by
      rw [et', slice_part, bytes_part]; congr 1 <;> omega
    have ej : j.val = (nats places.val)[i.val]! := by rw [ej]; simp [nats, show i.val < places.val.length by scalar_tac]
    step as ⟨s, es⟩
    rw [to_slice_val, ed, et', er, ej] at es
    subst es
    exact ⟨_, rfl, by rw [Bool.and_eq_true, hf, decide_eq_true_eq, Nat.forall_lt_succ_right]⟩
  · intro it f e hf
    unfold making.Order.opens_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hf⟩
end Refine.Ogive.Pooling
