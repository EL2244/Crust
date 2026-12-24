import Refine.SeedEngine.Statement.InRange
import Rust.Std.Spec
/-! # The test that residues lie under their modulus -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Range
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical

/-- The top bit of a word is clear. -/
def Low (x : U64) : Prop := x.val < 2 ^ 63
theorem low_zero : Low 0#u64 := by simp [Low]
theorem low_or (x y : U64) : Low (x ||| y) ↔ Low x ∧ Low y := by
  unfold Low
  rw [UScalar.val_or]
  exact ⟨fun h => ⟨Nat.left_le_or.trans_lt h, Nat.right_le_or.trans_lt h⟩, fun h => Nat.or_lt_two_pow h.1 h.2⟩
theorem low_sub {x m : U64} (hx : x.val < 2 ^ 63) (hm : m.val < 2 ^ 63) : Low (~~~ core.num.U64.wrapping_sub x m) ↔ x.val < m.val := by
  have e : (~~~ core.num.U64.wrapping_sub x m).val = 2 ^ 64 - 1 - (core.num.U64.wrapping_sub x m).val := by
    generalize core.num.U64.wrapping_sub x m = y
    show (~~~ y.bv).toNat = _
    rw [BitVec.toNat_not]; rfl
  have d : (core.num.U64.wrapping_sub x m).val = (x.val + (2 ^ 64 - m.val)) % 2 ^ 64 := by
    rw [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Scalar.size_eq]; rfl
  unfold Low
  omega
/-- The verdict that is opened. -/
theorem top_spec (x : U64) : (x >>> 63#i32 : Result U64) ⦃ r => (r = 0#u64 ↔ Low x) ⦄ := by
  step as ⟨r, hr⟩
  rw [UScalar.eq_equiv, hr, Nat.shiftRight_eq_div_pow]
  simp [Low]
/-- A loop that joins one word for each item. -/
theorem low_loop {α : Type} (l : Slice α) (p : α → Prop) (body : Span × U64 → Result (ControlFlow (Span × U64) U64))
    (hs : ∀ (i : Usize) it it' s (h : i.val < l.val.length), nextOf it = ok (some i, it') →
      body (it, s) ⦃ r => ∃ y, r = .cont (it', s ||| y) ∧ (Low y ↔ p l.val[i.val]) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done s)) :
    loop body (⟨0#usize, l.len⟩, 0#u64) ⦃ r => (Low r ↔ ∀ a ∈ l.val, p a) ⦄ := by
  refine index_loop _ (fun k s => Low s ↔ ∀ a ∈ l.val.take k, p a) _ _ _ _ (by simp) (by simp [low_zero]) ?_ ?_
  · intro i it it' s hi e hx
    have hi : i.val < l.val.length := by simpa using hi
    refine spec_mono (hs i it it' s hi e) ?_
    rintro _ ⟨y, rfl, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [low_or, hx, hy, List.take_succ_eq_append_getElem hi, List.forall_mem_append, List.forall_mem_singleton]
  · intro it it' s e hx
    rw [hd it it' s e]
    exact (spec_ok _).2 ⟨s, rfl, by simpa using hx⟩
theorem over_spec (x : Slice U32) (m : U32) : store.over x m ⦃ r => (Low r ↔ ∀ a ∈ x.val, a.val < m.val) ⦄ := by
  unfold store.over store.over_loop
  refine low_loop x _ _ (fun i it it' s h e => ?_) fun it it' s e => by simp only [store.over_loop.body, e, bind_tc_ok]; rfl
  simp only [store.over_loop.body, e, bind_tc_ok, lift]
  step as ⟨a, ha⟩
  refine ⟨_, rfl, ?_⟩
  have ea : (UScalar.cast .U64 a).val = a.val := by scalar_tac
  have em : (UScalar.cast .U64 m).val = m.val := by scalar_tac
  rw [low_sub (by rw [ea]; scalar_tac) (by rw [em]; scalar_tac), ea, em, ha]
theorem over_wide_spec (x : Slice U64) (m : U64) (hm : m.val < 2 ^ 63) : store.over_wide x m ⦃ r => (Low r ↔ ∀ a ∈ x.val, a.val < m.val) ⦄ := by
  unfold store.over_wide store.over_wide_loop
  refine low_loop x _ _ (fun i it it' s h e => ?_) fun it it' s e => by simp only [store.over_wide_loop.body, e, bind_tc_ok]; rfl
  simp only [store.over_wide_loop.body, e, bind_tc_ok, lift]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine ⟨_, rfl, ?_⟩
  rw [low_or, ha, hb]
  exact ⟨fun g => (low_sub g.1 hm).1 g.2, fun g => ⟨g.trans hm, (low_sub (g.trans hm) hm).2 g⟩⟩
theorem q_val : mldsa.ring.Q.val = q := by simp [mldsa.ring.Q, q]
theorem p_val : fp.MOD.val = 1021 := by simp [fp.MOD]
theorem over_f_spec (x : Slice fq.F) : store.over_f x ⦃ r => (Low r ↔ RedF x.val) ⦄ := by
  unfold store.over_f store.over_f_loop
  refine low_loop x _ _ (fun i it it' s h e => ?_) fun it it' s e => by simp only [store.over_f_loop.body, e, bind_tc_ok]; rfl
  simp only [store.over_f_loop.body, e, bind_tc_ok, lift]
  step as ⟨a, ha⟩
  step with over_spec as ⟨y, hy⟩
  exact ⟨_, rfl, by rw [hy, q_val, ← ha]; simp [Red]⟩
theorem over_p_spec (x : Slice fp.P) : store.over_p x ⦃ r => (Low r ↔ RedPs x.val) ⦄ := by
  unfold store.over_p store.over_p_loop
  refine low_loop x _ _ (fun i it it' s h e => ?_) fun it it' s e => by simp only [store.over_p_loop.body, e, bind_tc_ok]; rfl
  simp only [store.over_p_loop.body, e, bind_tc_ok, lift]
  step as ⟨a, ha⟩
  step with over_spec as ⟨y, hy⟩
  exact ⟨_, rfl, by rw [hy, p_val, ← ha]; simp [RedS]⟩
theorem wide_val : prime.P ⦃ r => r.val = wideP ⦄ := by
  unfold prime.P
  step as ⟨a, ha⟩
  have : a.val = 131072 := by rw [ha]; simp [U64.size, U64.numBits]
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  rw [hd, hc, hb, this]; rfl
theorem large_val : large.P ⦃ r => r.val = Large.P ⦄ := by
  unfold large.P
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha]
theorem isRing (a b : Ring) : program.Ring.Insts.CoreCmpPartialEqRing.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [program.Ring.Insts.CoreCmpPartialEqRing.eq, read_discriminant, program.Ring.read_discriminant, lift, UScalar.eq_equiv]
/-- reduced gives its vector back if it is in range, and else panics. -/
theorem reduced_eq (d : store.Data) (ring : Ring) :
    store.Data.reduced d ring = if InRange ring d then ok d else fail .assertionFailure := by
  have fin : ∀ {x : Result U64}, x ⦃ r => (Low r ↔ InRange ring d) ⦄ → (do
      let out ← x
      let i ← out >>> 63#i32
      let i1 ← ct.open core.marker.CopyU64 i
      massert (i1 = 0#u64)
      ok d : Result store.Data) = if InRange ring d then ok d else fail .assertionFailure := fun h => by
    obtain ⟨r, rfl, hr⟩ := spec_imp_exists h
    obtain ⟨t, e, ht⟩ := spec_imp_exists (top_spec r)
    simp only [bind_tc_ok, e, ct.open, massert, ht, hr]
    split <;> simp
  unfold store.Data.reduced
  refine fin ?_
  cases d <;> simp only [InRange, isRing, bind_tc_ok, decide_eq_true_eq, iff_true]
  case Residues x =>
    split
    · rw [bind_tc_ok]; exact spec_mono (over_spec _ _) fun r h => by rw [h, p_val]; simp [RedS]
    · rw [bind_tc_ok]; exact spec_mono (over_spec _ _) fun r h => by rw [h, q_val]; simp [Red]
  case F x => simpa using over_f_spec x.deref
  case P x => simpa using over_p_spec x.deref
  case Wide x =>
    split
    · exact spec_bind wide_val fun m e => spec_mono (over_wide_spec _ m (by rw [e]; norm_num [wideP])) fun r h => by rw [h, e]; simp [RedP]
    · exact spec_bind large_val fun m e => spec_mono (over_wide_spec _ m (by rw [e]; norm_num)) fun r h => by rw [h, e]; simp [Large.RedP]
  all_goals exact (spec_ok _).2 low_zero
theorem reduced_ok {d : store.Data} {ring : Ring} (h : InRange ring d) : store.Data.reduced d ring = ok d := by rw [reduced_eq, if_pos h]
theorem of_reduced {d : store.Data} {ring : Ring} {p} (h : store.Data.reduced d ring ⦃ p ⦄) : InRange ring d := by
  by_contra c
  simp [reduced_eq, c] at h

end Refine.SeedEngine.Batch.Proof.Range
