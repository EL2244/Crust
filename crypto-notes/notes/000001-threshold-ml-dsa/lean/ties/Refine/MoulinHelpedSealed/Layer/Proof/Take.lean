import Refine.MoulinHelpedSealed.Layer.Proof.Close
/-! # The outer tests on a reply -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {ch : channel.Channel} {olds news : List (Party G)}

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem wide_max (hw : System.Platform.numBits = 64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, hw]
theorem try_ok {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Outcome T) = ok (.Continue v) := rfl
theorem try_err {T : Type} (a : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err a : Outcome T) = ok (.Break (.Err a)) := rfl
theorem try_back (T : Type) (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    T (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem req_true (a : Abort) : moulin_majority.require true a = ok (.Ok ()) := rfl
theorem req_false (a : Abort) : moulin_majority.require false a = ok (.Err a) := rfl
theorem full_array {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
/-- The two ends that parts gives cut out the two parts of the frame. -/
theorem parts_cut (hw : System.Platform.numBits = 64) (y : Slice U8) : wire.parts y ⦃ r => ∃ a c : Usize, r.val = [a, c] ∧ a.val ≤ c.val ∧ c.val ≤ y.val.length ∧
    ((bytes y.val).drop a.val).take (c.val - a.val) = (unframe (bytes y.val)).1 ∧ (bytes y.val).drop c.val = (unframe (bytes y.val)).2 ⦄ := by
  refine spec_mono (parts_spec y (wide_max hw)) fun r ⟨a, c, e, ha, hc⟩ => ⟨a, c, e, by omega, by omega, ?_, ?_⟩
  all_goals
    have := bytes_length y.val
    simp only [unframe]
    generalize integer _ = n at *
    generalize bytes y.val = b at *
    by_cases h : y.val.length < 4
    · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (i := 4) (by omega)]; simp
  · rw [show a.val = 4 by omega, List.take_eq_take_iff]; simp; omega
  · rw [List.drop_drop]
    by_cases h : n ≤ y.val.length - 4
    · congr 1; omega
    · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
theorem flat_length {α : Type} {w : ℕ} (f : α → Fin w → Fin 256) (l : List α) : (l.flatMap fun j => List.ofFn (f j)).length = w * l.length := by
  induction l <;> simp_all [Nat.mul_add, Nat.add_comm]
theorem flat_block {α : Type} {w : ℕ} (f : α → Fin w → Fin 256) : ∀ (l : List α) (p : ℕ) {j}, l[p]? = some j →
    ((l.flatMap fun j => List.ofFn (f j)).drop (w * p)).take w = List.ofFn (f j)
  | a :: l, 0, j, e => by cases e; simp
  | a :: l, p + 1, j, e => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (by simp)]; exact flat_block f l p e
theorem asks_part (h t sum) : List.ofFn (R.asks i keys hedge (.hash (.part h t sum))) = List.ofFn (first 64 (R.X.gOf "private" [R.own h t ++ sum.elim [] List.ofFn])) := rfl

def Unwrapped (ch : channel.Channel) (o : Abort ⊕ (Bytes × Bytes)) (r : Outcome Usize × channel.Channel) : Prop := match o with
  | .inl a => r = (.Err a, ch)
  | .inr (inner, list) => ∃ n tail, r = (.Ok n, { ch with tail := tail }) ∧ n.val = inner.length ∧ bytes tail.val = list
theorem unwrap_spec (hw : System.Platform.numBits = 64) (h : Seated R ch olds news i keys) (hl : R.listed = olds ++ news) {due : Option Mark} (d : Slice U8)
    (hd : bytes d.val = due.elim [] List.ofFn) (y : Slice U8) {o} (T : Tested R i keys hedge due (bytes y.val) o) :
    sealed.unwrap (X := R.X.ext) ch d y ⦃ Unwrapped ch o ⦄ := by
  have few := h.few; have hv := hash_val; have mx := wide_max hw
  have ld : d.val.length = (due.elim [] List.ofFn).length := by rw [← hd, bytes_length]
  have ld' : d.val.length ≤ 48 := by rw [ld]; cases due <;> simp
  have me : ch.me.val < (olds ++ news).length := (List.getElem?_eq_some_iff.1 h.me).1
  unfold sealed.unwrap
  refine spec_bind h.grouped.size_spec fun n hn => ?_
  step as ⟨list, e1⟩
  step as ⟨i3, e3⟩
  cases T with
  | short s =>
    rw [decide_eq_false (by rw [bytes_length, hl] at s; scalar_tac)]
    simp only [req_false, try_err, try_back, bind_tc_ok, spec_ok, Unwrapped]
  | @long inner handed tags sum lst W hs =>
    have ls : (sum.elim [] List.ofFn).length = d.val.length := by rw [ld]; cases sum <;> cases due <;> simp_all
    have ll := flat_length lst R.listed
    have ly : y.val.length = inner.length + d.val.length + 64 * (olds ++ news).length := by
      rw [← bytes_length, W.whole, List.length_append, List.length_append, ls, ll, hl]
    rw [decide_eq_true (by scalar_tac)]
    simp only [req_true, try_ok, bind_tc_ok]
    step as ⟨en, e4⟩
    step as ⟨i6, e6⟩
    step as ⟨inn, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    have vn : inn.val = inner.length := by scalar_tac
    have ve : en.val = inner.length + (sum.elim [] List.ofFn).length := by scalar_tac
    have after : (bytes y.val).drop en.val = R.listed.flatMap fun j => List.ofFn (lst j) := by rw [W.whole, List.drop_left' (by simp [ve])]
    step as ⟨own, o1, o2⟩
    have own' : bytes own.val = List.ofFn (lst i) := by
      rw [o1, bytes_slice, show i12.val - i9.val = 64 by scalar_tac, show i9.val = en.val + 64 * ch.me.val by scalar_tac, ← List.drop_drop, after]
      exact flat_block lst _ _ (hl ▸ h.me)
    step as ⟨s, s1, s2⟩
    have bs : bytes s.val = inner := by rw [s1, List.slice_zero_j, bytes_take, W.whole, List.append_assoc, List.take_left' vn.symm]
    refine spec_bind (parts_cut hw s) fun a ⟨p0, p1, ea, _, c1, _, c2⟩ => ?_
    have lS : s.val.length = inner.length := by rw [← bs, bytes_length]
    step as ⟨i13, e13⟩
    have e13 : i13 = p1 := by simp [e13, ea]
    subst e13
    step as ⟨pv, q1, q2⟩
    have bp : bytes pv.val = R.own handed tags ++ sum.elim [] List.ofFn := by
      rw [q1, bytes_slice, ← W.own, ← bs, ← c2, bs, W.whole, List.append_assoc, List.drop_append_of_le_length (by omega), ← List.append_assoc,
        List.take_left' (by simp; omega)]
    refine spec_bind (private_spec R.X pv) fun a1 ea1 => ?_
    simp only [full_array, bind_tc_ok, Rust.slice_eq]
    have t1 : (a1.to_slice.val = own.val) ↔ lst i = R.asks i keys hedge (.hash (.part handed tags sum)) := by
      rw [← bytes_inj, own', Array.val_to_slice, ea1, bp, ← asks_part (i := i) (keys := keys) (hedge := hedge), List.ofFn_inj, eq_comm]
    by_cases c : lst i = R.asks i keys hedge (.hash (.part handed tags sum))
    swap
    · rw [if_pos c, decide_eq_false (mt t1.1 c)]
      simp only [req_false, try_err, try_back, bind_tc_ok, spec_ok, Unwrapped]
    rw [if_neg (not_not.2 c), decide_eq_true (t1.2 c)]
    simp only [req_true, try_ok, bind_tc_ok]
    step as ⟨s3, u1, u2⟩
    have b3 : bytes s3.val = sum.elim [] List.ofFn := by
      rw [u1, bytes_slice, W.whole, List.append_assoc, List.drop_left' vn.symm, List.take_left' (by omega)]
    step as ⟨b1, hb⟩
    have t2 : b1 = true ↔ sum = due := by
      rw [hb, b3, hd]
      rcases sum with _ | a <;> rcases due with _ | b
      exacts [by simp, by simp at hs, by simp at hs, List.ofFn_inj.trans Option.some_inj.symm]
    by_cases c' : sum = due
    swap
    · rw [if_pos c', show b1 = false from Bool.eq_false_iff.2 (mt t2.1 c')]
      simp only [req_false, try_err, try_back, bind_tc_ok, spec_ok, Unwrapped]
    rw [if_neg (not_not.2 c'), t2.2 c']
    simp only [req_true, try_ok, bind_tc_ok]
    step as ⟨s4, w1, _⟩
    refine spec_bind (to_vec' _ (fun _ => rfl) s4) fun v ev => (spec_ok _).2 ⟨inn, v, rfl, vn, ?_⟩
    rw [ev, w1, bytes_drop, after]
theorem take_secret (v : Octets) : core.mem.take (secret.Secret.Insts.CoreDefaultDefault (alloc.vec.Vec.Insts.CoreDefaultDefault U8)
    (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe moulin_majority.U8.Insts.ZeroizeDefaultIsZeroes)) v = ok (v, alloc.vec.Vec.new U8) := by
  simp [core.mem.take, secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
theorem take_spec (hw : System.Platform.numBits = 64) (h : Seated R ch olds news i keys) (hl : R.listed = olds ++ news) {y due} (hy : Waits y due)
    (incoming : Slice U8) {o} (T : Tested R i keys hedge due (bytes incoming.val) o) :
    sealed.party.Layer.take (X := R.X.ext) y ch incoming ⦃ Took ch y o ⦄ := by
  unfold sealed.party.Layer.take
  rw [if_pos hy.1, take_secret]
  simp only [bind_tc_ok, secret_deref, uncurry_apply_pair]
  refine spec_bind (unwrap_spec hw h hl (alloc.vec.Vec.deref y.due) (by rw [deref_val]; exact hy.2) incoming T) fun r hr => ?_
  rcases o with a | ⟨inner, list⟩
  · cases hr; simp only [uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, if_true, close_eq, spec_ok]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨n, tail, rfl, a, b⟩ := hr
    simp only [uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, spec_ok]; exact ⟨rfl, n, tail, rfl, a, rfl, b⟩
end Refine.HelpedLayer
