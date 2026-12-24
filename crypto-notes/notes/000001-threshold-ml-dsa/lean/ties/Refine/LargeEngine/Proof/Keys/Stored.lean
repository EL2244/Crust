import Refine.LargeEngine.Proof.Keys.Groups
/-! # Stored keys -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem terms_ext {t t' : Terms} (n : t.n.val = t'.n.val) (f : t.f.val = t'.f.val) (s : t.slots.val = t'.slots.val) (b : t.base = t'.base)
    (e : ∀ j < 256, numberAt t j = numberAt t' j) : t = t' := by
  have : t.numbers = t'.numbers := Std.Array.ext _ _ <| List.ext_getElem (by simp) fun j h h' => by
    have hj : j < 256 := by simpa using h
    have := e j hj
    rw [numberAt, numberAt, Nat.mod_eq_of_lt hj, getElem!_pos _ j h, getElem!_pos _ j h'] at this
    exact UScalar.eq_of_val_eq this
  cases t; cases t'
  simp only [Terms.mk.injEq]
  exact ⟨UScalar.eq_of_val_eq n, UScalar.eq_of_val_eq f, UScalar.eq_of_val_eq s, b, this⟩
theorem whole_ext {t t' : Terms} (h : Whole t) (h' : Whole t') (n : t.n.val = t'.n.val) (f : t.f.val = t'.f.val) (s : t.slots.val = t'.slots.val) :
    t = t' := terms_ext n f s (by rw [h.1, h'.1, UScalar.eq_of_val_eq s]) fun j hj => by rw [h.2 j hj, h'.2 j hj]
theorem termBytes_le (t : Terms) : (termBytes t).length ≤ 260 := by
  unfold termBytes
  split <;> simp only [List.length_append, le_length, List.length_nil]
  · omega
  · rw [flat_length (n := 1) fun _ _ => by simp]; simp; omega
theorem keys_length (v : alloc.vec.Vec (Array U8 32#usize)) : (keyList v).flatten.length = 32 * v.val.length := flat_size v.val
theorem groups_small {k : Keys} (h : Fit k) : k.groups.val.length < 2 ^ 16 := by
  have := h.terms.small
  have := groups_count h.me
  have := Nat.mul_le_mul (show k.terms.n.val - 1 ≤ 256 by omega) (show k.terms.n.val - 2 ≤ 256 by omega)
  rcases h.groups with e | e <;> simp [e]; omega
/-- The stored form before its digest. -/
def body (k : Keys) : Bytes :=
  termBytes k.terms ++ le 1 k.me.val ++ bytes k.«name».val ++ bytes k.holders.val ++ (keyList k.pairs).flatten ++ (keyList k.groups).flatten
theorem le_byte {x : ℕ} (h : x < 256) : le 1 x = [⟨x, h⟩] := by simp [le, Fin.ext_iff, Nat.mod_eq_of_lt h]
theorem body_whole {k : Keys} (h : Fit k) (w : Whole k.terms) : ∃ a b c d : Fin 256, a.val = k.terms.n.val ∧ b.val = k.terms.f.val ∧
    c.val = k.terms.slots.val ∧ d.val = k.me.val ∧ body k = a :: b :: c :: d ::
      (bytes k.«name».val ++ (bytes k.holders.val ++ ((keyList k.pairs).flatten ++ (keyList k.groups).flatten))) := by
  have := h.terms.small; have := h.me
  have a : k.terms.n.val < 256 := by omega
  have b : k.terms.f.val < 256 := by omega
  have c : k.terms.slots.val < 256 := by omega
  have d : k.me.val < 256 := by omega
  refine ⟨⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩, ⟨_, d⟩, rfl, rfl, rfl, rfl, ?_⟩
  rw [body, termBytes, if_pos w, le_byte a, le_byte b, le_byte c, le_byte d]; simp
theorem keys_inj (k k' : Keys) (h : Fit k) (h' : Fit k') (w : Whole k.terms) (w' : Whole k'.terms) (e : storedKeys k = storedKeys k') : k = k' := by
  have e : body k = body k' := ended_inj e
  obtain ⟨a, b, c, d, ha, hb, hc, hd, e1⟩ := body_whole h w
  obtain ⟨a', b', c', d', ha', hb', hc', hd', e2⟩ := body_whole h' w'
  rw [e1, e2] at e
  simp only [List.cons.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, e⟩ := e
  have t := whole_ext w w' (by omega) (by omega) (by omega)
  obtain ⟨e3, e⟩ := List.append_inj e (by simp)
  obtain ⟨e4, e⟩ := List.append_inj e (by simp)
  obtain ⟨e5, e6⟩ := List.append_inj e (by rw [keys_length, keys_length, h.pairs, h'.pairs, t])
  cases k; cases k'
  simp only [Keys.mk.injEq]
  exact ⟨t, UScalar.eq_of_val_eq (hd.symm.trans hd'), array_inj e3, array_inj e4, flat_eq (by simp) e5, flat_eq (by simp) e6⟩

variable [W : Fact Words64]
theorem clone_keys (k : Keys) : keys.Keys.Insts.CoreCloneClone.clone k = .ok k := by
  simp [keys.Keys.Insts.CoreCloneClone.clone, points.Terms.Insts.CoreCloneClone.clone, lift, array_clone,
    Calls.vec_clone (core.clone.CloneArray 32#usize core.clone.CloneU8) array_clone]
theorem has_groups_spec (k : Keys) : Keys.has_groups k ⦃ r => (r = true ↔ k.groups.val ≠ []) ⦄ := by
  unfold Keys.has_groups
  step as ⟨b, hb⟩
  simp [hb]
theorem sum_spec (b : Slice U8) : keys.sum b ⦃ r => bytes r.val.val = digest "large-engine/keys" (bytes b.val) ⦄ := by
  simp only [keys.sum, lift, bind_tc_ok, zeroize.Zeroizing.new]
  step with digest_spec "large-engine/keys" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨d, hd⟩
  rw [hd]; simp [joined, parts, Array.make]
theorem head_val : keys.HEAD.val = 132 := by simp [keys.HEAD]
theorem encode_keys (k : Keys) (h : Fit k) : Keys.encode k ⦃ r => bytes r.val.val = storedKeys k ⦄ := by
  have := umax; have := h.terms.small; have := h.pairs; have := groups_small h; have := head_val; have := termBytes_le k.terms
  unfold Keys.encode
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨i, hi⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift,
    bind_tc_ok, uncurry_apply_pair, full_slice]
  step as ⟨e, he⟩
  have le' : e.val.length ≤ 260 := by rwa [← bytes_length, he]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 i) e.deref (by rw [with_capacity_val, deref_val, List.length_nil]; omega) as ⟨x1, h1⟩
  rw [with_capacity_val, List.nil_append, deref_val] at h1
  step with alloc.vec.Vec.push_spec x1 (UScalar.cast .U8 k.me) (by rw [h1]; omega) as ⟨x2, h2⟩
  step with extend_spec x2 k.«name».to_slice (by simp [h2, h1]; omega) as ⟨x3, h3⟩
  step with extend_spec x3 k.holders.to_slice (by simp [h3, h2, h1]; omega) as ⟨x4, h4⟩
  step with flattened k.pairs.deref (by simp; omega) as ⟨f, hf⟩
  have lf : f.val.length = 32 * k.pairs.val.length := by rw [hf, deref_val, flat_length fun x _ => x.property]; rfl
  step with extend_spec x4 f (by simp [h4, h3, h2, h1, lf]; omega) as ⟨x5, h5⟩
  step with flattened k.groups.deref (by simp; omega) as ⟨g, hg⟩
  have lg : g.val.length = 32 * k.groups.val.length := by rw [hg, deref_val, flat_length fun x _ => x.property]; rfl
  step with extend_spec x5 g (by simp [h5, h4, h3, h2, h1, lf, lg]; omega) as ⟨x6, h6⟩
  have e6 : bytes x6.val = body k := by
    rw [h6, h5, h4, h3, h2, h1, hf, hg, body, ← he, ← byte_cast, keyList, keyList, ← flat_bytes, ← flat_bytes]; simp
  step with sum_spec as ⟨s, hs⟩
  step with extend_spec x6 s.val.to_slice (by simp [h6, h5, h4, h3, h2, h1, lf, lg]; omega) as ⟨x7, h7⟩
  rw [h7, bytes_append, to_slice_val, hs, deref_val, e6]; rfl
theorem decode_keys (b : Slice U8) : Keys.decode b ⦃ r => match r with
    | .Ok k => Fit k ∧ Whole k.terms ∧ storedKeys k = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ k, Fit k ∧ Whole k.terms ∧ storedKeys k = bytes b.val ⦄ := by
  have := umax; have := head_val
  have size (k : Keys) (h : Fit k) (w : Whole k.terms) : (body k).length = 132 + 32 * k.terms.n.val + 32 * k.groups.val.length := by
    obtain ⟨_, _, _, _, -, -, -, -, e⟩ := body_whole h w
    simp only [e, List.length_cons, List.length_append, keys_length, bytes_length, Array.property, h.pairs]; simp; omega
  have bad : (∀ k, Fit k → Whole k.terms → bytes b.val = ended "large-engine/keys" (body k) → False) →
      (ok (.Err .Malformed) : Result (core.result.Result Keys Abort)) ⦃ r => match r with
      | .Ok k => Fit k ∧ Whole k.terms ∧ storedKeys k = bytes b.val
      | .Err e => e = .Malformed ∧ ¬ ∃ k, Fit k ∧ Whole k.terms ∧ storedKeys k = bytes b.val ⦄ := fun c =>
    (spec_ok _).2 ⟨rfl, fun ⟨k, h, w, e⟩ => c k h w e.symm⟩
  unfold Keys.decode
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok, full_slice]
  step as ⟨a, ha⟩
  split
  · refine bad fun k h w e => ?_
    have := congrArg List.length e
    rw [ended_length, size k h w, bytes_length] at this; scalar_tac
  have long : 196 ≤ b.val.length := by scalar_tac
  step as ⟨i3, h3⟩
  step as ⟨s, hs, ls⟩
  step with sum_spec as ⟨z, hz⟩
  step as ⟨i5, h5⟩
  step as ⟨s2, hs2, ls2⟩
  have whole : bytes b.val = bytes s.val ++ bytes s2.val := by
    rw [← bytes_append, hs, hs2, h3, h5]; simp [List.slice]
  have l2 : s2.val.length = 64 := by scalar_tac
  have front (k : Keys) (e : bytes b.val = ended "large-engine/keys" (body k)) : bytes s.val = body k ∧ bytes s2.val = digest "large-engine/keys" (body k) :=
    List.append_inj' (whole.symm.trans e) (by rw [bytes_length, l2, digest_length])
  step as ⟨same, hsame⟩
  rw [to_slice_val, ← bytes_inj, hz] at hsame
  split
  swap
  · exact bad fun k _ _ e => ‹¬ _› (hsame.2 (by rw [(front k e).1, (front k e).2]))
  have good := hsame.1 ‹_›
  step as ⟨i7, h7⟩
  step as ⟨u, hu, lu⟩
  obtain rfl : u = s := (Slice.eq_iff _ _).2 (by rw [hu, hs, h7, h3])
  have lu : u.val.length + 64 = b.val.length := by scalar_tac
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  step as ⟨x2, e2⟩
  step as ⟨t, ht⟩
  step as ⟨x3, e3⟩
  obtain ⟨tn, tf, ts, tw⟩ := ht
  simp only [U8.cast_Usize_val_eq] at tn tf ts
  have := x0.hBounds; have := x2.hBounds
  have four : x0 :: x1 :: x2 :: x3 :: u.val.drop 4 = u.val := by
    rw [e0, e1, e2, e3]
    simp only [UScalar.ofNatCore_val_eq, List.getElem_cons_drop, List.drop_zero]
  step as ⟨i15, h15⟩
  step as ⟨e, he⟩
  step with Calls.Terms.valid_spec t (by rw [tw.1]; scalar_tac) as ⟨v, hv⟩
  generalize em : UScalar.cast .Usize x3 = me
  have em : me.val = x3.val := by rw [← em, U8.cast_Usize_val_eq]
  have G : (if v = true then if me < t.n then if u.len = e then ok true else do
        let i18 ← t.n - 1#usize
        let i19 ← 16#usize * i18
        let i20 ← t.n - 2#usize
        let i21 ← i19 * i20
        let i22 ← e + i21
        ok (decide (u.len = i22)) else ok false else ok false) ⦃ g => (g = true ↔ Valid t ∧ me.val < t.n.val ∧
        (u.val.length = e.val ∨ u.val.length = e.val + 32 * (groupsOf t.n.val me.val).length)) ⦄ := by
    split <;> rename_i c
    swap
    · simp [← hv, c]
    have := (hv.1 c).small
    split <;> rename_i c'
    swap
    · simp; scalar_tac
    have c' : me.val < t.n.val := c'
    split <;> rename_i c''
    · exact (spec_ok _).2 (iff_of_true rfl ⟨hv.1 c, c', .inl (by rw [← c'']; simp)⟩)
    have := groups_count c'
    have := Nat.mul_le_mul (show t.n.val - 1 ≤ 256 by omega) (show t.n.val - 2 ≤ 256 by omega)
    step as ⟨j1, g1⟩
    step as ⟨j2, g2⟩
    step as ⟨j3, g3⟩
    step with Usize.mul_spec (x := j2) (y := j3) (by rw [g2, g1, g3, Nat.mul_assoc]; scalar_tac) as ⟨j4, g4⟩
    rw [g2, g1, g3, Nat.mul_assoc] at g4
    step as ⟨j5, g5⟩
    simp [hv.1 c, c']; scalar_tac
  step with G as ⟨g, hg⟩
  split <;> rename_i c
  swap
  · refine bad fun k h w e => c (hg.2 ?_)
    obtain ⟨a, b, c, d, ha, hb, hc, hd, e1⟩ := body_whole h w
    have f := (front k e).1
    have l := size k h w
    rw [← f, bytes_length] at l
    rw [e1, ← four] at f
    simp only [bytes_cons, List.cons.injEq, Fin.ext_iff, byte_val] at f
    obtain rfl : t = k.terms := whole_ext tw w (by omega) (by omega) (by omega)
    obtain rfl : me = k.me := UScalar.eq_of_val_eq (by omega)
    exact ⟨h.terms, h.me, h.groups.imp (fun c => by simp [c] at l; omega) fun c => by omega⟩
  obtain ⟨valid, lt, len⟩ := hg.1 c
  have := valid.small
  have : e.val ≤ u.val.length := by omega
  step with zero_arrays as ⟨p, hp, lp⟩
  step as ⟨i17, h17⟩
  step as ⟨i18, h18⟩
  step with zero_arrays as ⟨q, hq, lq⟩
  simp only [Array.to_slice_mut, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step as ⟨s4, hs4, l4⟩
  step as ⟨c4, e4⟩
  step as ⟨s7, hs7, l7⟩
  step as ⟨c7, e7⟩
  have lp : p.slice.val.length = t.n.val := lp
  step with flattened_mut p.slice (by rw [lp]; simp; omega) as ⟨f, back, lf, hback⟩
  step as ⟨s11, hs11, l11⟩
  have l11' : s11.val.length = 32 * t.n.val := by simp only [Slice.length] at l11; omega
  step as ⟨c11, e11⟩
  have lq : q.slice.val.length = i18.val := lq
  have e18 : 32 * i18.val = u.val.length - e.val := by simp only [Slice.len_val, Slice.length] at h17; omega
  have := u.property
  step with flattened_mut q.slice (by rw [lq]; simp; omega) as ⟨f', back', lf', hback'⟩
  step as ⟨s15, hs15, l15⟩
  have l15' : s15.val.length = 32 * i18.val := by simp only [Slice.length] at l15; omega
  step as ⟨c15, e15⟩
  subst e4 e7 e11 e15
  obtain ⟨q1, q2⟩ := hback c11 (by rw [lp, l11'])
  obtain ⟨q3, q4⟩ := hback' c15 (by rw [lq, l15'])
  refine ⟨⟨valid, lt, q1.trans lp, len.imp (fun c => List.eq_nil_of_length_eq_zero ?_) fun c => ?_, .inl tw⟩, tw, ?_⟩
  · exact (q3.trans lq).trans (by omega)
  · exact (q3.trans lq).trans (by dsimp only; omega)
  rw [whole, ← good]
  refine congrArg (ended "large-engine/keys") (?_ : _ = bytes u.val)
  dsimp only
  rw [termBytes, if_pos tw, keyList, keyList, ← flat_bytes, ← flat_bytes, vec_mk_val (back c11), vec_mk_val (back' c15), q2, q4, filled _ _ (by scalar_tac),
    filled _ _ (by scalar_tac), tn, tf, ts, em, le_one, le_one, le_one, le_one, hs4, hs7, hs11, hs15, he, h15, head_val]
  have cut : u.val.drop 4 = (u.val.drop 4).take 64 ++ ((u.val.drop 68).take 64 ++ ((u.val.drop 132).take (32 * t.n.val) ++
      u.val.drop (132 + 32 * t.n.val))) := by
    rw [← List.drop_drop, List.take_append_drop, show 132 = 68 + 64 from rfl, ← List.drop_drop, List.take_append_drop,
      show 68 = 4 + 64 from rfl, ← List.drop_drop, List.take_append_drop]
  conv_rhs => rw [← four, cut]
  simp only [List.slice, bytes_cons, bytes_append, List.append_assoc, List.cons_append, List.nil_append, Nat.add_sub_cancel_left]

end Refine.LargeEngine.Proof.Pairs
