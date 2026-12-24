import Refine.GlazeLasting.Proof.Store.Marks
import Refine.GlazeLasting.Proof.Use.Trees
/-! # Sizes, the owner and the parts for one partner -/
noncomputable section
namespace Refine.GlazeLasting.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting Classical
open Trees (IsProver IsVerifier)
open GlazeJoined (cut)

theorem sec_new {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.new W x = ok x := rfl
theorem sec_deref {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref W x = ok x := rfl
theorem sec_deref_mut {T : Type} (W : moulin_core.secret.Wipe T) (x : T) :
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W x = ok (x, fun y => y) := rfl
@[step] theorem head_spec : store.HEAD ⦃ r => r.val = 198 ⦄ := by unfold store.HEAD; step*
theorem slice_bytes {s b : List U8} {i j} (h : s = b.slice i j) : bytes s = ((bytes b).drop i).take (j - i) := by rw [h, List.slice, bytes_take, bytes_drop]
theorem two_bytes (l : List U8) (i) (h : i + 1 < l.length) : number (((bytes l).drop i).take 2) = l[i].val + l[i + 1].val * 2 ^ 8 := by
  rw [← bytes_drop, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
  show number [byte l[i], byte l[i + 1]] = _
  simp [number, Nat.ofDigits_cons, mul_comm]
theorem tabled_is {x : alloc.vec.Vec zq.Zq} {v} (rows : Usize) (hr : rows.val = 683) (h : AreZ x.val v) (l : v.length = 31 * 683) : IsTable ⟨rows, x⟩ (tabled v) := by
  have e : (tabled v).length = 683 := by simp [tabled]
  have := h.length
  refine ⟨by rw [e]; exact hr, by rw [e]; exact this.trans l, fun c r hr => ?_⟩
  rw [e] at hr ⊢
  have c31 := c.isLt
  have t : (tabled v)[r]! = fun c => v[683 * c.val + r]! := by
    rw [tabled, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]; rfl
  rw [t, mul_comm]
  exact h.get! (i := 683 * c.val + r) (by omega)
variable [Arith.Laws]
theorem parts_spec : store.parts params.Form.LATE ⦃ p => p.val.map (·.val) = [992, 349355, 62, 10912, 349355] ⦄ := by
  have := usize_big; have := columns_val
  have d : params.Form.LATE.digit.val = 11 := by rw [late_eq]; rfl
  unfold store.parts
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [columns_val, ha] at hb
  step as ⟨c, hc⟩
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  step as ⟨g, hg⟩
  step as ⟨h, hh⟩
  rw [columns_val] at hg
  step as ⟨i, hi⟩
  simp [hi, hh, hg, d, hc, hb, he, hf]
theorem five {p : Std.Array Usize 5#usize} (h : p.val.map (·.val) = [992, 349355, 62, 10912, 349355]) : p.index_usize 0#usize ⦃ r => r.val = 992 ⦄ ∧
    p.index_usize 1#usize ⦃ r => r.val = 349355 ⦄ ∧ p.index_usize 2#usize ⦃ r => r.val = 62 ⦄ ∧ p.index_usize 3#usize ⦃ r => r.val = 10912 ⦄ ∧
    p.index_usize 4#usize ⦃ r => r.val = 349355 ⦄ := by
  have g (i) (hi : i < p.val.length) : p.val[i].val = [992, 349355, 62, 10912, 349355][i]! := by rw [← h, getElem!_pos _ i (by simpa using hi), List.getElem_map]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> step as ⟨x, hx⟩ <;> rw [hx, g] <;> rfl
theorem size_spec (n : Usize) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 32) : store.Store.size params.Form.LATE n ⦃ r => r.val = size n.val ⦄ := by
  have := usize_big
  have t : store.TAG.val = 32 := by simp [store.TAG]
  unfold store.Store.size
  step with parts_spec as ⟨p, hp⟩
  obtain ⟨p0, p1, p2, p3, p4⟩ := five hp
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step with p0 as ⟨x0, e0⟩
  step with p1 as ⟨x1, e1⟩
  step as ⟨y1, f1⟩
  step with p2 as ⟨x2, e2⟩
  step as ⟨y2, f2⟩
  step with p3 as ⟨x3, e3⟩
  step as ⟨y3, f3⟩
  step with p4 as ⟨x4, e4⟩
  step as ⟨y4, f4⟩
  have y : y4.val = 710676 := by omega
  have : e.val * y4.val ≤ 31 * 710676 := by rw [y]; omega
  step as ⟨z, hz⟩
  step as ⟨w, hw⟩
  step as ⟨u, hu⟩
  rw [y, he] at hz
  rw [size]; omega
omit [Arith.Laws] in
theorem owner_spec (key : Std.Array U8 64#usize) (a b c : Usize) : store.owner params.Form.LATE key (Array.make 3#usize [a, b, c]) ⦃ r =>
    bytes r.val = owner (bytes key.val) a.val b.val c.val ⦄ := by
  have := usize_big
  unfold store.owner
  simp only [lift, bind_tc_ok]
  step as ⟨f, hf⟩
  step as ⟨o, ho⟩
  have lo : o.val.length = 3 := by simp [ho, hf]
  step as ⟨o1, h1⟩
  have l1 : o1.val.length = 67 := by simp [h1, lo]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨o2, h2⟩
  simp only [h2, h1, ho, hf, hx, hy, hz, bytes_append, Array.val_to_slice, Array.make_val, owner, ← cast_one, List.append_assoc]
  rfl

theorem take_spec [Trees.Laws] (s : store.Store) (hf : s.form = params.Form.LATE) (lp : s.provers.val.length < 32) (lv : s.verifiers.val.length < 32) (j : Usize)
    (b : Slice U8) (lb : b.val.length = 710676) : s.take j b ⦃ off t => ∃ p v, t = { s with provers := t.provers, verifiers := t.verifiers } ∧
      t.provers.val = s.provers.val ++ [p] ∧ t.verifiers.val = s.verifiers.val ++ [v] ∧
      (off.val = 0 ↔ (parts (bytes s.sid.val) s.party.val j.val (bytes b.val)).isSome) ∧
      ∀ y ∈ parts (bytes s.sid.val) s.party.val j.val (bytes b.val), IsProver p y.1 ∧ IsVerifier v y.2 ⦄ := by
  have := usize_big; have := columns_val
  have d : params.Form.LATE.digit.val = 11 := by rw [late_eq]; rfl
  unfold store.Store.take
  rw [hf]
  step with parts_spec as ⟨p, hp⟩
  obtain ⟨p0, p1, p2, p3, -⟩ := five hp
  obtain ⟨x0, q0, e0⟩ := spec_imp_exists p0; obtain ⟨x1, q1, e1⟩ := spec_imp_exists p1
  obtain ⟨x2, q2, e2⟩ := spec_imp_exists p2; obtain ⟨x3, q3, e3⟩ := spec_imp_exists p3
  step as ⟨rows, hr⟩
  step as ⟨depth, hd⟩
  simp only [q0, q1, q2, q3, bind_tc_ok, lift, sec_new]
  step as ⟨a1, f1⟩
  step as ⟨a1', f1'⟩
  step as ⟨a2, f2⟩
  step as ⟨a1'', f1''⟩
  step as ⟨a2', f2'⟩
  step as ⟨a3, f3⟩
  generalize hat : Array.make 4#usize [x0, a1, a2, a3] = ends
  have g0 : ends.index_usize 0#usize = ok x0 := by rw [← hat]; rfl
  have g1 : ends.index_usize 1#usize = ok a1 := by rw [← hat]; rfl
  have g2 : ends.index_usize 2#usize = ok a2 := by rw [← hat]; rfl
  have g3 : ends.index_usize 3#usize = ok a3 := by rw [← hat]; rfl
  simp only [g0, g1, g2, g3, bind_tc_ok]
  step as ⟨s1, h1, l1⟩
  step as ⟨c1, k1⟩
  rw [columns_val, hr] at k1
  step with Arith.unpack_masked_spec s1 c1 (by omega) as ⟨tags, first, _, t1, t2⟩
  step as ⟨s2, h2, l2⟩
  step as ⟨c2, k2⟩
  rw [columns_val, hr] at k2
  step with Arith.unpack_masked_spec s2 c2 (by simp only [Slice.length] at *; omega) as ⟨keys, second, _, u1, u2⟩
  rw [slice_bytes h1, k1, show a1.val - x0.val = 349355 by omega, e0] at t1 t2
  rw [h2, bytes_drop, k2, show a3.val = 361321 by omega] at u1 u2
  step as ⟨v, hv⟩
  set D : ℕ → ℕ := fun c => number (((bytes b.val).drop (350347 + 2 * c)).take 2) with hD
  unfold store.Store.take_loop
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec U16 × U64) => x.1.val.length = 31 ∧ (∀ c < k, x.1.val[c]!.val = D c) ∧
      (x.2.val = 0 ↔ first.val = 0 ∧ second.val = 0 ∧ ∀ c < k, D c < 2 ^ 11))
    (fun x => nats x.1.val = (List.range 31).map D ∧ (x.2.val = 0 ↔ first.val = 0 ∧ second.val = 0 ∧ ∀ c < 31, D c < 2 ^ 11)) _ _ _ (by simp)
    ⟨by rw [hv, List.length_replicate, columns_val], by simp, by simp⟩ ?_ ?_) ?_
  · intro c it it' ⟨g, off⟩ hc e ⟨lg, I, J⟩
    rw [columns_val] at hc
    dsimp only at lg I J
    simp only [store.Store.take_loop.body, e, bind_tc_ok, lift, g1, sec_deref, sec_deref_mut]
    step as ⟨i1, m1⟩
    step as ⟨i2, m2⟩
    step as ⟨y, hy⟩
    step as ⟨i3, m3⟩
    step as ⟨i4, m4⟩
    step as ⟨i5, m5⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    step as ⟨_, back, _, hb⟩
    subst hb
    have cy : (UScalar.cast .U16 y).val = y.val := by scalar_tac
    have cz : (UScalar.cast .U16 z).val = z.val := by scalar_tac
    have ew : w.val = z.val * 2 ^ 8 := by
      rw [hw, cz, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp only [U16.size, U16.numBits, UScalarTy.numBits]; scalar_tac)
    have dg : (UScalar.cast .U16 y ||| w).val = D c.val := by
      rw [or_high (k := 8) (by scalar_tac) ew, cy, hD]
      dsimp only
      rw [two_bytes _ _ (by omega), hy, hz]
      simp only [show i2.val = 350347 + 2 * c.val by omega, show i5.val = 350347 + 2 * c.val + 1 by omega]
    step as ⟨t, ht⟩
    have ht : t.val = D c.val := by rw [ht, ← dg]; simp
    step as ⟨u, hu⟩
    refine ⟨_, rfl, by simpa using lg, fun k hk => ?_, ?_⟩
    · simp only [alloc.vec.Vec.set_val_eq]
      by_cases q : k = c.val
      · rw [q, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, dg]
      · rw [← I k (by omega), List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
    · have cu : (UScalar.cast .U64 u).val = D c.val / 2 ^ 11 := by rw [show (UScalar.cast .U64 u).val = u.val by scalar_tac, hu, ht, hd, d, Nat.shiftRight_eq_div_pow]
      rw [UScalar.val_or, Nat.or_eq_zero_iff, J, cu, Nat.forall_lt_succ_right, Nat.div_eq_zero_iff]
      simp only [and_assoc]; simp
  · intro it it' ⟨g, off⟩ e ⟨lg, I, J⟩
    simp only [store.Store.take_loop.body, e, bind_tc_ok, spec_ok]
    rw [columns_val] at I J
    refine ⟨_, rfl, List.ext_getElem (by simpa using lg) fun c h1 h2 => ?_, J⟩
    have c31 : c < 31 := by simpa using h2
    have := I c c31
    dsimp only at lg this
    rw [getElem!_pos g.val c (by omega)] at this
    simpa [nats] using this
  rintro ⟨digits, off⟩ ⟨I, J⟩
  dsimp only at I J
  step as ⟨s3, h3, l3⟩
  step as ⟨roots, e4⟩
  step as ⟨s4, h4, l4⟩
  step as ⟨paths, e5⟩
  step as ⟨n, hn⟩
  step as ⟨pv, hpv⟩
  step as ⟨n', hn'⟩
  step as ⟨vv, hvv⟩
  have dd : (cut 2 31 ((bytes b.val).drop 350347)).map number = (List.range 31).map D := by simp only [cut, hD, List.map_map, List.drop_drop]; rfl
  refine ⟨_, _, hpv, hvv, ?_, fun y hy => ?_⟩
  · rw [J, t1, u1, parts, dd]
    cases unpackZ (31 * 683) (((bytes b.val).drop 992).take 349355) <;> cases unpackZ (31 * 683) ((bytes b.val).drop 361321) <;> simp [guard]
    split <;> rename_i c
    · exact iff_of_true c rfl
    · exact iff_of_false c (by simp)
  · simp only [parts, dd, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
    obtain ⟨T, eT, K, eK, _, g, rfl⟩ := hy
    have g : ∀ x ∈ (List.range 31).map D, x < 2 ^ 11 := by by_contra c; simp only [guard, if_neg c] at g; cases g
    have dp : depth.val = 11 := by rw [hd, d]
    have w : 2 ≤ 11 ∧ 11 ≤ 11 := by decide
    have eT : T ∈ unpackZ (31 * 683) (((bytes b.val).drop 992).take 349355) := Option.mem_def.2 eT
    have eK : K ∈ unpackZ (31 * 683) ((bytes b.val).drop 361321) := Option.mem_def.2 eK
    have lT := (unpackZ_length eT).1; have lK := (unpackZ_length eK).1
    have zT := t2 _ eT; have zK := u2 _ eK
    have iT := tabled_is _ hr zT lT; have iK := tabled_is _ hr zK lK
    have lq : (((bytes b.val).drop 350409).take 10912).length = 32 * 11 * 31 := by rw [List.length_take, List.length_drop, bytes_length, lb]; norm_num
    generalize tabled T = T' at iT ⊢
    generalize tabled K = K' at iK ⊢
    refine ⟨⟨hn, ⟨dp, w⟩, ⟨?_, by rw [List.length_take, bytes_length]; omega⟩, iT⟩,
      hn', ⟨dp, w⟩, ⟨I, by simp, g⟩, ⟨?_, lq⟩, iK⟩
    · show bytes roots.val = _
      rw [e4, slice_bytes h3, e0]; rfl
    · show bytes paths.val = _
      rw [e5, slice_bytes h4, show a3.val - a2.val = 10912 by omega, show a2.val = 350409 by omega]
end Refine.GlazeLasting.Store
