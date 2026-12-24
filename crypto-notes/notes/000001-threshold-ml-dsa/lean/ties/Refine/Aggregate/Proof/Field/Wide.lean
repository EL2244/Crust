import Refine.Aggregate.Proof.Field.Lane
import Refine.Aggregate.Proof.Field.Loop
import Refine.Aggregate.Proof.Field.MathTower
open Aggregate.Iop.Fields Refine.Aggregate.Math

namespace Refine.Aggregate.Field
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Math.Field aggregate_verify
open Aggregate.Iop.Fields (K E2 E4 word)
open Aggregate.Circuit (xK)

noncomputable def toW (w : field.Wide 4#usize) : E4 :=
  w7 (toV w.c.val[0]!) (toV w.c.val[1]!) (toV w.c.val[2]!) (toV w.c.val[3]!) (toV w.c.val[4]!) (toV w.c.val[5]!)
    (toV w.c.val[6]!)
def WOk (w : field.Wide 4#usize) : Prop := VOk w.c.val[4]! ∧ VOk w.c.val[5]! ∧ VOk w.c.val[6]!
def WLow (w : field.Wide 4#usize) : Prop := toV w.c.val[4]! = 0 ∧ toV w.c.val[5]! = 0 ∧ toV w.c.val[6]! = 0

theorem idx_ok {α : Type} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize) (h : i.val < n.val) :
    v.index_usize i = ok v.val[i.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Array.index_usize_spec v i (by simpa using h))
  rw [e, getElem!_pos v.val i.val (by simpa using h)]

theorem upd_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α) (h : i.val < n.val) :
    v.update i x = ok (v.set i x) := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (Array.update_spec v i x (by simpa using h))
  exact e

theorem set_get {α : Type} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize) (x : α) (h : i.val < n.val) (j : ℕ) :
    (v.set i x).val[j]! = if j = i.val then x else v.val[j]! := by
  rw [Array.set_val_eq]
  split
  · subst_vars; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]

theorem four {α : Type} (a : Array α 4#usize) : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
  have h : a.val.length = 4 := by simp
  match a.val, h with
  | [x0, x1, x2, x3], _ => exact ⟨_, _, _, _, rfl⟩

theorem toE4_of {e : field.E 4#usize} {a b c d : U64} (h : e.val = [a, b, c, d]) :
    toE4 e = of4 a.val b.val c.val d.val := by
  simp [toE4, h]

theorem toE4_e4 (a : field.E 4#usize) : toE4 a = Field.e4 (word a.val[0]!.val) (word a.val[1]!.val)
    (word a.val[2]!.val) (word a.val[3]!.val) := of4_eq _ _ _ _

theorem toE4_inj {a b : field.E 4#usize} : toE4 a = toE4 b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨a0, a1, a2, a3, ha⟩ := four a
  obtain ⟨b0, b1, b2, b3, hb⟩ := four b
  rw [toE4_of ha, toE4_of hb, of4_inj (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  apply Std.Array.ext
  rw [ha, hb, UScalar.eq_imp _ _ h0, UScalar.eq_imp _ _ h1, UScalar.eq_imp _ _ h2, UScalar.eq_imp _ _ h3]

@[step] theorem E_ZERO_spec :
    field.E.ZERO 4#usize ⦃ e => toE4 e = 0 ∧ e.val = [0#u64, 0#u64, 0#u64, 0#u64] ⦄ := by
  have h : (Array.repeat 4#usize 0#u64).val = [0#u64, 0#u64, 0#u64, 0#u64] := by simp
  have e : field.E.ZERO 4#usize = ok (Array.repeat 4#usize 0#u64) := by simp [field.E.ZERO, massert]
  rw [e, spec_ok]
  exact ⟨by rw [toE4_of h]; exact of4_zero, h⟩

@[step] theorem E_from_k_spec (k : U64) :
    field.E.from_k 4#usize k ⦃ e => toE4 e = algebraMap K E4 (toK k) ⦄ := by
  unfold field.E.from_k
  step as ⟨r, _, hr⟩
  step as ⟨e, he⟩
  rw [toE4_of (a := k) (b := 0#u64) (c := 0#u64) (d := 0#u64) (by simp [he, hr])]
  exact of4_k _

@[step] theorem E_ONE_spec :
    field.E.ONE 4#usize ⦃ e => toE4 e = 1 ⦄ := by
  unfold field.E.ONE
  step as ⟨e, he⟩
  rw [he, toK]
  simp

@[step] theorem E_basis_spec (i : Usize) (h : i.val < 4) :
    field.E.basis 4#usize i ⦃ e => toE4 e = Y ^ i.val ⦄ := by
  unfold field.E.basis
  step as ⟨r, _, hr⟩
  step as ⟨e, he⟩
  have hv : e.val = [0#u64, 0#u64, 0#u64, 0#u64].set i.val 1#u64 := by simp [he, hr]
  generalize i.val = n at h hv ⊢
  interval_cases n
  · rw [toE4_of hv]; exact of4_basis.1
  · rw [toE4_of hv]; exact of4_basis.2.1
  · rw [toE4_of hv]; exact of4_basis.2.2.1
  · rw [toE4_of hv]; exact of4_basis.2.2.2

@[step] theorem E_join_spec (w : Slice U64) :
    field.E.join 4#usize w ⦃ e => e.val = [w.val[0]!, w.val[1]!, w.val[2]!, w.val[3]!] ∧
      toE4 e = of4 w.val[0]!.val w.val[1]!.val w.val[2]!.val w.val[3]!.val ⦄ := by
  unfold field.E.join field.E.join_loop
  refine spec_bind (range_loop _ 4 (fun i (r : Array U64 4#usize) => ∀ j < 4, r.val[j]! = if j < i then w.val[j]! else 0#u64)
    (fun r => ∀ j < 4, r.val[j]! = w.val[j]!) _ _ rfl (by simp) ?_ ?_ ?_) fun r hr => (spec_ok _).2 ?_
  · intro j hj
    interval_cases j <;> simp
  · intro i it it' r hi e hr
    unfold field.E.join_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    split
    · step as ⟨x, hx⟩
      step as ⟨a, ha⟩
      refine ⟨_, rfl, fun j hj => ?_⟩
      rw [ha, set_get _ _ _ hi, hr j hj]
      by_cases c : j = i.val
      · subst c; rw [if_pos rfl, if_pos (by omega), hx, getElem!_pos w.val _ (by scalar_tac)]
      · rw [if_neg c]; congr 1; simp; omega
    · refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
      rw [hr j hj]
      by_cases c : j = i.val
      · subst c
        rw [if_neg (by omega), if_pos (by omega), getElem!_neg w.val _ (by scalar_tac)]; rfl
      · congr 1; simp; omega
  · intro it r e hr
    unfold field.E.join_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => by rw [hr j hj, if_pos hj]⟩
  · obtain ⟨a0, a1, a2, a3, ha⟩ := four r
    have h : r.val = [w.val[0]!, w.val[1]!, w.val[2]!, w.val[3]!] := by
      rw [← hr 0 (by omega), ← hr 1 (by omega), ← hr 2 (by omega), ← hr 3 (by omega), ha]; rfl
    exact ⟨h, toE4_of h⟩

@[step] theorem E_eq_spec (a b : field.E 4#usize) :
    field.E.Insts.CoreCmpPartialEqE.eq a b ⦃ r => r = true ↔ toE4 a = toE4 b ⦄ := by
  rw [show field.E.Insts.CoreCmpPartialEqE.eq a b =
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 a.to_slice b.to_slice by
      simp [field.E.Insts.CoreCmpPartialEqE.eq, core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]]
  refine spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ fun x y => ?_) fun r hr => ?_
  · show ok (decide (x ≠ y)) ⦃ _ ⦄
    simp
  · rw [hr, toE4_inj, Slice.eq_iff]
    simp only [Array.val_to_slice]
    exact ⟨fun h => Std.Array.ext _ _ h, fun h => by rw [h]⟩

@[step] theorem E_is_zero_spec (a : field.E 4#usize) :
    field.E.is_zero a ⦃ r => r = true ↔ toE4 a = 0 ⦄ := by
  unfold field.E.is_zero
  step as ⟨z, hz, _⟩
  step as ⟨r, hr⟩
  rw [hr, hz]

@[step] theorem E_clone_spec (a : field.E 4#usize) :
    field.E.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := by
  unfold field.E.Insts.CoreCloneClone.clone
  simp

@[step] theorem E_add_spec (a b : field.E 4#usize) :
    field.E.Insts.CoreOpsArithAddEE.add a b ⦃ e => toE4 e = toE4 a + toE4 b ⦄ := by
  unfold field.E.Insts.CoreOpsArithAddEE.add field.E.Insts.CoreOpsArithAddEE.add_loop
  refine spec_bind (range_loop _ 4 (fun i (x : field.E 4#usize × Array U64 4#usize) => x.1 = b ∧
      ∀ j < 4, x.2.val[j]!.val = if j < i then a.val[j]!.val ^^^ b.val[j]!.val else a.val[j]!.val)
    (fun r => ∀ j < 4, r.val[j]!.val = a.val[j]!.val ^^^ b.val[j]!.val) _ _ rfl (by simp) ?_ ?_ ?_)
    fun r hr => (spec_ok _).2 ?_
  · exact ⟨rfl, fun j _ => by simp⟩
  · rintro i it it' ⟨o, r⟩ hi e ⟨rfl, hr⟩
    unfold field.E.Insts.CoreOpsArithAddEE.add_loop.body
    dsimp only at hr ⊢; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    simp only [idx_ok (n := 4#usize) _ i hi, upd_ok (n := 4#usize) _ i _ hi, bind_tc_ok, Std.lift]
    refine (spec_ok _).2 ⟨_, rfl, rfl, fun j hj => ?_⟩
    dsimp only
    rw [set_get _ _ _ hi]
    by_cases c : j = i.val
    · subst c
      rw [if_pos rfl, if_pos (by omega), UScalar.val_xor, hr _ hj, if_neg (by omega)]
    · rw [if_neg c, hr j hj]; congr 1; simp; omega
  · rintro it ⟨o, r⟩ e ⟨-, hr⟩
    unfold field.E.Insts.CoreOpsArithAddEE.add_loop.body
    dsimp only at hr ⊢; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => by rw [hr j hj, if_pos hj]⟩
  · rw [toE4, hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega), of4_xor]; rfl

@[step] theorem E_add_assign_spec (a b : field.E 4#usize) :
    field.E.Insts.CoreOpsArithAddAssignE.add_assign a b ⦃ e => toE4 e = toE4 a + toE4 b ⦄ := by
  exact E_add_spec a b

@[step] theorem Wide_zero_spec :
    field.Wide.zero 4#usize ⦃ w => WOk w ∧ WLow w ∧ toW w = 0 ⦄ := by
  unfold field.Wide.zero
  step as ⟨v, _, _, h, hk⟩
  have e : (Array.repeat 7#usize v).val = [v, v, v, v, v, v, v] := by simp
  simp [WOk, WLow, toW, e, h, hk, w7_zero]

@[step] theorem Wide_clone_spec (w : field.Wide 4#usize) :
    field.Wide.Insts.CoreCloneClone.clone w ⦃ r => r = w ⦄ := by
  unfold field.Wide.Insts.CoreCloneClone.clone
  simp

@[step] theorem Wide_add_spec (w o : field.Wide 4#usize) :
    field.Wide.Insts.CoreOpsArithAddWideWide.add w o ⦃ r => (WOk w → WOk o → WOk r) ∧ (WLow w → WLow o → WLow r) ∧ toW r = toW w + toW o ⦄ := by
  unfold field.Wide.Insts.CoreOpsArithAddWideWide.add field.Wide.Insts.CoreOpsArithAddWideWide.add_loop
  rw [if_neg (by decide)]; simp only [bind_tc_ok]
  refine range_loop _ 7 (fun i (r : field.Wide 4#usize) => ∀ j < 7, (i ≤ j → r.c.val[j]! = w.c.val[j]!) ∧ (j < i →
      toV r.c.val[j]! = toV w.c.val[j]! + toV o.c.val[j]! ∧ (VOk w.c.val[j]! → VOk o.c.val[j]! → VOk r.c.val[j]!)))
    _ _ _ rfl (by simp) (fun j _ => ⟨fun _ => rfl, fun h => absurd h (by simp)⟩) ?_ ?_
  · intro i it it' r hi e hr
    unfold field.Wide.Insts.CoreOpsArithAddWideWide.add_loop.body
    dsimp only; rw [e]
    simp only [bind_tc_ok, uncurry_apply_pair, idx_ok (n := 7#usize) _ i hi, upd_ok (n := 7#usize) _ i _ hi]
    step as ⟨v, _, _, h1, h2⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only
    rw [set_get _ _ _ hi]
    by_cases c : j = i.val
    · subst c
      rw [(hr _ hj).1 le_rfl] at h1 h2
      rw [if_pos rfl]
      exact ⟨fun h => by omega, fun _ => ⟨h1, h2⟩⟩
    · rw [if_neg c]
      exact ⟨fun h => (hr j hj).1 (by omega), fun h => (hr j hj).2 (by omega)⟩
  · intro it r e hr
    unfold field.Wide.Insts.CoreOpsArithAddWideWide.add_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have h := fun j (hj : j < 7) => (hr j hj).2 hj
    refine ⟨fun a b => ⟨(h 4 (by omega)).2 a.1 b.1, (h 5 (by omega)).2 a.2.1 b.2.1, (h 6 (by omega)).2 a.2.2 b.2.2⟩,
      fun a b => ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [(h 4 (by omega)).1, a.1, b.1, add_zero]
    · rw [(h 5 (by omega)).1, a.2.1, b.2.1, add_zero]
    · rw [(h 6 (by omega)).1, a.2.2, b.2.2, add_zero]
    · rw [toW, (h 0 (by omega)).1, (h 1 (by omega)).1, (h 2 (by omega)).1, (h 3 (by omega)).1, (h 4 (by omega)).1,
        (h 5 (by omega)).1, (h 6 (by omega)).1, w7_add]; rfl

@[step] theorem Wide_add_assign_spec (w o : field.Wide 4#usize) :
    field.Wide.Insts.CoreOpsArithAddAssignWide.add_assign w o ⦃ r => (WOk w → WOk o → WOk r) ∧ (WLow w → WLow o → WLow r) ∧ toW r = toW w + toW o ⦄ := by
  exact Wide_add_spec w o

theorem halves_spec (a : field.E 4#usize) :
    field.halves a ⦃ (x : clmul.imp.V) (y : clmul.imp.V) => lane x 0 = a.val[0]!.val ∧ lane x 1 = a.val[1]!.val ∧
      lane y 0 = a.val[2]!.val ∧ lane y 1 = a.val[3]!.val ⦄ := by
  have e : (4#usize - 1#usize : Result Usize) = ok 3#usize := by
    obtain ⟨x, e, h⟩ := spec_imp_exists (Usize.sub_spec (x := 4#usize) (y := 1#usize) (by simp))
    rw [e]; congr 1; scalar_tac
  unfold field.halves
  simp (disch := decide) only [idx_ok, bind_tc_ok, if_true, e]
  step as ⟨x, h0, h1⟩
  step as ⟨y, h2, h3⟩
  exact ⟨h0, h1, h2, h3⟩

theorem kara_spec (HW : Bool) (a b : clmul.imp.V) :
    field.kara HW a b ⦃ r => toV r.val[0]! = word (lane a 0) * word (lane b 0) ∧
      toV r.val[1]! = word (lane a 1) * word (lane b 0) + word (lane a 0) * word (lane b 1) ∧
      toV r.val[2]! = word (lane a 1) * word (lane b 1) ∧ VOk r.val[0]! ∧ VOk r.val[1]! ∧ VOk r.val[2]! ⦄ := by
  unfold field.kara
  step as ⟨lo, l1, l2⟩
  step as ⟨hi, h1, h2⟩
  split
  · step as ⟨v, v1, v2⟩
    step as ⟨u, u1, u2⟩
    step as ⟨m, _, _, m1, m2⟩
    exact ⟨l1, by rw [← v1, ← u1]; exact m1, h1, l2, m2 v2 u2, h2⟩
  · step as ⟨v, v1, _⟩
    step as ⟨s, s1, _, _, _⟩
    step as ⟨u, u1, _⟩
    step as ⟨t, t1, _, _, _⟩
    step as ⟨p, p1, p2⟩
    step as ⟨q, _, _, q1, q2⟩
    step as ⟨m, _, _, m1, m2⟩
    refine ⟨l1, ?_, h1, l2, m2 (q2 p2 l2) h2, h2⟩
    show toV m = _
    replace p1 : toV p = word (lane s 0) * word (lane t 0) := p1
    rw [s1, t1, v1, u1, word_xor, word_xor] at p1
    rw [m1, q1, p1, l1, h1]
    exact kara_mid _ _ _ _

@[step] theorem wide_spec (HW : Bool) (a b : field.E 4#usize) :
    field.wide HW a b ⦃ w => WOk w ∧ toW w = toE4 a * toE4 b ⦄ := by
  unfold field.wide
  refine spec_bind (halves_spec a) fun (a0, a1) ⟨ha0, ha1, ha2, ha3⟩ => ?_
  refine spec_bind (halves_spec b) fun (b0, b1) ⟨hb0, hb1, hb2, hb3⟩ => ?_
  step as ⟨z, _, _, _, _⟩
  rw [if_neg (by decide)]
  step with kara_spec as ⟨l, l0, l1, l2, lk0, lk1, lk2⟩
  step with kara_spec as ⟨h, h0, h1, h2, hk0, hk1, hk2⟩
  step as ⟨s, s0, s1, _, _⟩
  step as ⟨t, t0, t1, _, _⟩
  step with kara_spec as ⟨m, m0, m1, m2, mk0, mk1, mk2⟩
  simp (disch := decide) only [idx_ok, bind_tc_ok]
  step as ⟨x, _, _, x1, x2⟩
  step as ⟨y8, _, _, y81, _⟩
  step as ⟨y9, _, _, y91, _⟩
  step as ⟨y12, _, _, y121, _⟩
  step as ⟨y14, _, _, y141, _⟩
  step as ⟨y17, _, _, y171, y172⟩
  step as ⟨y18, _, _, y181, y182⟩
  refine ⟨⟨y182 (y172 mk2 hk2) (x2 lk2 hk0), hk1, hk2⟩, ?_⟩
  show w7 (toV l.val[0]!) (toV l.val[1]!) (toV y9) (toV y14) (toV y18) (toV h.val[1]!) (toV h.val[2]!) = _
  rw [y91, y81, y141, y121, y181, y171, x1, toE4_e4, toE4_e4]
  rw [s0, t0, word_xor, word_xor] at m0
  rw [s0, s1, t0, t1, word_xor, word_xor, word_xor, word_xor] at m1
  rw [s1, t1, word_xor, word_xor] at m2
  simp only [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3] at *
  exact w7_wide _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l0 l1 l2 h0 h1 h2 m0 m1 m2

@[step] theorem wide_k_spec (HW : Bool) (a : field.E 4#usize) (k : U64) :
    field.wide_k HW a k ⦃ w => WOk w ∧ WLow w ∧ toW w = toE4 a * algebraMap K E4 (toK k) ⦄ := by
  unfold field.wide_k
  refine spec_bind (halves_spec a) fun (a0, a1) ⟨ha0, ha1, ha2, ha3⟩ => ?_
  step as ⟨k1, hk, _⟩
  step as ⟨z, _, _, z1, z2⟩
  step as ⟨v0, p0, _⟩
  step as ⟨v1, p1, _⟩
  step as ⟨v2, p2, _⟩
  rw [if_pos trivial]
  step as ⟨v3, p3, _⟩
  refine ⟨⟨z2, z2, z2⟩, ⟨z1, z1, z1⟩, ?_⟩
  show w7 (toV v0) (toV v1) (toV v2) (toV v3) (toV z) (toV z) (toV z) = _
  rw [p0, p1, p2, p3, z1, toE4_e4, ← ha0, ← ha1, ← ha2, ← ha3, toK, ← hk]
  exact w7_wide_k _ _ _ _ _

theorem from_words_spec (a b c d : U64) :
    field.E.from_words 4#usize a b c d ⦃ e => toE4 e = Field.e4 (word a.val) (word b.val) (word c.val) (word d.val) ⦄ := by
  unfold field.E.from_words
  dsimp only
  step as ⟨r1, h1⟩
  step as ⟨r2, h2⟩
  step as ⟨_, back, _, h3⟩
  simp only [if_true]
  step as ⟨i, hi⟩
  step as ⟨r4, h4⟩
  have hi : i.val = 3 := by scalar_tac
  rw [toE4_of (a := a) (b := b) (c := c) (d := d) (by simp [h4, h3, h2, h1, hi])]
  exact of4_eq _ _ _ _

@[step] theorem Wide_reduce_low_spec (HW : Bool) (w : field.Wide 4#usize) (h : WLow w) :
    field.Wide.reduce_low HW w ⦃ e => toE4 e = toW w ⦄ := by
  unfold field.Wide.reduce_low
  simp (disch := decide) only [idx_ok, bind_tc_ok, clmul.imp.V.get]
  rw [if_neg (by decide)]
  step as ⟨x, x0, x1⟩
  step as ⟨y, y0, y1⟩
  refine spec_mono (from_words_spec _ _ _ _) fun e he => ?_
  rw [he, toW, h.1, h.2.1, h.2.2, ← w7_reduce_low]
  exact congr (congr (congr (congrArg _ x0) x1) y0) y1

@[step] theorem Wide_reduce_with_spec (HW : Bool) (w : field.Wide 4#usize) (h : WOk w) :
    field.Wide.reduce_with HW w ⦃ e => toE4 e = toW w ⦄ := by
  obtain ⟨k4, k5, k6⟩ := h
  unfold field.Wide.reduce_with
  rw [if_neg (by decide)]
  simp (disch := decide) only [idx_ok, bind_tc_ok, clmul.imp.V.get]
  step as ⟨c5, _, _, c5e, c5k⟩
  replace c5k := c5k k5 k6
  step as ⟨c4, _, _, c4e, c4k⟩
  replace c4k := c4k k4 c5k
  step as ⟨v4, _, _, v4e, _⟩
  step as ⟨v7, _, _, v7e, _⟩
  step as ⟨v8, v8e⟩
  step as ⟨v9, _, _, v9e, _⟩
  step as ⟨lo, lo0, lo1⟩
  step as ⟨v12, _, _, v12e, _⟩
  step as ⟨v13, v13e⟩
  step as ⟨c2, _, _, c2e, _⟩
  step as ⟨v16, _, _, v16e, _⟩
  step as ⟨v18, _, _, v18e, _⟩
  step as ⟨v20, v20e⟩
  step as ⟨c3, _, _, c3e, _⟩
  refine spec_bind (Pₘ := fun hi => word (lane hi 0) = toV c2 ∧ word (lane hi 1) = toV c3) ?_ fun hi ⟨hi0, hi1⟩ => ?_
  · split
    · step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨r, r0, r1⟩
      rw [r0, r1]; exact ⟨hp, hq⟩
    · exact V_reduce_spec _ _
  refine spec_mono (from_words_spec _ _ _ _) fun e he => ?_
  rw [v4e, c4e, c5e] at lo0
  rw [v9e, v7e, v8e, c4e, c5e] at lo1
  rw [c2e, v12e, v13e, c5e] at hi0
  rw [c3e, v18e, v16e, v20e] at hi1
  rw [he, toW, ← w7_reduce_with]
  exact congr (congr (congr (congrArg _ lo0) lo1) hi0) hi1

@[step] theorem Wide_reduce_spec (w : field.Wide 4#usize) (h : WOk w) :
    field.Wide.reduce w ⦃ e => toE4 e = toW w ⦄ := by
  unfold field.Wide.reduce clmul.hw
  simp only [bind_tc_ok]
  split
  · exact Wide_reduce_with_spec _ _ h
  · exact Wide_reduce_with_spec _ _ h

theorem E_mul_wide_spec (a b : field.E 4#usize) :
    field.E.mul_wide a b ⦃ w => WOk w ∧ toW w = toE4 a * toE4 b ⦄ := by
  unfold field.E.mul_wide clmul.hw
  simp only [bind_tc_ok]
  split
  · exact wide_spec _ _ _
  · exact wide_spec _ _ _

theorem E_mul_k_wide_spec (a : field.E 4#usize) (k : U64) :
    field.E.mul_k_wide a k ⦃ w => WOk w ∧ WLow w ∧ toW w = toE4 a * algebraMap K E4 (toK k) ⦄ := by
  unfold field.E.mul_k_wide clmul.hw
  simp only [bind_tc_ok]
  split
  · exact wide_k_spec _ _ _
  · exact wide_k_spec _ _ _

@[step] theorem Wide_add_mul_spec (w : field.Wide 4#usize) (a b : field.E 4#usize) (h : WOk w) :
    field.Wide.add_mul w a b ⦃ w' => WOk w' ∧ toW w' = toW w + toE4 a * toE4 b ⦄ := by
  unfold field.Wide.add_mul
  step with E_mul_wide_spec as ⟨p, p1, p2⟩
  step as ⟨r, r1, _, r2⟩
  exact ⟨r1 h p1, by rw [r2, p2]⟩

@[step] theorem Wide_add_mul_k_spec (w : field.Wide 4#usize) (a : field.E 4#usize) (k : U64) (h : WOk w) :
    field.Wide.add_mul_k w a k ⦃ w' => WOk w' ∧ toW w' = toW w + toE4 a * algebraMap K E4 (toK k) ⦄ := by
  unfold field.Wide.add_mul_k
  step with E_mul_k_wide_spec as ⟨p, p1, _, p2⟩
  step as ⟨r, r1, _, r2⟩
  exact ⟨r1 h p1, by rw [r2, p2]⟩

@[step] theorem Wide_add_e_spec (w : field.Wide 4#usize) (a : field.E 4#usize) (h : WOk w) :
    field.Wide.add_e w a ⦃ w' => WOk w' ∧ toW w' = toW w + toE4 a ⦄ := by
  unfold field.Wide.add_e field.Wide.add_e_loop
  refine range_loop _ 4 (fun i (x : field.Wide 4#usize × field.E 4#usize) => x.2 = a ∧ ∀ j,
      (i ≤ j → x.1.c.val[j]! = w.c.val[j]!) ∧ (j < i → toV x.1.c.val[j]! = toV w.c.val[j]! + word a.val[j]!.val))
    _ _ _ rfl (by simp) ⟨rfl, fun j => ⟨fun _ => rfl, fun h => absurd h (by simp)⟩⟩ ?_ ?_
  · rintro i it it' ⟨r, o⟩ hi e ⟨rfl, hr⟩
    have hi7 : i.val < 7 := by omega
    unfold field.Wide.add_e_loop.body
    dsimp only at hr ⊢; rw [e]
    simp only [bind_tc_ok, uncurry_apply_pair, idx_ok (n := 7#usize) _ i hi7, upd_ok (n := 7#usize) _ i _ hi7,
      idx_ok (n := 4#usize) _ i hi]
    step as ⟨u, u0, u1⟩
    step as ⟨v, _, _, h1, _⟩
    refine ⟨_, rfl, rfl, fun j => ?_⟩
    dsimp only
    rw [set_get _ _ _ hi7]
    by_cases c : j = i.val
    · subst c
      rw [(hr _).1 le_rfl, toV.eq_1 u, u0, u1] at h1
      rw [if_pos rfl]
      exact ⟨fun h => by omega, fun _ => by rw [h1]; congr 1; exact wideK_word (by scalar_tac)⟩
    · rw [if_neg c]
      exact ⟨fun h => (hr j).1 (by omega), fun h => (hr j).2 (by omega)⟩
  · rintro it ⟨r, o⟩ e ⟨-, hr⟩
    unfold field.Wide.add_e_loop.body
    dsimp only at hr ⊢; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [WOk, toW, (hr 0).2 (by omega), (hr 1).2 (by omega), (hr 2).2 (by omega), (hr 3).2 (by omega),
      (hr 4).1 (by omega), (hr 5).1 (by omega), (hr 6).1 (by omega), w7_add_e, toE4_e4]
    exact ⟨h, rfl⟩

@[step] theorem mul_spec (HW : Bool) (a b : field.E 4#usize) :
    field.mul HW a b ⦃ e => toE4 e = toE4 a * toE4 b ⦄ := by
  unfold field.mul
  step as ⟨w, w1, w2⟩
  step as ⟨e, he⟩
  rw [he, w2]

@[step] theorem E_mul_spec (a b : field.E 4#usize) :
    field.E.Insts.CoreOpsArithMulEE.mul a b ⦃ e => toE4 e = toE4 a * toE4 b ⦄ := by
  unfold field.E.Insts.CoreOpsArithMulEE.mul clmul.hw
  simp only [bind_tc_ok]
  split
  · exact mul_spec _ _ _
  · exact mul_spec _ _ _

@[step] theorem E_mul_assign_spec (a b : field.E 4#usize) :
    field.E.Insts.CoreOpsArithMulAssignE.mul_assign a b ⦃ e => toE4 e = toE4 a * toE4 b ⦄ := by
  exact E_mul_spec a b

theorem mul_k_spec (HW : Bool) (a : field.E 4#usize) (k : U64) :
    field.mul_k HW a k ⦃ e => toE4 e = toE4 a * algebraMap K E4 (toK k) ⦄ := by
  unfold field.mul_k
  step as ⟨w, _, w1, w2⟩
  step as ⟨e, he⟩
  rw [he, w2]

@[step] theorem E_mul_k_spec (a : field.E 4#usize) (k : U64) :
    field.E.mul_k a k ⦃ e => toE4 e = toE4 a * algebraMap K E4 (toK k) ⦄ := by
  unfold field.E.mul_k clmul.hw
  simp only [bind_tc_ok]
  split
  · exact mul_k_spec _ _ _
  · exact mul_k_spec _ _ _

end Refine.Aggregate.Field

namespace Aggregate.Reader
export Refine.Aggregate.Field (toW WOk WLow toE4_inj E_ZERO_spec E_from_k_spec E_ONE_spec E_basis_spec E_join_spec E_eq_spec E_is_zero_spec E_clone_spec E_add_spec E_add_assign_spec Wide_zero_spec Wide_clone_spec Wide_add_spec Wide_add_assign_spec Wide_reduce_low_spec Wide_reduce_with_spec Wide_reduce_spec Wide_add_mul_spec Wide_add_mul_k_spec Wide_add_e_spec E_mul_spec E_mul_assign_spec E_mul_k_spec)
end Aggregate.Reader
