import Refine.MoulinHelped.Core.Proof.Field.Extension
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Rust.MoulinMajority.Funs.Extension
import Rust.Std.SpecLoop
open Common Moulin MoulinMajority MoulinMajority.Check MoulinMajority.ResharingField
/-! # The extension fields of the check, as the model's fields

An element of F[Z]/(Z^N - a) holds its N values, the coefficient of Z^0 first. Each call computes in the ring; a is 7 mod P
and 5 mod q, which the code picks by the modulus. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Ext
open Polynomial Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Refine.Helped (Laws ElemLaws)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) {N : Usize} (a : ZMod m) [NeZero N.val]

/-- Value c of an element. -/
def at' (e : extension.Ext F N) (c : Fin N.val) : F := e.val[c.val]'(by have := e.property; omega)
/-- The element e holds v. -/
def ExtIs (e : extension.Ext F N) (v : Extension.Root a N.val) : Prop :=
  ∀ c : Fin N.val, L.good (at' e c) ∧ L.val (at' e c) = Extension.vals a N.val v c
/-- The matrix M is that of the product with v. -/
def MatrixIs (M : Array (Array F N) N) (v : Extension.Root a N.val) : Prop :=
  ∀ c s : Fin N.val, ∃ (h1 : c.val < M.val.length) (h2 : s.val < (M.val[c.val]).val.length),
    L.good ((M.val[c.val]).val[s.val]) ∧ L.val ((M.val[c.val]).val[s.val]) = Extension.row a N.val (Extension.vals a N.val v) c s
/-- The element that e holds. -/
def valOf (e : extension.Ext F N) : Extension.Root a N.val := (Extension.vals a N.val).symm fun c => L.val (at' e c)
theorem extIs_iff {e : extension.Ext F N} {v} : ExtIs L a e v ↔ (∀ c, L.good (at' e c)) ∧ valOf L a e = v :=
  ⟨fun h => ⟨fun c => (h c).1, (LinearEquiv.symm_apply_eq _).2 (funext fun c => (h c).2)⟩,
    fun ⟨h, e⟩ c => ⟨h c, by rw [← e, valOf, LinearEquiv.apply_symm_apply]⟩⟩
variable {L a} in
theorem ExtIs.unique {e : extension.Ext F N} {u v} (h : ExtIs L a e u) (h' : ExtIs L a e v) : u = v :=
  ((extIs_iff L a).1 h).2.symm.trans ((extIs_iff L a).1 h').2
variable {L a} in
theorem ExtIs.inj {x y : extension.Ext F N} {u} (h : ExtIs L a x u) (h' : ExtIs L a y u) : x = y :=
  Aeneas.Std.Array.ext _ _ (List.ext_getElem (x.property.trans y.property.symm) fun i h1 _ =>
    have hi : i < N.val := x.property ▸ h1
    L.inj (h ⟨i, hi⟩).1 (h' ⟨i, hi⟩).1 ((h ⟨i, hi⟩).2.trans (h' ⟨i, hi⟩).2.symm))
variable {L a} in
/-- The values of an element as a list. -/
theorem ExtIs.list {e : extension.Ext F N} {v} (h : ExtIs L a e v) :
    (∀ x ∈ e.val, L.good x) ∧ e.val.map L.val = List.ofFn (Extension.vals a N.val v) :=
  ⟨fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (h ⟨i, e.property ▸ hi⟩).1,
    List.ext_getElem (by simp) fun i h1 _ => by simpa [at'] using (h ⟨i, by simpa using h1⟩).2⟩
/-- The code's constant for the ring of this modulus. -/
def Names : Prop := (if m = Moulin.P then (7 : ZMod m) else 5) = a

theorem at'_set (e : extension.Ext F N) (j : Usize) (x : F) (c : Fin N.val) :
    at' (Std.Array.set e j x) c = if c.val = j.val then x else at' e c := by
  unfold at'; simp only [Std.Array.set_val_eq, List.getElem_set]; split_ifs <;> first | rfl | omega
theorem at'_repeat (z : F) (c : Fin N.val) : at' (Std.Array.repeat N z) c = z := by
  unfold at'; simp [Std.Array.repeat]
theorem of_spec (x : F) (hx : L.good x) : extension.Ext.of N I x ⦃ e => ExtIs L a e (algebraMap (ZMod m) _ (L.val x)) ⦄ := by
  unfold extension.Ext.of
  obtain ⟨z, ez, hz1, hz2⟩ := spec_imp_exists L.zero
  rw [ez, bind_tc_ok]
  step as ⟨e, he⟩
  · have := NeZero.pos N.val; scalar_tac
  intro c
  rw [Extension.vals_algebraMap, he, at'_set, at'_repeat]
  by_cases h0 : c = 0
  · subst h0; simp [hx]
  · have : c.val ≠ (0#usize : Usize).val := fun e => h0 (Fin.ext (by simpa using e))
    simp [this, h0, hz1, hz2]
theorem zero_spec : extension.Ext.ZERO N I ⦃ e => ExtIs L a e 0 ⦄ := by
  unfold extension.Ext.ZERO
  obtain ⟨z, ez, hz1, hz2⟩ := spec_imp_exists L.zero
  rw [ez, bind_tc_ok]
  refine spec_mono (of_spec L a z hz1) fun e he => ?_
  rwa [hz2, map_zero] at he
theorem one_spec : extension.Ext.ONE N I ⦃ e => ExtIs L a e 1 ⦄ := by
  unfold extension.Ext.ONE
  obtain ⟨z, ez, hz1, hz2⟩ := spec_imp_exists L.one
  rw [ez, bind_tc_ok]
  refine spec_mono (of_spec L a z hz1) fun e he => ?_
  rwa [hz2, map_one] at he
/-- Element i of a row of values. -/
theorem at_spec (values : Slice F) (i : Usize) (h : N.val * i.val + N.val ≤ values.val.length) (hg : ∀ x ∈ values.val, L.good x) :
    extension.Ext.at N I values i ⦃ e => ExtIs L a e ((Extension.vals a N.val).symm fun c =>
      L.val (values.val[N.val * i.val + c.val]'(by have := c.isLt; omega))) ⦄ := by
  have hNp := NeZero.pos N.val
  have hl := values.property
  have e0 : N.val * (i.val + 1) = N.val * i.val + N.val := by ring
  have hi : i.val + 1 ≤ N.val * (i.val + 1) := Nat.le_mul_of_pos_left _ hNp
  unfold extension.Ext.at
  refine spec_bind (zero_spec L a) fun z _ => ?_
  step as ⟨s, back, es, eb⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [e2, e0] at e3
  step as ⟨s1, h1, h2⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by have := z.property; simp only [Slice.length, es]; scalar_tac)) ?_
  intro s2 es2
  rw [es2]
  refine (spec_ok _).2 fun c => ?_
  have hc := c.isLt
  have ev : (back s1).val = s1.val := by rw [eb]; exact Array.from_slice_val _ _ (by scalar_tac)
  have : at' (back s1) c = values.val[N.val * i.val + c.val]'(by omega) := by
    unfold at'; simp only [ev, h1, List.slice, List.getElem_take, List.getElem_drop, e1]
  rw [this, LinearEquiv.apply_symm_apply]
  exact ⟨hg _ (List.getElem_mem _), rfl⟩
theorem add_spec {x y : extension.Ext F N} {u v} (hx : ExtIs L a x u) (hy : ExtIs L a y v) :
    extension.Ext.Insts.CoreOpsArithAddExtExt.add I x y ⦃ e => ExtIs L a e (u + v) ⦄ := by
  unfold extension.Ext.Insts.CoreOpsArithAddExtExt.add extension.Ext.Insts.CoreOpsArithAddExtExt.add_loop
  let J (k : ℕ) (st : extension.Ext F N × extension.Ext F N) : Prop := st.2 = y ∧ ∀ c : Fin N.val,
    L.good (at' st.1 c) ∧ L.val (at' st.1 c) = if c.val < k then Extension.vals a N.val (u + v) c else Extension.vals a N.val u c
  refine spec_mono (Rust.range_loop _ N.val J (fun e => J N.val (e, y)) _ (x, y) (by simp) (by simp)
    ⟨rfl, fun c => by simpa using hx c⟩ ?_ ?_) fun e he c => ?_
  · intro j it it' st hj e ⟨h2, I⟩
    unfold extension.Ext.Insts.CoreOpsArithAddExtExt.add_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨t1, e1⟩
    step as ⟨t2, e2⟩
    have g1 := I ⟨j.val, hj⟩; have g2 := hy ⟨j.val, hj⟩
    have r1 : t1 = at' st.1 ⟨j.val, hj⟩ := e1
    have r2 : t2 = at' y ⟨j.val, hj⟩ := by rw [e2, h2]; rfl
    refine spec_bind (L.add t1 t2 (r1 ▸ g1.1) (r2 ▸ g2.1)) fun t3 ⟨g3, v3⟩ => ?_
    step as ⟨z, ez⟩
    refine ⟨(z, st.2), rfl, h2, fun c => ?_⟩
    rw [ez, at'_set]
    by_cases hc : c.val = j.val
    · have hc' : c = ⟨j.val, hj⟩ := Fin.ext hc
      subst hc'
      simp only [if_true, Nat.lt_succ_self, if_true]
      refine ⟨g3, ?_⟩
      rw [v3, r1, r2, g1.2, g2.2, if_neg (Nat.lt_irrefl _), map_add, Pi.add_apply]
    · rw [if_neg hc]
      refine ⟨(I c).1, (I c).2.trans ?_⟩
      by_cases h3 : c.val < j.val
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
  · intro it st e I
    unfold extension.Ext.Insts.CoreOpsArithAddExtExt.add_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨st.1, rfl, ?_⟩
    obtain ⟨h2, h3⟩ := I; exact ⟨rfl, h3⟩
  · obtain ⟨-, h⟩ := he; simpa using h c
theorem sub_spec {x y : extension.Ext F N} {u v} (hx : ExtIs L a x u) (hy : ExtIs L a y v) :
    extension.Ext.Insts.CoreOpsArithSubExtExt.sub I x y ⦃ e => ExtIs L a e (u - v) ⦄ := by
  unfold extension.Ext.Insts.CoreOpsArithSubExtExt.sub extension.Ext.Insts.CoreOpsArithSubExtExt.sub_loop
  let J (k : ℕ) (st : extension.Ext F N × extension.Ext F N) : Prop := st.2 = y ∧ ∀ c : Fin N.val,
    L.good (at' st.1 c) ∧ L.val (at' st.1 c) = if c.val < k then Extension.vals a N.val (u - v) c else Extension.vals a N.val u c
  refine spec_mono (Rust.range_loop _ N.val J (fun e => J N.val (e, y)) _ (x, y) (by simp) (by simp)
    ⟨rfl, fun c => by simpa using hx c⟩ ?_ ?_) fun e he c => ?_
  · intro j it it' st hj e ⟨h2, I⟩
    unfold extension.Ext.Insts.CoreOpsArithSubExtExt.sub_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨t1, e1⟩
    step as ⟨t2, e2⟩
    have g1 := I ⟨j.val, hj⟩; have g2 := hy ⟨j.val, hj⟩
    have r1 : t1 = at' st.1 ⟨j.val, hj⟩ := e1
    have r2 : t2 = at' y ⟨j.val, hj⟩ := by rw [e2, h2]; rfl
    refine spec_bind (L.sub t1 t2 (r1 ▸ g1.1) (r2 ▸ g2.1)) fun t3 ⟨g3, v3⟩ => ?_
    step as ⟨z, ez⟩
    refine ⟨(z, st.2), rfl, h2, fun c => ?_⟩
    rw [ez, at'_set]
    by_cases hc : c.val = j.val
    · have hc' : c = ⟨j.val, hj⟩ := Fin.ext hc
      subst hc'
      simp only [if_true, Nat.lt_succ_self, if_true]
      refine ⟨g3, ?_⟩
      rw [v3, r1, r2, g1.2, g2.2, if_neg (Nat.lt_irrefl _), map_sub, Pi.sub_apply]
    · rw [if_neg hc]
      refine ⟨(I c).1, (I c).2.trans ?_⟩
      by_cases h3 : c.val < j.val
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
  · intro it st e I
    unfold extension.Ext.Insts.CoreOpsArithSubExtExt.sub_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨st.1, rfl, ?_⟩
    obtain ⟨h2, h3⟩ := I; exact ⟨rfl, h3⟩
  · obtain ⟨-, h⟩ := he; simpa using h c
theorem scale_spec {x : extension.Ext F N} {u} (hx : ExtIs L a x u) (w : F) (hw : L.good w) :
    extension.Ext.scale I x w ⦃ e => ExtIs L a e (L.val w • u) ⦄ := by
  unfold extension.Ext.scale extension.Ext.scale_loop
  let J (k : ℕ) (st : extension.Ext F N) : Prop := ∀ c : Fin N.val,
    L.good (at' st c) ∧ L.val (at' st c) = if c.val < k then Extension.vals a N.val (L.val w • u) c else Extension.vals a N.val u c
  refine spec_mono (Rust.range_loop _ N.val J (fun e => J N.val e) _ x (by simp) (by simp)
    (fun c => by simpa using hx c) ?_ ?_) fun e he c => ?_
  · intro j it it' st hj e I
    unfold extension.Ext.scale_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨t1, e1⟩
    have g1 := I ⟨j.val, hj⟩
    have r1 : t1 = at' st ⟨j.val, hj⟩ := e1
    refine spec_bind (L.mul t1 w (r1 ▸ g1.1) hw) fun t3 ⟨g3, v3⟩ => ?_
    step as ⟨z, ez⟩
    refine ⟨z, rfl, fun c => ?_⟩
    rw [ez, at'_set]
    by_cases hc : c.val = j.val
    · have hc' : c = ⟨j.val, hj⟩ := Fin.ext hc
      subst hc'
      simp only [if_true, Nat.lt_succ_self, if_true]
      refine ⟨g3, ?_⟩
      rw [v3, r1, g1.2, if_neg (Nat.lt_irrefl _), map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · rw [if_neg hc]
      refine ⟨(I c).1, (I c).2.trans ?_⟩
      by_cases h3 : c.val < j.val
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
  · intro it st e I
    unfold extension.Ext.scale_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨st, rfl, I⟩
  · simpa using he c
theorem fin_sub_val {d : ℕ} (c s : Fin d) : (c - s).val = if s.val ≤ c.val then c.val - s.val else d + c.val - s.val := by
  have := c.isLt; have := s.isLt
  rw [Fin.sub_def]; simp only
  split_ifs with h
  · rw [show d - s.val + c.val = d + (c.val - s.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem matrix_spec (hn : Names a) (hN : N.val * N.val < 2 ^ 32) {x : extension.Ext F N} {u} (hx : ExtIs L a x u) :
    extension.Ext.matrix I x ⦃ M => MatrixIs L a M u ⦄ := by
  have hNp := NeZero.pos N.val
  have hN16 : N.val < 65536 := by nlinarith
  unfold extension.Ext.matrix extension.Ext.matrix_loop
  obtain ⟨z, ez, hz1, hz2⟩ := spec_imp_exists L.zero
  rw [ez, bind_tc_ok]
  obtain ⟨pm, epm, hpm⟩ := spec_imp_exists (show field.Fp.Insts.Moulin_coreFieldScalar.MODULUS ⦃ r => r.val = Moulin.P ⦄ from
    fpLaws.modulus)
  obtain ⟨mm, emm, hmm⟩ := spec_imp_exists L.modulus
  simp only [emm, bind_tc_ok]
  simp only [epm, bind_tc_ok]
  have hw7 : (if mm = pm then (7#i64 : I64) else 5#i64).val = (if m = Moulin.P then 7 else 5 : ℤ) := by
    by_cases h : m = Moulin.P
    · rw [if_pos (by apply UScalar.eq_of_val_eq; rw [hmm, hpm, h]), if_pos h]; rfl
    · rw [if_neg (fun e => h (by rw [← hmm, ← hpm, e])), if_neg h]; rfl
  have ew : (if mm = pm then ok 7#i64 else ok 5#i64 : Result I64) = ok (if mm = pm then 7#i64 else 5#i64) := by split_ifs <;> rfl
  simp only [ew, bind_tc_ok]
  obtain ⟨w, eww, hw1, hw2⟩ := spec_imp_exists (L.small (if mm = pm then 7#i64 else 5#i64))
  simp only [eww, bind_tc_ok]
  have wv : L.val w = a := by
    rw [hw2, hw7, ← hn]; split_ifs <;> simp
  step as ⟨nn, enn⟩
  let J (k : ℕ) (st : extension.Ext F N × Std.Array (Std.Array F N) N) : Prop := st.1 = x ∧ ∀ c s : Fin N.val,
    let e := (st.2.val[c.val]'(by have := st.2.property; omega)).val[s.val]'(by have := (st.2.val[c.val]'(by have := st.2.property; omega)).property; omega)
    k ≤ c.val * N.val + s.val ∨ (L.good e ∧ L.val e = Extension.row a N.val (Extension.vals a N.val u) c s)
  refine spec_mono (Rust.range_loop _ (N.val * N.val) J (fun M => J (N.val * N.val) (x, M)) _ _ (by simp [enn]) (by simp)
    ⟨rfl, fun c s => .inl (by simp)⟩ ?_ ?_) fun M hM c s => ?_
  · intro n it it' st hn' e ⟨h1, I⟩
    unfold extension.Ext.matrix_loop.body
    simp only [e, bind_tc_ok]
    have hc : n.val / N.val < N.val := by rw [Nat.div_lt_iff_lt_mul hNp]; exact hn'
    have hs : n.val % N.val < N.val := Nat.mod_lt _ hNp
    step as ⟨c, ec⟩
    step as ⟨s, es⟩
    have hcN : c.val < N.val := by rw [ec]; exact hc
    have hsN : s.val < N.val := by rw [es]; exact hs
    have hn2 : c.val * N.val + s.val = n.val := by rw [ec, es, mul_comm]; exact Nat.div_add_mod n.val N.val
    -- the value of the cell
    have hv : ∀ (tt : F), L.good tt → L.val tt = Extension.row a N.val (Extension.vals a N.val u) ⟨c.val, hcN⟩ ⟨s.val, hsN⟩ →
        ∀ (row : Std.Array F N) (hrow : row = st.2.val[c.val]'(by have := st.2.property; omega)),
        (do let a1 ← Std.Array.update row s tt
            ok (ControlFlow.cont (it', st.1, Std.Array.set st.2 c a1)) : Result (ControlFlow (core.ops.range.Range Usize ×
              extension.Ext F N × Std.Array (Std.Array F N) N) (Std.Array (Std.Array F N) N))) ⦃ r =>
          ∃ s', r = .cont (it', s') ∧ J (n.val + 1) s' ⦄ := by
      intro tt gt vt row hrow
      step as ⟨row', erow'⟩
      refine ⟨(st.1, Std.Array.set st.2 c row'), rfl, h1, fun c' s' => ?_⟩
      have hdiv : ∀ (c2 s2 : Fin N.val), c2.val * N.val + s2.val = n.val → c2.val = c.val ∧ s2.val = s.val := by
        intro c2 s2 h
        have h5 : (c2.val * N.val + s2.val) / N.val = c2.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNp, Nat.div_eq_of_lt s2.isLt]; simp
        have h6 : (c2.val * N.val + s2.val) % N.val = s2.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s2.isLt]
        rw [h] at h5 h6; exact ⟨by rw [← h5, ← ec], by rw [← h6, ← es]⟩
      simp only [Std.Array.set_val_eq, List.getElem_set]
      by_cases hc' : c.val = c'.val
      · simp only [hc', if_true, erow', Std.Array.set_val_eq, List.getElem_set]
        by_cases hs' : s.val = s'.val
        · simp only [hs', if_true]
          refine .inr ⟨gt, vt.trans ?_⟩
          congr 1 <;> exact Fin.ext (by simp [hc', hs'])
        · simp only [hs', if_false]
          rcases I c' s' with h' | h'
          · refine .inl ?_
            by_contra hlt
            have := hdiv c' s' (by omega); omega
          · refine .inr ?_
            have e2 : row.val[s'.val]'(by have := row.property; omega) =
                (st.2.val[c'.val]'(by have := st.2.property; omega)).val[s'.val]'(by have := (st.2.val[c'.val]'(by have := st.2.property; omega)).property; omega) := by
              subst hrow; simp [hc']
            rw [e2]; exact h'
      · simp only [hc', if_false]
        rcases I c' s' with h' | h'
        · refine .inl ?_
          by_contra hlt
          have := hdiv c' s' (by omega); omega
        · exact .inr h'
    split
    · rename_i hsc
      step as ⟨i, ei⟩
      step as ⟨t1, et1⟩
      have g := hx ⟨i.val, by omega⟩
      step as ⟨row, bk, hrow, hbk⟩
      rw [hbk]
      refine hv t1 (by rw [et1, h1]; exact g.1) ?_ row hrow
      rw [et1, h1]; refine g.2.trans ?_
      simp only [Extension.row]
      rw [if_pos (show (⟨s.val, hsN⟩ : Fin N.val) ≤ ⟨c.val, hcN⟩ from hsc), one_mul]
      exact congrArg _ (Fin.ext (by rw [fin_sub_val, if_pos (show s.val ≤ c.val from hsc)]; exact ei))
    · rename_i hsc
      have hsc' : ¬ s.val ≤ c.val := hsc
      step as ⟨i, ei⟩
      step as ⟨i1, ei1⟩
      step as ⟨t1, et1⟩
      have g := hx ⟨i1.val, by omega⟩
      refine spec_bind (L.mul w t1 hw1 (by rw [et1, h1]; exact g.1)) fun t2 ⟨g2, v2⟩ => ?_
      step as ⟨row, bk, hrow, hbk⟩
      rw [hbk]
      refine hv t2 g2 ?_ row hrow
      have g2' : L.val t1 = Extension.vals a N.val u ⟨i1.val, by omega⟩ := by rw [et1]; simp only [h1]; exact g.2
      rw [v2, wv, g2']
      simp only [Extension.row]
      rw [if_neg (show ¬ (⟨s.val, hsN⟩ : Fin N.val) ≤ ⟨c.val, hcN⟩ from hsc)]
      exact congrArg _ (congrArg _ (Fin.ext (by rw [fin_sub_val, if_neg (show ¬ s.val ≤ c.val from hsc)]; show i1.val = N.val + c.val - s.val; omega)))
  · intro it st e I
    unfold extension.Ext.matrix_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨st.2, rfl, ?_⟩
    obtain ⟨h1, h2⟩ := I; exact ⟨rfl, h2⟩
  · obtain ⟨-, h⟩ := hM
    rcases h c s with h' | h'
    · exfalso; have := c.isLt; have := s.isLt; nlinarith
    · exact ⟨by have := M.property; simp [this], by simp [(M.val[c.val]'(by have := M.property; omega)).property], h'⟩
theorem under_spec (hN : N.val < 2 ^ 32) {y : extension.Ext F N} {M : Array (Array F N) N} {u v} (hy : ExtIs L a y v) (hM : MatrixIs L a M u) :
    extension.Ext.under I y M ⦃ e => ExtIs L a e (u * v) ⦄ := by
  unfold extension.Ext.under extension.Ext.under_loop
  obtain ⟨z, ez, hz1, hz2⟩ := spec_imp_exists L.zero
  rw [ez, bind_tc_ok]
  let J (k : ℕ) (st : extension.Ext F N × Std.Array F N) : Prop := st.1 = y ∧ ∀ c : Fin N.val,
    k ≤ c.val ∨ (L.good (at' st.2 c) ∧ L.val (at' st.2 c) = Extension.vals a N.val (u * v) c)
  refine spec_bind (Rust.range_loop _ N.val J (fun e => J N.val (y, e)) _ (y, Std.Array.repeat N z) (by simp) (by simp)
    ⟨rfl, fun c => .inl (by simp)⟩ ?_ ?_) fun e he => (spec_ok _).2 fun c => ?_
  · intro j it it' st hj e ⟨h1, I⟩
    unfold extension.Ext.under_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨row, erow⟩
    simp only [lift, bind_tc_ok]
    have hrow := hM ⟨j.val, hj⟩
    refine spec_bind (L.dot _ _ ?_ ?_ ?_) fun d ⟨gd, vd⟩ => ?_
    · intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show w ∈ row.val from by simpa using hw)
      have hl : row.val.length = N.val := row.property
      obtain ⟨h1', h2', g, -⟩ := hM ⟨j.val, hj⟩ ⟨i, by omega⟩
      simp only [erow] at hi ⊢; exact g
    · intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show w ∈ st.1.val from by simpa using hw)
      have hl : st.1.val.length = N.val := st.1.property
      have := (hy ⟨i, by omega⟩).1; simpa [h1, at'] using this
    · simp; have := row.property; have := st.1.property; omega
    step as ⟨z', ez'⟩
    refine ⟨(st.1, z'), rfl, h1, fun c => ?_⟩
    by_cases hc : c.val = j.val
    · refine .inr ⟨?_, ?_⟩
      · rw [ez', at'_set, if_pos hc]; exact gd
      · rw [ez', at'_set, if_pos hc, vd, Extension.vals_mul]
        unfold dotOf
        have lr : row.val.length = N.val := row.property
        have ly : st.1.val.length = N.val := st.1.property
        simp only [Array.to_slice, Slice.from_val, lr, ly, min_self]
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun s _ => ?_
        obtain ⟨_, _, _, v1⟩ := hM c s
        have v2 := (hy s).2
        have ec : c = ⟨j.val, hj⟩ := Fin.ext hc
        subst ec
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show s.val < row.val.length by omega),
          List.getElem?_eq_getElem (show s.val < st.1.val.length by omega), Option.map_some, Option.getD_some]
        have e2 : st.1.val[s.val]'(by omega) = at' y s := by simp [at', h1]
        simp only [erow] at v1 ⊢
        rw [v1, e2, v2]
    · rcases I c with h | h
      · exact .inl (by omega)
      · exact .inr (by rw [ez', at'_set, if_neg hc]; exact h)
  · intro it st e I
    unfold extension.Ext.under_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨st.2, rfl, ?_⟩
    obtain ⟨h1, h2⟩ := I; exact ⟨rfl, h2⟩
  · rcases he.2 c with h | h
    · exact absurd c.isLt (by omega)
    · exact h
theorem mul_spec (hn : Names a) (hN : N.val * N.val < 2 ^ 32) {x y : extension.Ext F N} {u v} (hx : ExtIs L a x u) (hy : ExtIs L a y v) :
    extension.Ext.Insts.CoreOpsArithMulExtExt.mul I x y ⦃ e => ExtIs L a e (u * v) ⦄ := by
  unfold extension.Ext.Insts.CoreOpsArithMulExtExt.mul
  exact spec_bind (matrix_spec L a hn hN hx) fun M hM => under_spec L a (by nlinarith [NeZero.pos N.val]) hy hM
omit [Fact m.Prime] [NeZero N.val] in
theorem next_i32 (it : core.ops.range.Range I32) : core.iter.range.IteratorRange.next core.iter.range.StepI32 it ⦃ r =>
    (if it.start.val < it.end.val then r.1 = some it.start ∧ r.2.start.val = it.start.val + 1 else r.1 = none) ∧ r.2.end = it.end ⦄ := by
  have lt : core.iter.range.StepI32.partialOrdInst.lt it.start it.end = ok (decide (it.start.val < it.end.val)) := rfl
  have cl : core.iter.range.StepI32.cloneInst.clone it.start = ok it.start := rfl
  have fw : core.iter.range.StepI32.forward_checked it.start 1#usize = core.iter.range.IScalarStep.forward_checked it.start 1#usize := rfl
  unfold core.iter.range.IteratorRange.next
  rw [lt, bind_tc_ok]
  by_cases h : it.start.val < it.end.val
  · have hb : it.start.val + ((1#usize : Usize).val : ℤ) ≤ IScalar.max .I32 := by scalar_tac
    rw [if_pos (decide_eq_true h), cl, bind_tc_ok]
    rw [core.iter.range.IScalarStep.forward_checked, dif_pos hb] at fw
    refine spec_bind (Pₘ := fun r => _ = r) (fw ▸ (spec_ok _).2 rfl) ?_
    rintro _ rfl
    refine (spec_ok _).2 ⟨?_, rfl⟩
    rw [if_pos h]; exact ⟨rfl, by simp⟩
  · rw [if_neg (by simpa using h)]
    exact (spec_ok _).2 ⟨by rw [if_neg h], rfl⟩
theorem pow_spec (hn : Names a) (hN : N.val * N.val < 2 ^ 32) {x : extension.Ext F N} {u} (hx : ExtIs L a x u) (k : U64) :
    extension.Ext.pow I x k ⦃ e => ExtIs L a e (u ^ k.val) ⦄ := by
  unfold extension.Ext.pow extension.Ext.pow_loop
  refine spec_bind (one_spec L a) fun o ho => ?_
  refine loop.spec_decr_nat (fun s => (64 - s.1.start.val).toNat) (fun s => s.1.end = 64#i32 ∧ 0 ≤ s.1.start.val ∧ s.1.start.val ≤ 64 ∧
    ExtIs L a s.2 (u ^ (k.val / 2 ^ (64 - s.1.start.val).toNat))) _ _ _ ?_ ⟨rfl, by simp, by simp, ?_⟩
  · rintro ⟨it, p⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold extension.Ext.pow_loop.body
    refine spec_bind (next_i32 it) ?_
    rintro ⟨o', it'⟩ ⟨e1, e2⟩
    dsimp only at e1 e2 ⊢
    rw [h1] at e1 e2
    split at e1
    · rename_i lt
      have lt' : it.start.val < 64 := lt
      obtain ⟨rfl, e1⟩ := e1
      refine spec_bind (mul_spec L a hn hN h4 h4) fun p1 hp1 => ?_
      step as ⟨j, ej⟩
      step as ⟨b, eb, _⟩
      step as ⟨b1, eb1⟩
      obtain ⟨n, en⟩ : ∃ n : ℕ, (64 - it'.start.val).toNat = n := ⟨_, rfl⟩
      have en' : (64 - it.start.val).toNat = n + 1 := by omega
      have ej' : j.val.toNat = n := by omega
      have hb : b1.val = k.val / 2 ^ n % 2 := by
        rw [eb1, UScalar.val_and, eb, ej', Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
      have hk : k.val / 2 ^ n = 2 * (k.val / 2 ^ (n + 1)) + k.val / 2 ^ n % 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
      have b0 : 0 ≤ it'.start.val := by omega
      have b64 : it'.start.val ≤ 64 := by omega
      have bm : (64 - it'.start.val).toNat < (64 - it.start.val).toNat := by omega
      rw [en', ← pow_add] at hp1
      split
      · rename_i one
        refine spec_bind (mul_spec L a hn hN hp1 hx) fun p2 hp2 => (spec_ok _).2 ⟨e2, b0, b64, ?_, bm⟩
        have : b1.val = 1 := by rw [one]; rfl
        dsimp only; rw [en, hk, ← hb, this, pow_succ, two_mul]; exact hp2
      · rename_i one
        have : b1.val = 0 := by
          have : b1.val ≠ 1 := fun e => one (UScalar.eq_of_val_eq e)
          omega
        refine (spec_ok _).2 ⟨e2, b0, b64, ?_, bm⟩
        dsimp only; rw [en, hk, ← hb, this, add_zero, two_mul]; exact hp1
    · rename_i lt
      have : it.start.val = 64 := by have : ¬ it.start.val < 64 := lt; omega
      subst e1
      rw [this] at h4
      exact (spec_ok _).2 (by simpa using h4)
  · have : k.val / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by scalar_tac)
    show ExtIs L a o (u ^ (k.val / 2 ^ 64))
    rw [this, pow_zero]; exact ho
omit [Fact m.Prime] in
theorem sub_sub_fin (c s : Fin N.val) : c - (c - s) = s := sub_sub_cancel c s
/-- The element with the sign turned at each place c whose quotient by k is odd. -/
def turned (k : ℕ) (u : Extension.Root a N.val) : Extension.Root a N.val :=
  (Extension.vals a N.val).symm fun c => if c.val / k % 2 = 1 then -Extension.vals a N.val u c else Extension.vals a N.val u c
/-- Only the places that k divides hold a value. -/
def Within (k : ℕ) (u : Extension.Root a N.val) : Prop := ∀ c : Fin N.val, ¬ k ∣ c.val → Extension.vals a N.val u c = 0
/-- An element in the powers of Z^k times its conjugate lies in the powers of Z^(2k). -/
theorem within_turned {k : ℕ} (hk : 0 < k) (hd : 2 * k ∣ N.val) {u : Extension.Root a N.val} (h : Within a k u) :
    Within a (2 * k) (u * turned a k u) := by
  intro c hc
  rw [Extension.vals_mul]
  simp only [turned, LinearEquiv.apply_symm_apply, Extension.row]
  obtain ⟨D, hD⟩ := hd
  have key (s : Fin N.val) (h1 : k ∣ s.val) (h2 : k ∣ (c - s).val) : (c - s).val / k % 2 = 1 ↔ ¬ s.val / k % 2 = 1 := by
    obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2
    have e := fin_sub_val c s
    have hs := s.isLt
    rw [hq, hp, Nat.mul_div_cancel_left _ hk, Nat.mul_div_cancel_left _ hk]
    have odd : (p + q) % 2 = 1 := by
      by_contra ev
      obtain ⟨w, hw⟩ : ∃ w, p + q = 2 * w := ⟨(p + q) / 2, by omega⟩
      have e2 : k * p + k * q = 2 * k * w := by rw [← mul_add, hw]; ring
      split_ifs at e
      · exact hc ⟨w, by omega⟩
      · exact hc ((Nat.dvd_add_right ⟨D, hD⟩).1 ⟨w, by omega⟩)
    omega
  have side (s : Fin N.val) : (c - s ≤ c) ↔ s ≤ c := by
    have e := fin_sub_val c s; have := s.isLt; have := c.isLt
    simp only [Fin.le_def]; split_ifs at e <;> omega
  refine Finset.sum_involution (fun s _ => c - s) (fun s _ => ?_) (fun s _ ne e => ?_) (fun _ _ => Finset.mem_univ _) fun s _ => sub_sub_fin c s
  · rw [sub_sub_fin]; simp only [side]
    by_cases h1 : k ∣ s.val
    · by_cases h2 : k ∣ (c - s).val
      · simp only [key s h1 h2]; split_ifs <;> ring
      · simp [h _ h2]
    · simp [h _ h1]
  · by_cases h1 : k ∣ s.val
    · have := key s h1 (by rw [e]; exact h1); rw [e] at this; tauto
    · simp [h _ h1] at ne
theorem turned_ne {k : ℕ} {u : Extension.Root a N.val} (h : u ≠ 0) : turned a k u ≠ 0 := fun e => h <| by
  apply (Extension.vals a N.val).injective; funext c
  have := congrFun (congrArg (Extension.vals a N.val) e) c
  simp only [turned, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] at this ⊢
  split_ifs at this
  exacts [neg_eq_zero.1 this, this]
theorem turn_spec {x : extension.Ext F N} {u} (hx : ExtIs L a x u) (k : Usize) (hk : 0 < k.val) :
    extension.Ext.inv_loop0_loop0 I ⟨0#usize, N⟩ k x ⦃ e => ExtIs L a e (turned a k.val u) ⦄ := by
  unfold extension.Ext.inv_loop0_loop0
  refine Rust.index_loop _ (fun i (s : extension.Ext F N) => ∀ c : Fin N.val, L.good (at' s c) ∧ L.val (at' s c) =
    if c.val < i then Extension.vals a N.val (turned a k.val u) c else Extension.vals a N.val u c) _ _ _ _ (by simp)
    (fun c => by simpa using hx c) (fun j it it' s hj e J => ?_) fun it it' s e J => ?_
  · unfold extension.Ext.inv_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    have old := J ⟨j.val, hj⟩
    rw [if_neg (lt_irrefl _)] at old
    have rest (c : Fin N.val) (hc : c.val ≠ j.val) : L.good (at' s c) ∧ L.val (at' s c) =
        if c.val < j.val + 1 then Extension.vals a N.val (turned a k.val u) c else Extension.vals a N.val u c := by
      simpa only [show c.val < j.val + 1 ↔ c.val < j.val by omega] using J c
    split
    · rename_i one
      have one' : j.val / k.val % 2 = 1 := by rw [← ei, ← ei1, one]; rfl
      step as ⟨t, et⟩
      refine spec_bind (L.neg t (et ▸ old.1)) fun t1 ⟨g1, v1⟩ => ?_
      step as ⟨z, ez⟩
      refine ⟨z, rfl, fun c => ?_⟩
      rw [ez, at'_set]
      by_cases hc : c.val = j.val
      · obtain rfl : c = ⟨j.val, hj⟩ := Fin.ext hc
        rw [if_pos rfl, if_pos (Nat.lt_succ_self _)]
        exact ⟨g1, by rw [v1, turned, LinearEquiv.apply_symm_apply, if_pos one', ← old.2, et]; rfl⟩
      · rw [if_neg hc]; exact rest c hc
    · rename_i one
      have one' : ¬ j.val / k.val % 2 = 1 := fun e => one (UScalar.eq_of_val_eq (by rw [ei1, ei, e]; rfl))
      refine (spec_ok _).2 ⟨s, rfl, fun c => ?_⟩
      by_cases hc : c.val = j.val
      · obtain rfl : c = ⟨j.val, hj⟩ := Fin.ext hc
        exact ⟨old.1, by rw [if_pos (Nat.lt_succ_self _), turned, LinearEquiv.apply_symm_apply, if_neg one', old.2]⟩
      · exact rest c hc
  · unfold extension.Ext.inv_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, fun c => by simpa using J c⟩
/-- The inverse, and 0 for 0. -/
theorem inv_spec [Fact (Irreducible (X ^ N.val - C a : (ZMod m)[X]))] (hn : Names a) (hN : N.val * N.val < 2 ^ 32)
    (hp : ∃ k, N.val = 2 ^ k) {x : extension.Ext F N} {u} (hx : ExtIs L a x u) :
    extension.Ext.inv I x ⦃ e => ExtIs L a e u⁻¹ ⦄ := by
  have hNp := NeZero.pos N.val
  have hN16 : N.val < 65536 := by nlinarith
  obtain ⟨K, hK⟩ := hp
  unfold extension.Ext.inv extension.Ext.inv_loop0
  refine spec_bind (one_spec L a) fun o ho => ?_
  refine spec_bind (Pₘ := fun r => ∃ A B, ExtIs L a r.1 A ∧ ExtIs L a r.2 B ∧ A * u = B ∧ (u ≠ 0 → B ≠ 0) ∧ Within a N.val B) ?_ ?_
  · refine loop.spec_decr_nat (fun s => N.val - s.2.2.val) (fun s => ∃ A B j, ExtIs L a s.1 A ∧ ExtIs L a s.2.1 B ∧ A * u = B ∧
      (u ≠ 0 → B ≠ 0) ∧ j ≤ K ∧ s.2.2.val = 2 ^ j ∧ Within a s.2.2.val B) _ _ _ ?_ ⟨1, u, 0, ho, hx, one_mul _, id, by omega, rfl, fun c h => absurd (one_dvd _) h⟩
    rintro ⟨p, l, k⟩ ⟨A, B, j, h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h2 h6 h7 ⊢
    have hk : 0 < k.val := by rw [h6]; positivity
    unfold extension.Ext.inv_loop0.body
    split
    · rename_i lt
      have lt' : k.val < N.val := lt
      have hj : j < K := by rw [h6, hK] at lt'; exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 lt'
      refine spec_bind (turn_spec L a h2 k hk) fun t ht => ?_
      refine spec_bind (mul_spec L a hn hN h1 ht) fun p1 hp1 => ?_
      refine spec_bind (mul_spec L a hn hN h2 ht) fun l1 hl1 => ?_
      step as ⟨k1, e1⟩
      refine ⟨⟨_, _, j + 1, hp1, hl1, by rw [← h3]; ring, fun ne => mul_ne_zero (h4 ne) (turned_ne a (h4 ne)), hj, by rw [e1, h6]; ring, ?_⟩, by omega⟩
      rw [e1, mul_comm k.val]
      exact within_turned a hk (by rw [h6, hK, ← pow_succ']; exact pow_dvd_pow 2 hj) h7
    · rename_i lt
      have lt' : ¬ k.val < N.val := lt
      have : k.val = N.val := le_antisymm (by rw [h6, hK]; exact Nat.pow_le_pow_right (by norm_num) h5) (by omega)
      exact (spec_ok _).2 ⟨A, B, h1, h2, h3, h4, this ▸ h7⟩
  · rintro ⟨p, l⟩ ⟨A, B, h1, h2, h3, h4, h7⟩
    dsimp only at h1 h2
    step as ⟨t, et⟩
    have g := h2 0
    have et' : t = at' l 0 := et
    refine spec_bind (L.inv t (et' ▸ g.1)) fun t1 ⟨g1, v1⟩ => spec_mono (scale_spec L a h1 t1 g1) fun e he => ?_
    have hB : B = algebraMap (ZMod m) _ (L.val t) := by
      apply (Extension.vals a N.val).injective; funext c
      rw [Extension.vals_algebraMap]
      split_ifs with h0
      · rw [h0, et', g.2]
      · exact h7 c fun d => h0 (Fin.ext (Nat.eq_zero_of_dvd_of_lt d c.isLt))
    convert he using 1
    by_cases z : u = 0
    · have : L.val t = 0 := by
        rw [z, mul_zero] at h3
        exact (algebraMap (ZMod m) (Extension.Root a N.val)).injective (by rw [← hB, ← h3, map_zero])
      rw [v1, this, z, inv_zero, inv_zero, zero_smul]
    · have : L.val t ≠ 0 := fun e => h4 z (by rw [hB, e, map_zero])
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [v1, smul_mul_assoc, h3, hB, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ this, map_one]
include L in
omit [Fact m.Prime] [NeZero N.val] in
theorem eq_same (x y : extension.Ext F N) :
    extension.Ext.Insts.CoreCmpPartialEqExt.eq I.corecmpPartialEqInst x y ⦃ b => (b = true ↔ x = y) ⦄ := by
  have : Array.to_slice x = Array.to_slice y ↔ x = y := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  rw [← this]
  have := core.slice.cmp.PartialEqSlice.eq_homo_spec I.corecmpPartialEqInst (Array.to_slice x) (Array.to_slice y) L.ne
  simpa [extension.Ext.Insts.CoreCmpPartialEqExt.eq, core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq] using this
theorem eq_spec {x y : extension.Ext F N} {u v} (hx : ExtIs L a x u) (hy : ExtIs L a y v) :
    extension.Ext.Insts.CoreCmpPartialEqExt.eq I.corecmpPartialEqInst x y ⦃ b => (b = true ↔ u = v) ⦄ :=
  spec_mono (eq_same L x y) fun _ h => h.trans ⟨fun e => by subst e; exact hx.unique hy, fun e => by subst e; exact hx.inj hy⟩
/-- The test for a difference. -/
theorem ne_spec {x y : extension.Ext F N} {u v} (hx : ExtIs L a x u) (hy : ExtIs L a y v) :
    core.cmp.PartialEq.ne.trait_default (extension.Ext.Insts.CoreCmpPartialEqExt N I.corecmpPartialEqInst) x y ⦃ b => (b = true ↔ u ≠ v) ⦄ := by
  obtain ⟨c, e, h⟩ := spec_imp_exists (eq_spec L a hx hy)
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, e, bind_tc_ok, spec_ok, ne_eq, ← h]
  cases c <;> simp
include L in
omit [Fact m.Prime] [NeZero N.val] in
theorem clone_eq (x : extension.Ext F N) : extension.Ext.Insts.CoreCloneClone.clone I.coremarkerCopyInst.cloneInst x = ok x := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec I.coremarkerCopyInst.cloneInst x fun y _ => L.clone y)
  simp only [extension.Ext.Insts.CoreCloneClone.clone, e, bind_tc_ok]
/-- Ext is an element type of Scalar's field. -/
def laws [Fact (Irreducible (X ^ N.val - C a : (ZMod m)[X]))] (hn : Names a) (hN : N.val * N.val < 2 ^ 32) :
    ElemLaws L (extension.Ext.Insts.Moulin_coreFieldElement N I) (Extension.Root a N.val) N.val where
  val := valOf L a
  good e := ∀ c, L.good (at' e c)
  coords := Extension.vals a N.val
  inj h h' e := ((extIs_iff L a).2 ⟨h, e⟩).inj ((extIs_iff L a).2 ⟨h', rfl⟩)
  degree := by
    show ok (extension.Ext.Insts.Moulin_coreFieldElement.DEGREE N I) ⦃ _ ⦄
    unfold extension.Ext.Insts.Moulin_coreFieldElement.DEGREE; exact (spec_ok _).2 rfl
  zero := spec_mono (zero_spec L a) fun _ h => (extIs_iff L a).1 h
  one := spec_mono (one_spec L a) fun _ h => (extIs_iff L a).1 h
  add _ _ h h' := spec_mono (add_spec L a ((extIs_iff L a).2 ⟨h, rfl⟩) ((extIs_iff L a).2 ⟨h', rfl⟩)) fun _ h => (extIs_iff L a).1 h
  sub _ _ h h' := spec_mono (sub_spec L a ((extIs_iff L a).2 ⟨h, rfl⟩) ((extIs_iff L a).2 ⟨h', rfl⟩)) fun _ h => (extIs_iff L a).1 h
  mul _ _ h h' := spec_mono (mul_spec L a hn hN ((extIs_iff L a).2 ⟨h, rfl⟩) ((extIs_iff L a).2 ⟨h', rfl⟩)) fun _ h => (extIs_iff L a).1 h
  read values i h hg := spec_mono (at_spec L a values i h hg) fun _ h =>
    ⟨fun c => (h c).1, fun c => by rw [((extIs_iff L a).1 h).2, LinearEquiv.apply_symm_apply]⟩
  value w c h hg := by
    show Array.index_usize w c ⦃ _ ⦄
    step as ⟨r, er⟩
    rw [er, valOf, LinearEquiv.apply_symm_apply]; exact ⟨hg ⟨c.val, h⟩, rfl⟩
  values w hg := by
    show ok (Array.to_slice w) ⦃ _ ⦄
    refine (spec_ok _).2 ⟨by simp, fun c => ?_⟩
    rw [valOf, LinearEquiv.apply_symm_apply]
    simpa [at'] using hg c
  eq x y := eq_same L x y
  clone x := clone_eq L x
theorem laws_coords [Fact (Irreducible (X ^ N.val - C a : (ZMod m)[X]))] (hn : Names a) (hN : N.val * N.val < 2 ^ 32) :
    (laws L a hn hN).coords = Extension.vals a N.val := rfl
theorem laws_iff [Fact (Irreducible (X ^ N.val - C a : (ZMod m)[X]))] (hn : Names a) (hN : N.val * N.val < 2 ^ 32) {e v} :
    ExtIs L a e v ↔ (laws L a hn hN).good e ∧ (laws L a hn hN).val e = v := extIs_iff L a
end Refine.Helped.Ext

namespace Refine.Helped
instance : NeZero ((8#usize : Aeneas.Std.Usize).val) := ⟨by decide⟩
instance : NeZero ((16#usize : Aeneas.Std.Usize).val) := ⟨by decide⟩
instance : NeZero ((32#usize : Aeneas.Std.Usize).val) := ⟨by decide⟩
open Polynomial in
instance : Fact (Irreducible (X ^ (8#usize : Aeneas.Std.Usize).val - C (7 : ZMod Moulin.P))) := inferInstanceAs (Fact (Irreducible (X ^ 8 - C 7 : Fp[X])))
open Polynomial in
instance : Fact (Irreducible (X ^ (16#usize : Aeneas.Std.Usize).val - C (7 : ZMod Moulin.P))) := inferInstanceAs (Fact (Irreducible (X ^ 16 - C 7 : Fp[X])))
open Polynomial in
instance : Fact (Irreducible (X ^ (16#usize : Aeneas.Std.Usize).val - C (5 : ZMod Common.q))) := inferInstanceAs (Fact (Irreducible (X ^ 16 - C 5 : Fq[X])))
open Polynomial in
instance : Fact (Irreducible (X ^ (32#usize : Aeneas.Std.Usize).val - C (5 : ZMod Common.q))) := inferInstanceAs (Fact (Irreducible (X ^ 32 - C 5 : Fq[X])))
theorem Ext.names_p : Ext.Names (7 : ZMod Moulin.P) := if_pos rfl
theorem Ext.names_q : Ext.Names (5 : ZMod Common.q) := if_neg (by decide)
/-- An element of the check's field mod P, as the model reads it. -/
abbrev KIs (e : moulin_majority.extension.Ext moulin_core.field.Fp 8#usize) (v : Kp) : Prop := Ext.ExtIs fpLaws (7 : Fp) e v
/-- An element of the check's field mod q, as the model reads it. -/
abbrev KqIs (e : moulin_majority.extension.Ext moulin_core.field.Fq 16#usize) (v : MoulinMajority.Kq) : Prop := Ext.ExtIs fqLaws (5 : Fq) e v
/-- The laws of the four fields: those of the check, and those of resharing. -/
def kLaws : ElemLaws fpLaws (moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement 8#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar) Kp 8 :=
  Ext.laws fpLaws 7 Ext.names_p (by decide)
def kqLaws : ElemLaws fqLaws (moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement 16#usize moulin_core.field.Fq.Insts.Moulin_coreFieldScalar) MoulinMajority.Kq 16 :=
  Ext.laws fqLaws 5 Ext.names_q (by decide)
def bigLaws : ElemLaws fpLaws (moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement 16#usize moulin_core.field.Fp.Insts.Moulin_coreFieldScalar)
    (Extension.Root (7 : Fp) 16) 16 := Ext.laws fpLaws 7 Ext.names_p (by decide)
def bigqLaws : ElemLaws fqLaws (moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement 32#usize moulin_core.field.Fq.Insts.Moulin_coreFieldScalar)
    (Extension.Root (5 : Fq) 32) 32 := Ext.laws fqLaws 5 Ext.names_q (by decide)
theorem kLaws_coords : kLaws.coords = Check.coords := rfl
theorem kqLaws_coords : kqLaws.coords = coordsq := rfl
theorem bigLaws_coords : bigLaws.coords = valsP := rfl
set_option maxRecDepth 4000 in
theorem bigqLaws_coords : bigqLaws.coords = valsq := rfl
theorem kq_iff {x v} : KqIs x v ↔ kqLaws.good x ∧ kqLaws.val x = v := Ext.extIs_iff _ _

/-! ## The calls on the check's field mod P -/
section
open Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {x y : extension.Ext field.Fp 8#usize} {u v : Kp}
theorem k_iff : KIs x u ↔ kLaws.good x ∧ kLaws.val x = u := Ext.extIs_iff _ _
theorem k_zero : extension.Ext.ZERO 8#usize field.Fp.Insts.Moulin_coreFieldScalar ⦃ e => KIs e 0 ⦄ := Ext.zero_spec _ _
theorem k_one : extension.Ext.ONE 8#usize field.Fp.Insts.Moulin_coreFieldScalar ⦃ e => KIs e 1 ⦄ := Ext.one_spec _ _
theorem k_of (c : field.Fp) (hc : FpOk c) :
    extension.Ext.of 8#usize field.Fp.Insts.Moulin_coreFieldScalar c ⦃ e => KIs e (algebraMap Fp Kp (fpOf c)) ⦄ := Ext.of_spec fpLaws _ c hc
theorem k_add (hx : KIs x u) (hy : KIs y v) :
    extension.Ext.Insts.CoreOpsArithAddExtExt.add field.Fp.Insts.Moulin_coreFieldScalar x y ⦃ e => KIs e (u + v) ⦄ := Ext.add_spec _ _ hx hy
theorem k_sub (hx : KIs x u) (hy : KIs y v) :
    extension.Ext.Insts.CoreOpsArithSubExtExt.sub field.Fp.Insts.Moulin_coreFieldScalar x y ⦃ e => KIs e (u - v) ⦄ := Ext.sub_spec _ _ hx hy
theorem k_mul (hx : KIs x u) (hy : KIs y v) :
    extension.Ext.Insts.CoreOpsArithMulExtExt.mul field.Fp.Insts.Moulin_coreFieldScalar x y ⦃ e => KIs e (u * v) ⦄ :=
  Ext.mul_spec _ _ Ext.names_p (by decide) hx hy
theorem k_scale (hx : KIs x u) (c : field.Fp) (hc : FpOk c) :
    extension.Ext.scale field.Fp.Insts.Moulin_coreFieldScalar x c ⦃ e => KIs e (fpOf c • u) ⦄ := Ext.scale_spec fpLaws _ hx c hc
theorem k_pow (hx : KIs x u) (k : U64) : extension.Ext.pow field.Fp.Insts.Moulin_coreFieldScalar x k ⦃ e => KIs e (u ^ k.val) ⦄ :=
  Ext.pow_spec _ _ Ext.names_p (by decide) hx k
theorem k_inv (hx : KIs x u) : extension.Ext.inv field.Fp.Insts.Moulin_coreFieldScalar x ⦃ e => KIs e u⁻¹ ⦄ :=
  Ext.inv_spec _ _ Ext.names_p (by decide) ⟨3, rfl⟩ hx
end
end Refine.Helped
