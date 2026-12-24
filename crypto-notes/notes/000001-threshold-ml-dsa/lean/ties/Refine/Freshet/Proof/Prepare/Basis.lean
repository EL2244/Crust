import Refine.Freshet.Proof.Prepare.Shape
/-! # values.rs: the coefficients of Lagrange's basis -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Polynomial
open Refine.RangeKeys (sidx vidx sget vmut vfill mul_q sub_q q_val fq_get fq_length fq_eq_map rowsOf_row list_ext! range_map_get)

theorem prod_erase_next {M : Type} [CommMonoid M] (f : ℕ → M) (j k : ℕ) : ∏ m ∈ (Finset.range (k + 1)).erase j, f m =
    (∏ m ∈ (Finset.range k).erase j, f m) * if k = j then 1 else f k := by
  rw [Finset.range_add_one]
  split
  · subst_vars; rw [Finset.erase_insert (by simp), Finset.erase_eq_of_notMem (by simp), mul_one]
  · rw [Finset.erase_insert_of_ne ‹_›, Finset.prod_insert (by simp), mul_comm]
theorem get_put {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) (a : α) (k : ℕ) :
    (l.set i a)[k]! = if k = i then a else l[k]! := by
  split
  · subst_vars; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
/-- The words are the first coefficients of Q. -/
def Leads (l : List U32) (Q : Fq[X]) : Prop := Red l ∧ ∀ e < l.length, (l[e]!.val : Fq) = Q.coeff e

theorem times_root_spec (p : Slice U32) (x : U32) (hx : x.val < q) (h1 : 1 ≤ p.val.length) {Q : Fq[X]} (hp : Leads p.val Q) :
    values.times_root p x ⦃ r => r.val.length = p.val.length ∧ Leads r.val (Q * (X - C (x.val : Fq))) ⦄ := by
  unfold values.times_root values.times_root_loop
  step as ⟨e, he⟩
  have he' : e.val = p.val.length - 1 := by scalar_tac
  let I (k : ℕ) (s : Slice U32) : Prop := s.val.length = p.val.length ∧ Red s.val ∧ ∀ m < p.val.length,
    (s.val[m]!.val : Fq) = if m ≤ k then Q.coeff m else (Q * (X - C (x.val : Fq))).coeff m
  apply spec_bind (loop.spec_decr_nat (fun s : Slice U32 × Usize => s.2.val) (fun s => s.2.val < p.val.length ∧ I s.2.val s.1) (I 0) _ _ ?_
    ⟨by dsimp only; omega, rfl, hp.1, fun m hm => by rw [if_pos (by dsimp only; omega), hp.2 m hm]⟩)
  · rintro s ⟨l1, l2, l3⟩
    apply spec_bind (sidx s 0#usize (by simp; omega)); rintro _ rfl
    apply spec_bind (mul_q _ _ hx (l2.get _)); rintro a ⟨a1, a2⟩
    apply spec_bind (sub_q _ _ (by decide) a1); rintro b ⟨b1, b2⟩
    step as ⟨r, hr⟩
    have er : r.val = s.val.set 0 b := by simp [hr]
    refine ⟨by simp [er, l1], er ▸ l2.set _ b1, fun m hm => ?_⟩
    rw [er, List.length_set, l1] at hm
    rw [er, get_put (by omega)]
    split
    · subst_vars
      have := l3 0 hm
      rw [if_pos le_rfl] at this
      rw [b2, a2, show (0#usize).val = 0 from rfl, this, mul_coeff_zero]
      simp [mul_comm]
    · rw [l3 m hm, if_neg (by omega)]
  · rintro ⟨s, k⟩ ⟨hk, l1, l2, l3⟩
    dsimp only at hk l1 l2 l3 ⊢
    unfold values.times_root_loop.body
    split
    · step as ⟨i, hi⟩
      apply spec_bind (sidx s i (by omega)); rintro _ rfl
      apply spec_bind (sidx s k (by omega)); rintro _ rfl
      apply spec_bind (mul_q _ _ hx (l2.get _)); rintro a ⟨a1, a2⟩
      apply spec_bind (sub_q _ _ (l2.get _) a1); rintro b ⟨b1, b2⟩
      step as ⟨r, hr⟩
      have er : r.val = s.val.set k.val b := by simp [hr]
      step as ⟨k1, hk1⟩
      refine ⟨by omega, ⟨by simp [er, l1], er ▸ l2.set _ b1, fun m hm => ?_⟩, by omega⟩
      rw [er, get_put (by omega)]
      split
      · have ek : k.val = i.val + 1 := by omega
        subst_vars
        rw [if_neg (by omega), b2, a2, l3 _ hk, l3 i.val (by omega), if_pos le_rfl, if_pos (by omega), ek, coeff_mul_X_sub_C]
        ring
      · rw [l3 m hm]
        exact if_congr (by omega) rfl rfl
    · have : k.val = 0 := by scalar_tac
      exact (spec_ok _).2 ⟨l1, l2, this ▸ l3⟩

theorem basis_spec (P : Slice U32) (j : Usize) (hP : Red P.val) (hj : j.val < P.val.length) : values.basis P j ⦃ r =>
    r.val.length = P.val.length ∧ Leads r.val (Lagrange.basis (Finset.range P.val.length) ((fq P.val)[·]!) j.val) ⦄ := by
  unfold values.basis values.basis_loop0 values.basis_loop1
  dsimp only
  apply spec_bind (vfill _ _ _ rfl); intro p hp
  have lp : p.val.length = P.val.length := by simp [hp]
  apply spec_bind (vmut p 0#usize (by simp; omega)); rintro ⟨_, back⟩ ⟨-, hb⟩
  let I (k : ℕ) (s : alloc.vec.Vec U32 × U32) : Prop := s.1.val.length = P.val.length ∧
    Leads s.1.val (∏ m ∈ (Finset.range k).erase j.val, (X - C (fq P.val)[m]!)) ∧ s.2.val < q ∧
    (s.2.val : Fq) = ∏ m ∈ (Finset.range k).erase j.val, ((fq P.val)[j.val]! - (fq P.val)[m]!)
  apply spec_bind (index_loop _ I (I P.val.length) 0#usize P.len _ (by simp) ?_ ?_ ?_)
  · rintro ⟨p2, below⟩ ⟨l1, ⟨l2, l3⟩, l4, l5⟩
    dsimp only at l1 l2 l3 l4 l5 ⊢
    apply spec_bind (Refine.RangeKeys.inverse_spec below l4); rintro c ⟨c1, c2⟩
    refine index_loop _ (fun k (s : alloc.vec.Vec U32) => s.val.length = p2.val.length ∧ Red s.val ∧
      ∀ m < p2.val.length, (s.val[m]!.val : Fq) = p2.val[m]!.val * if m < k then (c.val : Fq) else 1) _ 0#usize p2.len p2 (by simp)
      ⟨rfl, l2, by simp⟩ ?_ ?_
    · rintro e it it' s he hn ⟨m1, m2, m3⟩
      have he : e.val < p2.val.length := by simpa using he
      simp only [values.basis_loop1.body, hn, bind_tc_ok]
      apply spec_bind (vidx s e (by omega)); rintro _ rfl
      apply spec_bind (mul_q _ _ (m2.get _) c1); rintro a ⟨a1, a2⟩
      apply spec_bind (vmut s e (by omega)); rintro ⟨_, back1⟩ ⟨-, hb1⟩
      refine (spec_ok _).2 ⟨_, rfl, by simp [hb1, m1], hb1 a ▸ m2.set _ a1, fun m hm => ?_⟩
      rw [hb1, get_put (by omega)]
      split
      · subst_vars
        rw [a2, m3 _ hm, if_neg (by omega), if_pos (by omega), mul_one]
      · rw [m3 m hm]
        exact congrArg _ (if_congr (by omega) rfl rfl)
    · rintro it it' s hn ⟨m1, m2, m3⟩
      simp only [values.basis_loop1.body, hn, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, m1.trans l1, m2, fun m hm => ?_⟩
      rw [m1] at hm
      rw [m3 m hm, if_pos (by simpa using hm), l3 m hm, c2, l5, ← coeff_mul_C]
      simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, mul_comm]
  · refine ⟨by simp [hb, lp], ⟨hb _ ▸ Red.set (by simp [hp, Red, q_val]) _ (by decide), fun e he => ?_⟩, show 1 < q by decide, by simp⟩
    rw [hb, List.length_set, lp] at he
    rw [hb, get_put (by simp; omega), hp]
    simp only [show (0#usize).val = 0 from rfl, Finset.range_zero, Finset.erase_empty, Finset.prod_empty, coeff_one]
    split
    · rfl
    · simp [he]
  · rintro k it it' ⟨s, below⟩ hk hn ⟨l1, l2, l4, l5⟩
    have hk : k.val < P.val.length := by simpa using hk
    dsimp only at l1 l2 l4 l5
    simp only [values.basis_loop0.body, hn, bind_tc_ok]
    show WP.spec (ite _ _ _) _
    split
    · have c : k.val ≠ j.val := by scalar_tac
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, sget P rfl hk, sget P rfl hj]
      apply spec_bind (times_root_spec s.slice _ (hP.get _) (by show 1 ≤ s.val.length; omega) l2); rintro s1 ⟨m1, m2⟩
      apply spec_bind (sub_q _ _ (hP.get _) (hP.get _)); rintro a ⟨a1, a2⟩
      apply spec_bind (mul_q _ _ l4 a1); rintro b ⟨b1, b2⟩
      refine (spec_ok _).2 ⟨_, rfl, m1.trans l1, ?_, b1, ?_⟩
      · rw [prod_erase_next, if_neg c, fq_get]; exact m2
      · rw [prod_erase_next, if_neg c, ← l5, b2, a2, fq_get, fq_get]
    · have c : k.val = j.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, l1, by rw [prod_erase_next, if_pos c, mul_one]; exact l2, l4,
        by rw [prod_erase_next, if_pos c, mul_one]; exact l5⟩
  · intro it it' ⟨s, below⟩ hn hs
    simp only [values.basis_loop0.body, hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩

/-- The inner loop writes column j. -/
theorem column_spec (n j : Usize) (p : alloc.vec.Vec U32) (out : alloc.vec.Vec (alloc.vec.Vec U32)) (hj : j.val < n.val)
    (hp : p.val.length = n.val) (ho : out.val.length = n.val) (hr : ∀ e < n.val, out.val[e]!.val.length = n.val) :
    values.to_coefficients_loop0_loop0 ⟨0#usize, n⟩ out j p ⦃ r => r.val.length = n.val ∧
      ∀ e < n.val, r.val[e]!.val = out.val[e]!.val.set j.val p.val[e]! ⦄ := by
  unfold values.to_coefficients_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U32)) => s.val.length = n.val ∧
    ∀ e < n.val, s.val[e]!.val = if e < k then out.val[e]!.val.set j.val p.val[e]! else out.val[e]!.val) _ 0#usize n out (by simp)
    ⟨ho, by simp⟩ ?_ ?_
  · rintro e it it' s he hn ⟨m1, m2⟩
    have ee := m2 _ he
    rw [if_neg (by omega)] at ee
    simp only [values.to_coefficients_loop0_loop0.body, hn, bind_tc_ok]
    apply spec_bind (vidx p e (by omega)); rintro _ rfl
    apply spec_bind (vmut s e (by omega)); rintro ⟨_, back⟩ ⟨rfl, hb⟩
    apply spec_bind (vmut _ j (by rw [ee, hr _ he]; exact hj)); rintro ⟨_, back1⟩ ⟨-, hb1⟩
    refine (spec_ok _).2 ⟨_, rfl, by simp [hb, m1], fun m hm => ?_⟩
    rw [hb, get_put (by omega)]
    split
    · subst_vars
      rw [hb1, ee, if_pos (by omega)]
    · rw [m2 m hm]
      exact if_congr (by omega) rfl rfl
  · rintro it it' s hn ⟨m1, m2⟩
    simp only [values.to_coefficients_loop0_loop0.body, hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m1, fun e he => by rw [m2 e he, if_pos he]⟩

theorem coefficient_rows (P : Slice U32) (hP : Red P.val) : values.to_coefficients P ⦃ r => AllRed r.val ∧
    Sized (rowsOf r.val) P.val.length P.val.length ∧ rowsOf r.val = toCoefficients (fq P.val) ⦄ := by
  unfold values.to_coefficients values.to_coefficients_loop0
  dsimp only
  apply spec_bind (vfill _ _ _ rfl); intro v hv
  have cl : (core.clone.CloneallocvecVec core.clone.CloneU32).clone v = ok v := by
    obtain ⟨s, e, hs⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← hs]
  apply spec_bind (vfill _ _ _ cl); intro out ho
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U32)) => s.val.length = P.val.length ∧
    ∀ e < P.val.length, s.val[e]!.val.length = P.val.length ∧ Red s.val[e]!.val ∧ ∀ j < k,
      (s.val[e]!.val[j]!.val : Fq) = (Lagrange.basis (Finset.range P.val.length) ((fq P.val)[·]!) j).coeff e) _ 0#usize P.len out
    (by simp) ⟨by simp [ho], fun e he => by simp [ho, he, hv, Red, q_val]⟩ ?_ ?_
  · rintro j it it' s hj hn ⟨m1, m2⟩
    have hj' : j.val < P.val.length := by simpa using hj
    simp only [values.to_coefficients_loop0.body, hn, bind_tc_ok]
    apply spec_bind (basis_spec P j hP hj'); rintro p ⟨p1, p2, p3⟩
    apply spec_bind (column_spec P.len j p s hj p1 m1 fun e he => (m2 e he).1); rintro r ⟨r1, r2⟩
    refine (spec_ok _).2 ⟨_, rfl, r1, fun e he => ?_⟩
    obtain ⟨n1, n2, n3⟩ := m2 e he
    rw [r2 e he]
    refine ⟨by rw [List.length_set, n1], n2.set _ (p2.get _), fun u hu => ?_⟩
    rw [get_put (by omega)]
    split
    · subst_vars
      exact p3 e (by omega)
    · exact n3 u (by omega)
  · rintro it it' s hn ⟨m1, m2⟩
    simp only [values.to_coefficients_loop0.body, hn, bind_tc_ok]
    have e : rowsOf s.val = toCoefficients (fq P.val) := by
      refine list_ext! (by simp [rowsOf, toCoefficients, m1]) fun e he => ?_
      have he : e < P.val.length := by simpa [rowsOf, m1] using he
      rw [rowsOf_row, toCoefficients, fq_length, range_map_get _ he]
      exact fq_eq_map (m2 e he).1 (m2 e he).2.2
    refine (spec_ok _).2 ⟨_, rfl, fun w hw => ?_, ?_, e⟩
    · obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hw
      simpa [hu] using (m2 u (m1 ▸ hu)).2.1
    · rw [e]
      refine ⟨by simp [toCoefficients], fun w hw => ?_⟩
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hw
      simp

end Refine.Freshet.Prepare
