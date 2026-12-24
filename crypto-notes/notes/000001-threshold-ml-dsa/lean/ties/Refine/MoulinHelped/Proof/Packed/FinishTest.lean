import Refine.MoulinHelped.Proof.Packed.FinishBase
open Common Moulin MoulinMajority MoulinMajority.Check MoulinHelped MoulinHelped.Packed
/-! # The last test of a packed batch -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Helped.Eng (ClaimIs KsAre MClaim RelationsIs)
open Refine.Helped.Fold (Tab tab_vec tab_slice)
open Refine.Helped.Check (quadAt at_fps kis_fps entry_p entry_q join_bytes d_val dq_val)
variable {G : Setup} {X : Tables} {role : Role} {n : ℕ} {H H' : Here G} {e : prepare.Early} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed} {t : MoulinHelped.Task G} {i : Party G}

/-- The value at slot s of the polynomial through the first d + 1 rows, as the code forms it. -/
theorem slot_quad (S : Sound t) {dg : ℕ} (hd : dg + 1 ≤ t.partyList.length) {w : Party G → Vals} {c : ℕ → Vals} (hc : OnCurve false t.parties dg 16 w c) (s a : ℕ)
    (ha : a ≤ 8) : ∑ j ∈ range (dg + 1), Pk.weightG ((t.partyList.take (dg + 1)).map fun j => ((G.point j : ℕ) : Fp)) j (s : Fp) •
      quadAt (fun k => (rowsL false (t.partyList.take (dg + 1)) 16 w).getD k 0) (16 * j + a) = quad (curve dg c s) a := by
  obtain ⟨b1, -, b3, -, -⟩ := olds_facts S
  have nd := b1.sublist (List.take_sublist (dg + 1) _)
  have ll : (t.partyList.take (dg + 1)).length = dg + 1 := by simp [hd]
  have sub (j) (hj : j ∈ t.partyList.take (dg + 1)) := List.mem_of_mem_take hj
  apply Check.coords.injective; funext k
  have hk : k.val < 8 := k.isLt
  have e := congrFun (through_curve (x := G.point) (s := (t.partyList.take (dg + 1)).toFinset) (fun a ha b hb => point_injOn S.setup _
    (b3 a (sub a (by simpa using ha))) (b3 b (sub b (by simpa using hb)))) (fun a _ => (S.setup.1 a).2) (f := dg)
    (by rw [List.toFinset_card_of_nodup nd, ll]) c s) (a + k)
  have e2 := through_fst_list G.point nd (s := (t.partyList.take (dg + 1)).toFinset) (by simp) (fun j => curve dg c (G.point j) (a + k)) s
  have e3 : Check.coords (quad (curve dg c s) a) k = (curve dg c s (a + k)).1 := by simp [quad, wide, skip]
  have e4 : MoulinMajority.through G.point (t.partyList.take (dg + 1)).toFinset (fun a => curve dg c (G.point a)) s (a + k) =
      MoulinMajority.through G.point (t.partyList.take (dg + 1)).toFinset (fun j => curve dg c (G.point j) (a + k)) s := by simp [MoulinMajority.through, Finset.sum_apply]
  rw [e3, ← e, e4, e2, map_sum, Finset.sum_apply]
  refine (Fin.sum_univ_eq_sum_range _ _).symm.trans (Fintype.sum_equiv (finCongr ll.symm) _ _ fun j => ?_)
  obtain ⟨j, rfl⟩ := (finCongr ll).surjective j
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  have := rowsL_getD (h := false) (w := w) (n := 16) (t.partyList.take (dg + 1)) j.isLt (k := a + k) (by omega)
  have q (φ : ℕ → Fp) (m : ℕ) : Check.coords (quadAt φ m) k = φ (m + k) := by simp [quadAt]
  refine (q _ _).trans ?_
  rw [add_assoc]
  exact this.trans (hc _ (mem_olds.1 (sub _ (List.getElem_mem _))) _ (by omega))
theorem test_round (R : Round X role 16 H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role 16 p) : packed.finish.Packed.test p e.ch d ⦃ r =>
    r = if Test H'.l.task γ 17 then .Ok () else .Err (faultOf H'.why) ⦄ := by
  have L := S.all.layout; have C := R.early.ch; have So := R.sound; have F := L.facts; have mx := L.max; have k63 := F.k63
  have hσ := S.all.sigma (by omega); have hk := L.ok.packed; have ld := L.d; have lk := L.k
  set t := H'.l.task with ht
  set w := (γ 17).list with hw
  let f : MoulinHelped.Field G := .echo "gate" t.partyList (dealtTo t true) [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]
  have hf : H.l.fields = [f] := by rw [R.fields, rounds_eq hk]; rfl
  obtain ⟨b1, b2, b3, -, b5⟩ := olds_facts So
  have ol : t.partyList.length = #t.parties := length_sort _
  have dl : deg t + 1 ≤ t.partyList.length := by have := F.old; omega
  have sub : dealtTo t true ⊆ t.partyList := fun j hj => mem_olds.2 (F.keepOld (mem_kept.1 hj))
  have en (j) : f.entry t j = [(false, 16), (false, 8)] ++ if j ∈ dealtTo t true then [(false, 24), (false, 8), (true, 16)] else [] := by
    simp only [f, Field.entry, if_neg hk]
  have rows {F : Type} {I : field.Scalar F} {b : Bool} {A : Laws I (modulus b)} (Sd : Side A b) {ls : List (Party G)} (hs : ls ⊆ t.partyList) (nd : ls.Nodup)
      (v : Usize) {cnt : ℕ} {a : ℕ × ℕ} (hv : ∀ j ∈ ls, (f.entry t j)[v.val]? = some (b, cnt) ∧ Form.span ((f.entry t j).take v.val) = a) :
      RowsAre A d 0#usize v t ls cnt fun j => skip a (w j) := fun q hq => by
    refine spec_mono (R.landed.rows_spec Sd (f := f) (by rw [hf]; rfl) rfl (by rw [R.t_eq]; exact hs) ((nd.length_le_of_subset hs).trans (by have := So.olds_le; omega))
      (by rw [R.t_eq]; exact hq) (by rw [R.t_eq]; exact fun j hj => (hv j hj).1) (l' := H.linkAt X x common) rfl
      { pk := fun _ => [] } (H.auditAt X x) common) fun r hr => ⟨hr.1, hr.2.trans ?_⟩
    rw [← R.heard, R.t_eq]
    exact List.flatMap_congr fun j hj => by dsimp only; rw [show Form.span ((f.entry H'.l.task j).take v.val) = a from (hv j hj).2]
  have eO : (fit G.point t.parties (deg t) fun j => cut (24, 0) (w j)).isSome ↔
      FitsIn false t.parties (deg t) 16 (fun j => skip (0, 0) (w j)) ∧ FitsIn false t.parties (deg t) 8 fun j => skip (16, 0) (w j) := by
    rw [fit_iff_halves (m := (24, 0)) fun j _ => ?_, and_iff_left fitsIn_zero]
    · exact (fitsIn_add (h := false) (n := 8) (16, 0)).trans (and_congr
        (fitsIn_congr fun j _ k hk => by simp [half_cut, half_skip, show k < 24 by change k < 16 at hk; omega])
        (fitsIn_congr fun j _ k hk => by simp [half_cut, half_skip, show 16 + k < 24 by omega]))
    · funext k; simp only [cut]; refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> rfl
  have eK : (fit G.point t.holders t.f fun j => skip (24, 0) (w j)).isSome ↔ (FitsIn false t.holders t.f 24 (fun j => skip (24, 0) (w j)) ∧
      FitsIn false t.holders t.f 8 fun j => skip (48, 0) (w j)) ∧ FitsIn true t.holders t.f 16 fun j => skip (56, 0) (w j) := by
    rw [fit_iff_halves (m := (32, 16)) fun j hj => ?_]
    · exact and_congr ((fitsIn_add (h := false) (n := 8) (24, 0)).trans (and_congr_right' (fitsIn_congr fun j _ k _ => by
        simp only [half_skip, Bool.false_eq_true, if_false]; congr 2; omega))) (fitsIn_congr fun j _ k _ => by simp [half_skip])
    · have := Check.listed_cut R.landed hf rfl (l' := H.linkAt X x common) rfl { pk := fun _ => [] } (H.auditAt X x) common
        (j := j) (by rw [R.t_eq]; exact sub (mem_kept.2 hj))
      rw [← R.heard, R.t_eq, en, if_pos (mem_kept.2 hj)] at this
      rw [show w j = cut (56, 16) (w j) from this]
      funext k; simp only [cut, skip]; refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> first | rfl | omega
  have why : H'.why = if (fit G.point t.parties (deg t) fun j => cut (24, 0) (w j)).isSome ∧
      (fit G.point t.holders t.f fun j => skip (24, 0) (w j)).isSome then .falseRelation else .inconsistent := by
    have e : (t.rounds.getD 16 []).head? = some f := by rw [rounds_eq hk]; rfl
    simp only [Here.why, R.early.early.2.1, R.n_eq, R.head, Nat.add_sub_cancel, ← ht, e, f, ne_eq, not_true_eq_false, if_false, if_neg hk]
    rfl
  have T : Test t γ 17 = ∃ c ∈ fit G.point t.parties (deg t) fun j => cut (24, 0) (w j), ∃ u ∈ fit G.point t.holders t.f fun j => skip (24, 0) (w j),
      ∑ s ∈ range t.slots, (course t γ).σ ^ (s + 1) * (quad (curve (deg t) c (slotAt s)) 0 * quad (curve (deg t) c (slotAt s)) 8) +
        quad (u 0) 0 * quad (u 0) 8 = quad (u 0) 16 := by
    simp only [Test, hw, Nat.reduceEqDiff, if_false, if_true, decide_eq_true_eq]
  have stop {a : Abort} (ha : a = .Inconsistent) (h : ¬ ((fit G.point t.parties (deg t) fun j => cut (24, 0) (w j)).isSome ∧
      (fit G.point t.holders t.f fun j => skip (24, 0) (w j)).isSome)) :
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) (.Err a) ⦃ r =>
        r = if Test t γ 17 then .Ok () else .Err (faultOf H'.why) ⦄ := by
    rw [err_back, spec_ok, T, if_neg fun ⟨_, u, _, v, _⟩ => h ⟨by rw [u]; rfl, by rw [v]; rfl⟩, why, if_neg h, ha]; rfl
  have atO (v : Usize) {cnt a} (hc : cnt < 2 ^ 24) (hv : ∀ j, (f.entry t j)[v.val]? = some (false, cnt) ∧ Form.span ((f.entry t j).take v.val) = a)
      (q : Slice Usize) (hq : nats q.val = placesOf t t.partyList) := at_zero_spec (X := X.ext) (h := false) So.wide C.group
        (rows (A := fpLaws) side_p (List.Subset.refl _) b1 v fun j _ => hv j) b1 b2 b3 q hq p.l.d (by omega) hc
  have atK {F' : Type} {I : field.Scalar F'} {b : Bool} {A : Laws I (modulus b)} (Sd : Side A b) (v : Usize) {cnt a} (hc : cnt < 2 ^ 24)
      (hv : ([(false, 16), (false, 8), (false, 24), (false, 8), (true, 16)] : Form)[v.val]? = some (b, cnt) ∧
        Form.span (([(false, 16), (false, 8), (false, 24), (false, 8), (true, 16)] : Form).take v.val) = a) :=
    at_zero_spec (X := X.ext) So.wide C.group (rows Sd sub (Finset.sort_nodup ..) v fun j hj => by rw [en, if_pos hj]; exact hv) (Finset.sort_nodup ..)
      (fun j hj => b2 j (sub hj)) (fun j hj => b3 j (sub hj)) e.ch.group.holders.deref (by rw [deref_val]; exact C.group.holders) e.ch.group.f
      (by rw [C.group.f, dealtTo, length_sort]; exact (Nat.succ_le_succ (Nat.le_mul_of_pos_left _ two_pos)).trans F.keep) hc
  have kt : (dealtTo t true).toFinset = t.holders := sort_toFinset ..
  simp only [b5, ld] at atO
  simp only [kt, C.group.f] at atK
  unfold packed.finish.Packed.test
  refine spec_bind C.group.olds_spec fun O hO => spec_bind (atO 0#usize (cnt := 16) (a := (0, 0)) (by omega) (fun j => by rw [en]; exact ⟨rfl, rfl⟩) _
    (by rwa [deref_val])) fun r0 h0 => ?_
  rcases r0 with v0 | a
  swap
  · rw [err_branch, bind_tc_ok]; exact stop h0.1 fun h => h0.2 (eO.1 h.1).1
  rw [ok_branch, bind_tc_ok]
  refine spec_bind (atO 1#usize (cnt := 8) (a := (16, 0)) (by omega) (fun j => by rw [en]; exact ⟨rfl, rfl⟩) _ (by rwa [deref_val])) fun r1 h1 => ?_
  rcases r1 with v1 | a
  swap
  · rw [err_branch, bind_tc_ok]; exact stop h1.1 fun h => h1.2 (eO.1 h.1).2
  rw [ok_branch, bind_tc_ok]
  refine spec_bind (atK (A := fpLaws) side_p 2#usize (cnt := 24) (a := (24, 0)) (by omega) ⟨rfl, rfl⟩) fun r2 h2 => ?_
  rcases r2 with v2 | a
  swap
  · rw [err_branch, bind_tc_ok]; exact stop h2.1 fun h => h2.2 (eK.1 h.2).1.1
  rw [ok_branch, bind_tc_ok]
  refine spec_bind (atK (A := fpLaws) side_p 3#usize (cnt := 8) (a := (48, 0)) (by omega) ⟨rfl, rfl⟩) fun r3 h3 => ?_
  rcases r3 with v3 | a
  swap
  · rw [err_branch, bind_tc_ok]; exact stop h3.1 fun h => h3.2 (eK.1 h.2).1.2
  rw [ok_branch, bind_tc_ok]
  refine spec_bind (atK (A := fqLaws) side_q 4#usize (cnt := 16) (a := (56, 0)) (by omega) ⟨rfl, rfl⟩) fun r4 h4 => ?_
  rcases r4 with v4 | a
  swap
  · rw [err_branch, bind_tc_ok]; exact stop h4.1 fun h => h4.2 (eK.1 h.2).2
  rw [ok_branch, bind_tc_ok]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (eO.2 ⟨h0.1, h1.1⟩)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (eK.2 ⟨⟨h2.1, h3.1⟩, h4.1⟩)
  have W := (holdsIn_p.1 (h2.2 u (onCurve_of_fit hu _ _))).fps
  have oc : OnCurve false t.parties (deg t) 16 (fun j => skip (0, 0) (w j)) c := (onCurve_of_fit hc false 16).congr fun j _ k hk => by
    simp [half_cut, half_skip, show k < 24 by omega]
  have Ol : O.val.length = t.partyList.length := by simpa [placesOf] using congrArg List.length hO
  have gl : e.ch.group.old.val.length = t.partyList.length := C.group.old_length
  have o128 := So.olds_le
  dsimp only
  step as ⟨i, hi⟩
  refine spec_bind (Pts.vec_to O i (by omega)) fun s5 h5 => spec_bind (rows (A := fpLaws) side_p (List.take_subset (deg t + 1) _)
    (b1.sublist (List.take_sublist ..)) 0#usize (cnt := 16) (a := (0, 0)) (fun j _ => by rw [en]; exact ⟨rfl, rfl⟩) s5
    (by rw [h5, nats_take, hO, hi, ld, placesOf, placesOf, List.map_take])) fun rw' g12 => ?_
  obtain ⟨g1, g2⟩ := g12
  step as ⟨i1, hi1⟩
  refine spec_bind (Pts.vec_to _ i1 (by omega)) fun s6 h6 => spec_bind (points_numbers_spec fpLaws s6) fun base ⟨g3, g4⟩ => ?_
  step as ⟨i2, hi2⟩
  have eb : base.val.map fpLaws.val = (t.partyList.take (deg t + 1)).map fun j => ((G.point j : ℕ) : Fp) := by
    rw [g4, h6, List.map_take, show e.ch.group.old.val.map (·.val) = _ from C.group.old, hi1, ld]; simp [numL, List.map_take, Function.comp_def, ht]
  have bl : base.val.length = deg t + 1 := by simpa [dl] using congrArg List.length eb
  refine spec_bind (slots_spec fpLaws 0#usize p.l.k (by simp) (by omega)) fun sl ⟨g5, g6⟩ =>
    spec_bind (weights_spec fpLaws base.deref i2 sl.deref (by rwa [deref_val]) (by rwa [deref_val]) (by rw [deref_val]; omega)) fun Wt ⟨w1, w2⟩ => ?_
  have TW := weight_rows w1 w2
  rw [deref_val, deref_val, g6, eb] at TW
  simp only [List.length_map, List.length_range'] at TW
  have rl : rw'.val.length = 16 * (deg t + 1) := by
    have := congrArg List.length g2
    rw [List.length_map, rowsL_length] at this; simpa [dl] using this
  have RF : Fps rw'.deref.val (16 * (deg t + 1)) fun k => (rowsL false (t.partyList.take (deg t + 1)) 16 fun j => skip (0, 0) (w j)).getD k 0 := by
    rw [deref_val]
    exact Fps.of rl fun k hk => ⟨g1 _ (List.getElem_mem hk), by rw [← g2, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]; rfl⟩
  unfold packed.finish.Packed.test_loop0
  let q (s a : ℕ) := quad (curve (deg t) c (slotAt s)) a
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec K) => KsAre z.val k fun s => q s 0 * q s 8)
    (fun z : alloc.vec.Vec K => KsAre z.val t.slots fun s => q s 0 * q s 8) 0#usize p.l.k _ (by simp) (Tab.nil _) ?_ ?_) fun pr hpr => ?_
  · intro s it it' z hs u' h6
    have := h6.1
    obtain ⟨row, er, hrow⟩ := spec_imp_exists (tab_vec Wt s TW (by simpa using hs))
    rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map, List.getElem_range', show (0#usize).val + 1 * id s.val = s.val by simp] at hrow
    let τ (a j : ℕ) : Kp := Pk.weightG ((t.partyList.take (deg t + 1)).map fun j => ((G.point j : ℕ) : Fp)) j (slotAt s.val : Fp) •
      quadAt (fun k => (rowsL false (t.partyList.take (deg t + 1)) 16 fun j => skip (0, 0) (w j)).getD k 0) (16 * j + a)
    simp only [packed.finish.Packed.test_loop0.body, u', bind_tc_ok, uncurry_apply_pair]
    refine spec_bind k_zero fun x0 hx0 => spec_bind k_zero fun y0 hy0 => ?_
    step as ⟨j, hj⟩
    unfold packed.finish.Packed.test_loop0_loop0
    refine spec_bind (index_loop _ (fun k (z : K × K) => KIs z.1 (∑ j ∈ range k, τ 0 j) ∧ KIs z.2 (∑ j ∈ range k, τ 8 j))
      (fun z : K × K => KIs z.1 (q s.val 0) ∧ KIs z.2 (q s.val 8)) 0#usize j _ (by simp) ⟨hx0, hy0⟩ ?_ ?_) ?_
    · rintro k it it' ⟨a, b⟩ hk' u'' ⟨h7, h8⟩
      simp only [packed.finish.Packed.test_loop0_loop0.body, u'', er, bind_tc_ok, uncurry_apply_pair]
      step as ⟨m, hm⟩
      refine spec_bind (at_fps RF m (by omega)) fun e0 he0 => spec_bind (fps_vec hrow k (by omega)) fun f0 hf0 =>
        spec_bind (k_scale he0 f0 hf0.1) fun e1 he1 => spec_bind (k_add h7 he1) fun a' ha => ?_
      step as ⟨m1, hm1⟩
      step as ⟨m2, hm2⟩
      refine spec_bind (at_fps RF m2 (by omega)) fun e2 he2 => spec_bind (fps_vec hrow k (by omega)) fun f1 hf1 =>
        spec_bind (k_scale he2 f1 hf1.1) fun e3 he3 => spec_bind (k_add h8 he3) fun b' hb => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [sum_range_succ]; rwa [show fpOf f0 = _ from hf0.2, show 8 * m.val = 16 * k.val + 0 by omega] at ha
      · rw [sum_range_succ]; rwa [show fpOf f1 = _ from hf1.2, show 8 * m2.val = 16 * k.val + 8 by omega] at hb
    · rintro it it' ⟨a, b⟩ u'' ⟨h7, h8⟩
      simp only [packed.finish.Packed.test_loop0_loop0.body, u'', bind_tc_ok, uncurry_apply_pair]
      rw [hj, ld] at h7 h8
      exact (spec_ok _).2 ⟨_, rfl, (congrArg (KIs a) (slot_quad So dl oc _ 0 (by omega))).mp h7, (congrArg (KIs b) (slot_quad So dl oc _ 8 le_rfl)).mp h8⟩
    rintro ⟨a, b⟩ ⟨h7, h8⟩
    refine spec_bind (k_mul h7 h8) fun m hm => ?_
    step as ⟨z', hz⟩
    exact ⟨_, rfl, hz ▸ Tab.push (R := KIs) h6 hm⟩
  · intro it it' z u' h6
    simp only [packed.finish.Packed.test_loop0.body, u', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lk ▸ h6⟩
  have W' : Fps v2.deref.val 24 fun k => (u 0 k).1 := by rwa [deref_val]
  refine spec_bind (over_slots_spec hσ _ (by rwa [deref_val])) fun e0 he0 => spec_bind (at_fps W' 0#usize (by simp)) fun e1 he1 =>
    spec_bind (at_fps W' 1#usize (by simp)) fun e2 he2 => spec_bind (k_mul he1 he2) fun e3 he3 => spec_bind (k_add he0 he3) fun e4 he4 =>
    spec_bind (at_fps W' 2#usize (by simp)) fun e5 he5 => spec_bind (Ext.eq_spec fpLaws _ he4 he5) fun b hb => ?_
  rw [why, if_pos (c := _ ∧ _) ⟨by rw [hc]; rfl, by rw [hu]; rfl⟩, require_eq, spec_ok, T]
  simp only [hc, hu, Option.mem_def, Option.some.injEq, exists_eq_left']
  exact if_congr hb rfl rfl
end Refine.Helped.Packed
