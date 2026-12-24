import Refine.Freshet.Proof.Prepare.Judges.PlanParts
/-! # The second decision -/
noncomputable section
namespace Refine.Freshet.Prepare.Judges
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ Words WordsK bodyBytes byteList branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Moves A64 Strings vget sget vpush vfill vrange srange vfrom vto vmut umul uadd
  less more times nats_get rowsOf_get fq_get fq_cut fq_drop bytes_cut take_succ! get_mem set_get! small_cast8 yes no one_yes one_no
  upto_succ upto_get upto_ext owned_get list_ext! range_map_get aext dext cut_length)
open Refine.RangeKeys.Spec (Vals cut seedBytes shuffled robust bodyOf)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Refine.RangeKeys (k_val qbits_val shuffled_perm byteList_nats val_cast)

theorem key_body_spec : shape.KEY_BODY_LEN ⦃ n => n.val = 4416 ⦄ := by
  have big := usize_big
  unfold shape.KEY_BODY_LEN
  exact spec_mono (Refine.Nilas.packed_len_spec _ _ (by simp [qbits_val]) (by rw [k_val, qbits_val]; omega)) fun r hr => by
    rw [hr, k_val, qbits_val]
theorem clone_array {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Std.Array T N) :
    (core.clone.CloneArray N inst).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact e
theorem makers_facts {s : Setting} {T : List ℕ} (nd : T.Nodup) (h : ∀ i ∈ T, 1 ≤ i ∧ i ≤ s.n) :
    s.Rising (s.parties.filter (· ∈ T)) ∧ (s.parties.filter (· ∈ T)).length = T.length ∧ s.parties.filter (· ∈ T) ⊆ T := by
  have r : s.Rising (s.parties.filter (· ∈ T)) :=
    ⟨(List.pairwise_lt_range' 1).filter _, fun _ c => mem_parties.1 (List.mem_of_mem_filter c)⟩
  refine ⟨r, ((List.perm_ext_iff_of_nodup (rising_sizes r).1 nd).2 fun i => ?_).length_eq, fun i c => ?_⟩
  · rw [List.mem_filter, decide_eq_true_eq]; exact ⟨fun c => c.2, fun c => ⟨mem_parties.2 (h i c), c⟩⟩
  · exact of_decide_eq_true (List.mem_filter.1 c).2

theorem plan_spec [X : Ext] (U : At X O grp g) (x : coordinator.Judging) (hx : JudgingGood g x)
    (es : alloc.vec.Vec coordinator.Examined) (seed : A64) (began : (checkingOf x.counted.dealt).Began g O) 
    (hm : Matches x es.val) : x.plan grp es seed ⦃ r =>
      Moves faultOf coPlannedOf (CoPlannedGood g) r ((judgingOf x).plan O g (es.val.map examinedOf) (bytes seed.val)) ⦄ := by
  have ok := U.group.setting.ok
  have n2 := ok.2
  have en := U.group.setting.n
  have ef := U.group.setting.f
  have big := usize_big
  have hc : (countedOf x.counted).Ok g := hx.1.1
  have hf : (shapeOf x.counted.dealt.shape).Fits g := hc.1.1
  have k16 := (hf.sizes ok).2.2.2.2.2.1
  have rd : g.s.Rising (nats x.counted.dealers.val) := hc.2.1
  have eD : (es.val.map examinedOf).map (·.dealer) = nats x.counted.dealers.val := by
    rw [← hm.1, nats, List.map_map, List.map_map]; rfl
  obtain ⟨nd, ld⟩ := rising_sizes rd
  generalize hS : Judging.plan O g _ _ _ = S
  unfold Judging.plan at hS
  dsimp only at hS
  unfold coordinator.Judging.plan
  rw [began_on U hc.1 began, bind_tc_ok, if_pos rfl]
  dsimp only
  rw [ordered_spec U.runs, bind_tc_ok, if_pos (decide_eq_true (by rw [deref_val]; exact hm))]
  apply spec_bind (named_spec U.runs x _ hc.1.2.2.2.2.2.2.1 (by rw [deref_val]; exact hm))
  rintro v ⟨v1, v2⟩
  rw [deref_val] at v1
  have ec : (judgingOf x).counted.noted (((es.val.map examinedOf).filter (·.caught)).map (·.dealer)) =
      countedOf { x.counted with dealt := { x.counted.dealt with named := v } } := by
    simp only [countedOf, checkingOf, v1]; rfl
  rw [ec] at hS
  apply spec_bind (vfill _ _ _ (vec_clone _))
  intro o ho
  apply spec_bind (passing_spec es o (eD ▸ rd) (by rw [ho, en]))
  rintro ⟨ps, o'⟩ ⟨p1, p2⟩
  have sub : (nats ps.val).Sublist (nats x.counted.dealers.val) := by rw [p1, ← eD]; exact List.filter_sublist.map _
  rw [← p1, ← p2, nats_length] at hS
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  split
  · exact (spec_ok _).2 (yes hS (by scalar_tac))
  have many : g.s.f + 1 ≤ ps.val.length := by scalar_tac
  replace hS := no hS (by omega)
  apply spec_bind (label_coins_spec U.runs U.wide _ _)
  rintro dr ⟨d1, d2, d3⟩
  rw [vec_len_val] at d2 d3
  rw [to_slice_val] at d3
  apply spec_bind (shuffle_spec ps dr (fun j => ((coins O (bytes seed.val) ps.val.length)[j]!).val) d2.ge fun j _ => by
    rw [← d3, fq_get, val_cast (d1.get j)])
  intro P hP
  have pm : (nats P.val).Perm (nats ps.val) := hP ▸ shuffled_perm _ _ (by simp)
  rw [← hP] at hS
  have lP : P.val.length = ps.val.length := by simpa using pm.length_eq
  have l128 : P.val.length ≤ 128 := by have := sub.length_le; rw [nats_length] at this; omega
  have inP : nats P.val ⊆ nats x.counted.dealers.val := fun i hi => sub.subset (pm.subset hi)
  have ndP : (nats P.val).Nodup := pm.nodup_iff.2 (nd.sublist sub)
  have c8 := small_cast8 grp.setting.n (by omega)
  step as ⟨e, he⟩
  apply spec_bind (makers_spec _ P e g.s.n (by omega) (by omega))
  intro K hK
  rw [ef] at hK
  obtain ⟨k1, k2, k3⟩ := makers_facts (s := g.s) (ndP.sublist (List.take_sublist (g.s.f + 1) _)) fun i hi =>
    rd.2 i (inP (List.mem_of_mem_take hi))
  rw [show g.s.parties.filter _ = _ from hK.symm] at hS k1 k2 k3
  have inK : nats K.val ⊆ nats P.val := fun i hi => List.mem_of_mem_take (k3 hi)
  rw [List.length_take, nats_length P.val, min_eq_left (by omega)] at k2
  have lK : K.val.length = g.s.f + 1 := by rwa [nats_length] at k2
  apply spec_bind (keys_spec U.wide U.group hf)
  intro m hm'
  apply spec_bind (vfill _ _ _ (clone_array _ (clone_array _ fun _ => rfl) _))
  intro z hz
  rw [hm'] at hz
  have lz : z.val.length = (shapeOf x.counted.dealt.shape).keys := by simp [hz]
  have b0 := Nat.mul_le_mul k16 (show K.val.length ≤ 128 by omega)
  apply spec_bind (umul _ _ (by rw [vec_len_val, vec_len_val, lz]; omega))
  intro n hn
  rw [vec_len_val, vec_len_val, lz] at hn
  apply spec_bind (key_sums_spec U.wide U.group _ (ok_named hc v2) K n z (fun i hi => inP (inK hi)) (by omega) hn hz)
  rintro sums ⟨s1, s2⟩
  have ls : sums.val.length = (shapeOf x.counted.dealt.shape).keys := by simpa using congrArg List.length s2
  rw [show List.map _ (List.range (countedOf _).dealt.shape.keys) = _ from s2.symm] at hS
  apply spec_bind key_body_spec
  intro b hb
  apply spec_bind (umul _ _ (by rw [vec_len_val, hb]; omega))
  intro cap _
  apply spec_bind (bodies_spec sums _ rfl s1 (by omega))
  rintro q0 ⟨c0, n0⟩
  apply spec_bind (dext q0 K (by omega))
  rintro q1 ⟨c1, n1⟩
  apply spec_bind (dext q1 P (by omega))
  rintro q2 ⟨c2, n2⟩
  apply spec_bind (label_plan_spec U.runs U.wide _ _ (by rw [Short, deref_val]; omega))
  intro dg hdg
  refine (spec_ok _).2 ⟨?_, ok_named hc v2, ⟨⟨k2, k1, ndP, inK, inP, by simpa [planOf] using ls⟩, s1⟩,
    by simpa [owned, Setting.parties] using congrArg List.length p2⟩
  rw [← hS, byteList_nats, byteList_nats, ← c0, ← c1, ← c2]
  simp only [coPlannedOf, planOf, hdg, deref_val]
  rfl

end Refine.Freshet.Prepare.Judges
