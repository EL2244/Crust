import Refine.Freshet.Proof.Prepare.Checks.Take
import Refine.Freshet.Proof.Prepare.Parts
/-! # The coordinator: verdicts and the count -/
noncomputable section
namespace Refine.Freshet.Prepare.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (byteList)
open Refine.RangeKeys (Wide Gives Moves A32 A64 Strings vidx sidx srange sfrom vrange vto vfrom vmut vget sget vempty vpush get_last
  vfill new_val vext dext aext alen bytes_zeros' uadd umul less more times yes no party_loop upto_succ one_yes one_no upto_get owned_get
  owned_out owned_length owned_snoc bytes_eq_nil upto_eq flat_loop list_loop flatMap_const flatMap_ite bytes_cut bytes_get byte_one
  small_cast8 digest_at_spec digest_from_spec)
open Refine.RangeKeys.Spec (cut zeros packedLen keyIn Fault)
variable {O : Oracles} {g : Group} {grp : shape.Group}
variable {x : coordinator.Checking}

theorem complaint (b : U8) : b = party.COMPLAINT ↔ byte b = (2 : Fin 256) := by
  unfold party.COMPLAINT
  exact ⟨fun e => e ▸ rfl, fun e => byte_injective e⟩
theorem verdicts_len_spec (hw : Wide) (h : GroupIs grp g) (hf : (shapeOf x.shape).Fits g) (l : Usize) (v : Slice U8)
    (hl : l.val ∈ g.s.parties) (hv : g.s.n ≤ v.val.length) : x.verdicts_len grp l v ⦃ r => r.val = g.s.n +
      ((g.s.parties.filter fun i => (bytes v.val)[i - 1]! = (2 : Fin 256)).map fun i =>
        64 + (shapeOf x.shape).parcelLen g i l.val).sum ⦄ := by
  obtain ⟨s1, s2⟩ := h.setting.ok
  have hn := h.setting.n
  have w : 2 ^ 62 ≤ Usize.max := hw
  unfold coordinator.Checking.verdicts_len coordinator.Checking.verdicts_len_loop
  step as ⟨e, he⟩
  refine party_loop _ (fun k (n : Usize) => n.val = g.s.n + (((List.range' 1 k).filter fun i =>
    (bytes v.val)[i - 1]! = (2 : Fin 256)).map fun i => 64 + (shapeOf x.shape).parcelLen g i l.val).sum ∧
    n.val ≤ 128 + 268435456 * k) _ g.s.n e _ (by omega) ⟨hn, by omega⟩ ?_ ?_
  · rintro i k it it' n hi hk e' ⟨h1, h2⟩
    obtain ⟨j, ej, hj⟩ := less i hi
    have := parcel_size hf h.setting.ok i.val l.val
    unfold coordinator.Checking.verdicts_len_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, sget v hj (by omega), complaint, ← bytes_get]
    rw [upto_succ, List.filter_append, List.map_append, List.sum_append, ← Nat.add_assoc, ← h1]
    split
    · apply spec_bind (parcel_len_spec hw h hf i l (mem_parties.2 (by omega)) hl)
      intro m hm
      apply spec_bind (uadd _ m (by scalar_tac))
      intro a ha
      apply spec_bind (uadd n a (by scalar_tac))
      intro b hb
      refine (spec_ok _).2 ⟨_, rfl, ?_, by scalar_tac⟩
      rw [one_yes (by exact decide_eq_true ‹_›), hb, ha, hm, hi]; simp
    · exact (spec_ok _).2 ⟨_, rfl, by rw [one_no (by exact fun c => ‹¬ _› (of_decide_eq_true c))]; simp, by omega⟩
  · rintro it it' n e' h'
    unfold coordinator.Checking.verdicts_len_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h'.1⟩

/-- The dealers past the k-th on which the verdicts complain. -/
def rest (g : Group) (v : Bytes) (k : ℕ) : List ℕ := (List.range' (k + 1) (g.s.n - k)).filter fun i => v[i - 1]! = (2 : Fin 256)
theorem rest_succ (v : Bytes) {k : ℕ} (h : k < g.s.n) :
    rest g v k = if v[k]! = (2 : Fin 256) then (k + 1) :: rest g v (k + 1) else rest g v (k + 1) := by
  rw [rest, show g.s.n - k = g.s.n - (k + 1) + 1 by omega, List.range'_succ, List.filter_cons]
  simp only [decide_eq_true_eq]; rfl
/-- After the first k dealers, the hearing of the rest from the place reached gives S, or it has ended in S. -/
def Hears (O : Oracles) (g : Group) (l : ℕ) (v : Bytes) (S : Checking) (k : ℕ) (s : coordinator.Checking × Bool × Usize) : Prop :=
  (checkingOf s.1).Ok g ∧ ((checkingOf s.1).Joined l ∧ (checkingOf s.1).Began g O) ∧ (s.2.1 = true → hear O g l (rest g v k) (v.drop s.2.2.val) (checkingOf s.1) = S ∧
    s.2.2.val + ((rest g v k).map fun i => 64 + (shapeOf s.1.shape).parcelLen g i l).sum = v.length) ∧
    (s.2.1 = false → checkingOf s.1 = S)

theorem judge_spec [X : Ext] (U : At X O grp g) (hx : (checkingOf x).Ok g) (began : (checkingOf x).Began g O)
    (l : Usize) (v : Slice U8) :
    x.judge grp l v ⦃ y => checkingOf y = (checkingOf x).judge O g l.val (bytes v.val) ∧ (checkingOf y).Ok g ⦄ := by
  obtain ⟨s1, s2⟩ := U.group.setting.ok
  have hn := U.group.setting.n
  have big := usize_big
  have lv : v.val.length ≤ Usize.max := v.property
  generalize hS : Checking.judge O g _ _ _ = S
  unfold Checking.judge at hS
  dsimp only at hS
  unfold coordinator.Checking.judge coordinator.Checking.judge_loop
  rw [began_on U hx began, bind_tc_ok, if_pos rfl]
  refine ite_spec (fun c => (spec_ok _).2 ⟨no hS fun d => by have := mem_parties.1 d.1; scalar_tac, hx⟩) fun l1 => ?_
  refine ite_spec (fun c => (spec_ok _).2 ⟨no hS fun d => by have := mem_parties.1 d.1; scalar_tac, hx⟩) fun l2 => ?_
  have hl : l.val ∈ g.s.parties := mem_parties.2 ⟨by scalar_tac, by scalar_tac⟩
  have := mem_parties.1 hl
  apply spec_bind (joined_spec hx l hl)
  intro t ht
  refine ite_spec (fun c1 => ?_) fun c => (spec_ok _).2 ⟨no hS fun d => c (ht.2 d.2.1), hx⟩
  refine ite_spec (fun c => (spec_ok _).2 ⟨no hS fun d => by have := d.2.2; rw [bytes_length] at this; scalar_tac, hx⟩) fun c2 => ?_
  have hv : g.s.n ≤ v.val.length := by scalar_tac
  apply spec_bind (verdicts_len_spec U.wide U.group hx.1 l v hl hv)
  intro m hm
  step as ⟨e, he⟩
  refine party_loop _ (Hears O g l.val (bytes v.val) S) _ g.s.n e _ (by omega) ⟨hx, ⟨ht.1 c1, began⟩, fun c => ?_, fun c => ?_⟩ ?_ ?_
  · have c : v.val.length = m.val := by simpa [← vec_len_val] using congrArg (·.val) (of_decide_eq_true c)
    rw [← bytes_length, hm] at c
    dsimp only
    rw [hn]
    exact ⟨(yes hS ⟨hl, ht.1 c1, c⟩).symm, c.symm⟩
  · refine no hS fun d => of_decide_eq_false c (UScalar.eq_of_val_eq ?_)
    exact ((bytes_length _).symm.trans d.2.2).trans hm.symm
  · rintro i k it it' ⟨y, honest, a⟩ hi hk e' ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    obtain ⟨j, ej, hj⟩ := less i hi
    unfold coordinator.Checking.judge_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, sget v hj (by omega), complaint, ← bytes_get, lift]
    refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, h1, h2, nofun, fun _ => h4 (by simpa using c)⟩
    obtain ⟨h3, h4⟩ := h3 c
    rw [rest_succ _ hk] at h3 h4
    refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, h1, h2, fun _ => by rw [if_neg c] at h3 h4; exact ⟨h3, h4⟩, nofun⟩
    rw [if_pos c] at h3 h4
    rw [List.map_cons, List.sum_cons, bytes_length, ← hi] at h4
    have mi : i.val ∈ g.s.parties := mem_parties.2 (by omega)
    have := lens h1
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (uadd a 64#usize (by scalar_tac))
    replace hb : b.val = a.val + 64 := hb
    simp only [eb, bind_tc_ok]
    apply spec_bind (parcel_len_spec U.wide U.group h1.1 i l mi hl)
    intro p hp
    apply spec_bind (uadd b p (by omega))
    intro z hz
    have dr : ((bytes v.val).drop a.val).drop (64 + (shapeOf y.shape).parcelLen g i.val l.val) = (bytes v.val).drop z.val := by
      rw [List.drop_drop, hz, hb, hp, Nat.add_assoc]
    have out : ∀ n : alloc.vec.Vec U8, (nats n.val).Nodup →
        hear O g l.val (rest g (bytes v.val) (k + 1)) ((bytes v.val).drop z.val)
          (Checking.leaveOut { checkingOf y with named := nats n.val } i.val) = S → (do
        let y1 ← coordinator.Checking.leave_out { y with named := n } i
        ok (cont (it', y1, true, z)) : Result (ControlFlow _ coordinator.Checking)) ⦃ r =>
          ∃ s', r = cont (it', s') ∧ Hears O g l.val (bytes v.val) S (k + 1) s' ⦄ := by
      intro n nd hs
      obtain ⟨a1, a2, a3, a4, a5, a6, -, a8⟩ := h1
      apply spec_bind (leave_out_spec (g := g) (x := { y with named := n }) ⟨a1, a2, a3, a4, a5, a6, nd, a8⟩ i mi)
      rintro y1 ⟨q1, q2⟩
      refine (spec_ok _).2 ⟨_, rfl, q2, by rw [q1]; exact h2, fun _ => ⟨by rw [q1]; exact hs, ?_⟩, nofun⟩
      rw [show shapeOf y1.shape = shapeOf y.shape from congrArg Checking.shape q1, bytes_length, ← hi]
      dsimp only
      omega
    rw [hear, ← hi] at h3
    simp only [vget y.fronts hj (by omega), bind_tc_ok, vempty, decide_eq_true_eq]
    have kk : k = i.val - 1 := by omega
    by_cases c1 : (y.fronts.val[k]!).val = []
    · rw [if_pos c1]
      rw [if_pos (kk ▸ (front_nil _).2 c1)] at h3
      refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun _ => ⟨by rw [← dr, ← hi]; exact h3, ?_⟩, nofun⟩
      rw [bytes_length, ← hi]
      dsimp only
      omega
    rw [if_neg fun d => c1 (kk ▸ (front_nil _).1 d)] at h3
    simp only [if_neg c1, bind_assoc_eq, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (digest_from_spec v a (by omega))
    intro sd hsd
    apply spec_bind (srange v b z p.val hz (by omega))
    rintro s ⟨hs, -⟩
    apply spec_bind (convicts_spec U h1 h2.2 i l sd s mi hl (kk ▸ c1) h2.1)
    intro u hu
    rw [hsd, hs, bytes_cut, hb, hp, show cut (bytes v.val) (a.val + 64) _ = cut ((bytes v.val).drop a.val) 64 _ by
      rw [cut, cut, List.drop_drop]] at hu
    cases u
    · replace h3 := no h3 fun d => nomatch hu.2 d
      simp only [Bool.false_eq_true, if_false, bind_tc_ok]
      apply spec_bind (note_spec y.named _ h1.2.2.2.2.2.2.1)
      rintro n ⟨q1, q2⟩
      rw [small_cast8 l (by omega)] at q1
      obtain ⟨a1, a2, a3, a4, a5, a6, -, a8⟩ := h1
      refine (spec_ok _).2 ⟨_, rfl, ⟨a1, a2, a3, a4, a5, a6, q2, a8⟩, h2, nofun, fun _ => ?_⟩
      rw [← h3]; simp only [checkingOf, q1]
    · replace h3 := (yes h3 (hu.1 rfl)).symm
      simp only [if_true, bind_tc_ok]
      apply spec_bind (note_spec y.named _ h1.2.2.2.2.2.2.1)
      rintro n ⟨q1, q2⟩
      rw [small_cast8 i (by omega)] at q1
      refine out n q2 ?_
      rw [← dr, ← hi, q1]; exact h3
  · rintro it it' ⟨y, honest, a⟩ e' ⟨h1, h2, h3, h4⟩
    unfold coordinator.Checking.judge_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h1⟩
    cases honest
    · exact h4 rfl
    · have := (h3 rfl).1
      rwa [rest, Nat.sub_self] at this

theorem count_spec [X : Ext] (U : At X O grp g) (hx : (checkingOf x).Ok g) (salt : A32) (began : (checkingOf x).Began g O) : x.count grp salt ⦃ r =>
    Moves faultOf countedOf (fun y => (countedOf y).Ok g) r ((checkingOf x).count O g (bytes salt.val)) ⦄ := by
  obtain ⟨s1, s2⟩ := U.group.setting.ok
  have hn := U.group.setting.n
  have ht := U.group.setting.t
  have big := usize_big
  have := lens hx
  have := front_ge g (shapeOf x.shape)
  have := (Group.sizes U.group.setting.ok).2.2.1
  have ls : salt.val.length = 32 := salt.property
  generalize hS : Checking.count O g _ _ = S
  unfold Checking.count at hS
  dsimp only at hS
  unfold coordinator.Checking.count coordinator.Checking.count_loop
  rw [began_on U hx began, bind_tc_ok, if_pos rfl]
  simp only [lift, bind_tc_ok]
  apply spec_bind (to_vec_spec _)
  intro v hv
  rw [to_slice_val] at hv
  step as ⟨e, he⟩
  let I (k : ℕ) (s : alloc.vec.Vec U8 × alloc.vec.Vec U8) : Prop := ∃ d, s.1.val = salt.val ++ d ∧
    nats d = (List.range' 1 k).filter (fun i => (checkingOf x).fronts[i - 1]! ≠ []) ∧ d.length ≤ k ∧ s.2.val.length ≤ 64 * k ∧
    bytes s.2.val = (nats d).flatMap fun i => headerDig O (bytes x.sid.val) i ((checkingOf x).fronts[i - 1]!.take g.headerLen)
  apply spec_bind (party_loop _ I (fun r => r.1 = x ∧ I g.s.n r.2) g.s.n e (v, _) (by omega)
    ⟨[], by simp [hv], rfl, le_rfl, le_rfl, rfl⟩ ?_ ?_)
  · rintro ⟨y, req, hs⟩ ⟨rfl, d, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    rw [show g.s.parties.filter _ = nats d from h2.symm, Refine.Nilas.byteList_nats, nats_length] at hS
    have lr : req.val.length = 32 + d.length := by rw [h1, List.length_append, ls]
    simp only [uncurry_apply_pair]
    apply spec_bind (vfrom req 32#usize (by scalar_tac))
    rintro s ⟨hs', -⟩
    apply spec_bind (to_vec_spec s)
    intro D hD
    replace hD : D.val = d := by rw [hD, hs', h1]; exact List.drop_left' ls
    subst hD
    split
    · exact (spec_ok _).2 (yes hS (by scalar_tac))
    replace hS := no hS (by scalar_tac)
    apply spec_bind (label_deal_spec U.runs U.wide _ _ _ (by rw [Short, deref_val]; omega) (by rw [Short, deref_val]; omega))
    intro dl hdl
    rw [deref_val, deref_val, h5, h1, bytes_append] at hdl
    apply spec_bind (sort_all_spec U hx.1 dl _ (by rw [deref_val, h2]; exact List.filter_subset' _))
    rintro so ⟨q1, q2⟩
    rw [deref_val] at q1 q2
    refine (spec_ok _).2 ⟨?_, hx, ?_, by simp only [countedOf, nats_length]; scalar_tac, fun i hi => ?_, q2⟩
    · rw [← hS]; simp only [countedOf, q1, hdl, h1, bytes_append]; rfl
    · dsimp only [countedOf]
      rw [h2]
      exact ⟨(List.pairwise_lt_range' 1).filter _, fun p hp => mem_parties.1 (List.mem_of_mem_filter hp)⟩
    · dsimp only [countedOf] at hi
      rw [h2] at hi
      exact of_decide_eq_true (List.mem_filter.1 hi).2
  · rintro i k it it' ⟨req, hs⟩ hi hk e' ⟨d, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    obtain ⟨j, ej, hj⟩ := less i hi
    unfold coordinator.Checking.count_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, vget x.fronts hj (by omega), vempty, decide_eq_true_eq, lift]
    split
    · refine (spec_ok _).2 ⟨_, rfl, d, h1, ?_, by omega, by dsimp only; omega, h5⟩
      rw [upto_succ, List.filter_append, one_no (by exact fun c => of_decide_eq_true c ((front_nil _).2 ‹_›)), List.append_nil, h2]
    rename_i c
    have := front_len hx c
    have ci : (UScalar.cast .U8 i).val = k + 1 := by rw [small_cast8 i (by omega), hi]
    apply spec_bind (header_len_spec U.group)
    intro n hn'
    apply spec_bind (vto _ n (by omega))
    rintro hd ⟨hh, lh⟩
    apply spec_bind (label_header_spec U.runs U.wide _ _ hd (by rw [Short]; omega))
    intro a ha
    apply spec_bind (aext 64 hs a (by omega))
    rintro hs1 ⟨b1, n1⟩
    apply spec_bind (vpush req _ (by rw [h1, List.length_append]; omega))
    rintro r1 ⟨b2, -⟩
    have nd : nats (d ++ [UScalar.cast .U8 i]) = nats d ++ [k + 1] := by rw [nats_append, ← ci]; rfl
    refine (spec_ok _).2 ⟨_, rfl, d ++ [UScalar.cast .U8 i], by rw [b2, h1, List.append_assoc], ?_, by simp; omega,
      by dsimp only; omega, ?_⟩
    · rw [upto_succ, List.filter_append, one_yes (by exact decide_eq_true fun z => c ((front_nil _).1 z)), nd, h2]
    · dsimp only
      rw [nd, List.flatMap_append, List.flatMap_singleton, b1, h5, ha, ci, hh, bytes_take, hn', ← owned_get]; rfl
  · rintro it it' ⟨req, hs⟩ e' h
    unfold coordinator.Checking.count_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩

end Refine.Freshet.Prepare.Check
