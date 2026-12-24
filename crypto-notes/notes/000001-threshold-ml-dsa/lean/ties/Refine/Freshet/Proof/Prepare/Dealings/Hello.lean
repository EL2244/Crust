import Refine.Freshet.Proof.Prepare.Deal
import Refine.Freshet.Proof.Members
import Refine.RangeKeys.Proof.Seals
/-! # Rounds 1 and 2: hello and join -/
noncomputable section
namespace Refine.Freshet.Prepare.Dealings
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open ControlFlow
open Refine.Nilas (label branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves A32 A64 vidx sidx srange sto sfrom vrange vmut' vget vempty vpush
  get_last vfill zmut zref znew aext dext bytes_zeros' less times yes no party_loop upto_succ one_yes one_no mem_upto upto_get
  upto_ext owned_get small_cast8 bytes_cut bytes_get nats_get set_get! take_succ! idx_get not_mem_take get_mem byte_one)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen subVals)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem group_ne (a b : Std.Array U8 96#usize) (hb : bytes b.val = g.mark) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (bytes a.val ≠ g.mark)) := by
  rw [array_ne, ← hb]
  congr 1
  simp only [ne_eq, decide_eq_decide, not_iff_not]
  exact ⟨fun e => by rw [e], fun e => Aeneas.Std.Array.ext _ _ (bytes_inj.1 e)⟩
theorem same_bytes [X : Ext] (hX : Runs X O) (a b : Slice U8) :
    range_keys.wire.equal a b ⦃ r => r = true ↔ bytes a.val = bytes b.val ⦄ := Refine.RangeKeys.equal_spec hX.range a b

theorem hello_spec [X : Ext] (U : At X O grp g) (seed : A64) (lasting : A32) (me : Usize) :
    party.hello grp me seed lasting ⦃ r =>
      Moves id greetedOf (GreetedGood g) r (hello O g me.val (bytes seed.val) (bytes lasting.val)) ⦄ := by
  have s2 := U.group.setting.ok.2
  have hn := U.group.setting.n
  unfold party.hello hello
  split
  · exact (spec_ok _).2 (if_pos (by rw [mem_parties]; scalar_tac))
  split
  · exact (spec_ok _).2 (if_pos (by rw [mem_parties]; scalar_tac))
  have hm : 1 ≤ me.val ∧ me.val ≤ g.s.n := by scalar_tac
  rw [if_neg (not_not.2 (mem_parties.2 hm))]
  simp only [lift, bind_tc_ok, znew, zref, ct.open]
  apply spec_bind (label_once_seed_spec U.runs U.wide seed lasting grp.members.hash (UScalar.cast .U8 me))
  intro a hv
  rw [show bytes grp.members.hash.val = g.m.hash from congrArg Members.hash U.group.members, small_cast8 me (by omega)] at hv
  apply spec_bind (to_vec_spec _)
  intro v ev
  rw [to_slice_val] at ev
  have hvl : v.val.length = 32 := by rw [ev]; exact a.property
  apply spec_bind (one_time_spec U.runs _ (by rw [deref_val]; exact hvl))
  rw [deref_val, ev, hv]
  rintro (k | e) hr
  · simp only [branch_ok, bind_tc_ok]
    apply spec_bind (Refine.Nilas.public_key_spec k)
    intro s hs
    apply spec_bind (label_key_spec U.runs U.wide s)
    intro life hlife
    apply spec_bind (mark_spec U.group)
    intro a ha
    apply spec_bind (to_vec_spec _)
    intro v2 h2
    refine (spec_ok _).2 ⟨?_, mem_parties.2 hm, hvl⟩
    simp only [hr.1, greetedOf, h2, to_slice_val, hlife, hs, ha, hv, ev]
    rfl
  · simp only [branch_err, bind_tc_ok, residual_eq]
    refine (spec_ok _).2 ?_
    simp only [Gives] at hr ⊢
    simp only [hr]
    rfl

theorem join_loop_spec [X : Ext] (U : On X O grp g) (me e : Usize) (seed sid : A64) (lasting : A32)
    (v : alloc.vec.Vec A64) (hv : v.val = []) (he : e.val = g.s.n + 1) (hm : me.val ≤ g.s.n) (sd : ℕ → Bytes)
    (hsd : ∀ i, sd i = bytesG O "freshet/kem" (bytes seed.val ++ bytes lasting.val ++ bytes sid.val ++ le 1 me.val ++ le 1 i) 64) :
    party.Greeted.join_loop ⟨1#usize, e⟩ me seed lasting sid ⟨v⟩ (alloc.vec.Vec.new U8) (alloc.vec.Vec.new U8) ⦃ z reply ds =>
      arrays z.val.val = g.s.parties.map sd ∧
      bytes reply.val = (g.s.parties.filter (· ≠ me.val)).flatMap (fun i => O.kemKey (sd i)) ∧ reply.val.length ≤ 1568 * g.s.n ∧
      bytes ds.val = g.s.parties.flatMap (fun i => if i = me.val then zeros 64 else keyDig O (O.kemKey (sd i))) ∧
      ds.val.length = 64 * g.s.n ⦄ := by
  have s2 := U.group.setting.ok.2
  have big := usize_big
  unfold party.Greeted.join_loop
  refine party_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec A64) × alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
    arrays s.1.val.val = (List.range' 1 k).map sd ∧
      bytes s.2.1.val = ((List.range' 1 k).filter (· ≠ me.val)).flatMap (fun i => O.kemKey (sd i)) ∧ s.2.1.val.length ≤ 1568 * k ∧
      bytes s.2.2.val = (List.range' 1 k).flatMap (fun i => if i = me.val then zeros 64 else keyDig O (O.kemKey (sd i))) ∧
      s.2.2.val.length = 64 * k) _ g.s.n e _ he (by simp [hv, arrays]) ?_ ?_
  · rintro i k it it' ⟨z, reply, ds⟩ hi hk e' ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have lz : z.val.val.length = k := by simpa using congrArg List.length h1
    unfold party.Greeted.join_loop.body
    simp only [e', bind_tc_ok, zmut, zref, lift]
    apply spec_bind (label_kem_seed_spec U.runs U.wide seed lasting sid _ _)
    intro a ha
    rw [small_cast8 me (by omega), small_cast8 i (by omega), ← hsd, hi] at ha
    apply spec_bind (vpush _ a (by omega))
    rintro v1 ⟨hv1, lv1⟩
    have k1 : arrays v1.val = (List.range' 1 (k + 1)).map sd := by
      rw [hv1, upto_succ, List.map_append, ← h1]; simp [arrays, ha]
    split
    · rename_i c
      have c' : k + 1 = me.val := by rw [← hi, c]
      apply spec_bind (aext 64 ds _ (by omega))
      rintro d1 ⟨b1, l1⟩
      refine (spec_ok _).2 ⟨_, rfl, k1, ?_, by dsimp only; omega, ?_, by dsimp only; omega⟩
      · dsimp only; rw [upto_succ, List.filter_append, h2]; simp [c']
      · dsimp only; rw [b1, bytes_zeros', h4, upto_succ]; simp [c']
    · rename_i c
      have c' : k + 1 ≠ me.val := fun h => c (by scalar_tac)
      step as ⟨i3, h3'⟩
      apply spec_bind (vidx v1 i3 (by omega))
      intro a1 ha1
      have ea : a1 = a := by rw [ha1, hv1, get_last _ _ (by omega)]
      apply spec_bind (U.runs.kemKey a1)
      rintro key ⟨hk1, hk2⟩
      rw [ea, ha] at hk1
      apply spec_bind (label_key_spec U.runs U.wide _)
      intro a2 ha2
      apply spec_bind (aext 64 ds _ (by omega))
      rintro d1 ⟨b1, l1⟩
      apply spec_bind (dext reply _ (by omega))
      rintro r1 ⟨b2, l2⟩
      refine (spec_ok _).2 ⟨_, rfl, k1, ?_, by dsimp only; omega, ?_,
        by dsimp only; omega⟩
      · dsimp only; rw [b2, hk1, h2, upto_succ]; simp [List.filter_append, c']
      · dsimp only; rw [b1, ha2, deref_val, hk1, h4, upto_succ]; simp [c']
  · rintro it it' s e' h
    unfold party.Greeted.join_loop.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem join_spec [X : Ext] (U : On X O grp g) (seed : A64) (lasting : A32) (req : Slice U8) (x : party.Greeted)
    (sh : shape.Shape) (hx : Own g x.group (GreetedGood g x)) : x.join grp sh req seed lasting ⦃ r =>
      Gives id (fun y => (joinedOf y.1, bytes y.2.1.val, bytes y.2.2.val)) (fun y => (joinedOf y.1).Ok g) r
        ((greetedOf x).join O g (shapeOf sh) (bytes req.val) (bytes seed.val) (bytes lasting.val)) ⦄ := by
  have s2 := U.group.setting.ok.2
  have hn := U.group.setting.n
  have big := usize_big
  generalize hS : Greeted.join O g _ _ _ _ _ = S
  unfold Greeted.join at hS
  dsimp only [greetedOf] at hS
  unfold party.Greeted.join
  apply spec_bind (shape_fits_spec U.wide U.group sh)
  rintro _ rfl
  simp only [U.fit, true_and]
  by_cases hf : (shapeOf sh).Fits g
  swap
  · simp only [if_neg hf, branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 (yes hS (Or.inl hf))
  simp only [if_pos hf, branch_ok, bind_tc_ok, lift, znew]
  step as ⟨i2, hi2⟩
  split
  · exact (spec_ok _).2 (yes hS (Or.inr (by rw [bytes_length]; scalar_tac)))
  have hl : req.val.length = 64 * g.s.n := by scalar_tac
  replace hS := no hS (by simp [hl, hf])
  apply spec_bind (mark_spec U.group)
  intro a ha
  simp only [group_ne _ a ha, bind_tc_ok, decide_eq_true_eq]
  split
  · exact (spec_ok _).2 (yes hS (Or.inl ‹_›))
  rename_i c0
  obtain ⟨hm, m3⟩ := hx (not_not.1 c0)
  obtain ⟨m1, m2⟩ := mem_parties.1 hm
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  apply spec_bind (srange req i4 i5 64 (by omega) (by omega))
  rintro s2 ⟨hs2, -⟩
  apply spec_bind (same_bytes U.runs s2 _)
  intro b4 hb4
  rw [hs2, bytes_cut, to_slice_val, hi4, hi3] at hb4
  split
  swap
  · exact (spec_ok _).2 (yes hS (Or.inr fun e => ‹¬ _› (hb4.2 e)))
  replace hS := no hS (not_or.2 ⟨c0, not_not.2 (hb4.1 ‹_›)⟩)
  have hnote : sh.note.val.length ≤ 255 := by simpa [shapeOf] using hf.2.2.1
  apply spec_bind (shape_encode_spec U.wide sh (by unfold Short; omega))
  rintro v ⟨hv, lv⟩
  apply spec_bind (label_session_spec U.runs U.wide _ _ _ (by unfold Short; omega) (by unfold Short; rw [deref_val]; omega))
  intro sid hsid
  replace hsid := hsid (shapeOf sh) (by rw [deref_val, hv])
  step as ⟨i6, hi6⟩
  apply spec_bind (join_loop_spec U x.me i6 seed sid lasting _ rfl (by omega) m2 _ fun _ => rfl)
  rintro ⟨z, reply, ds⟩ ⟨h1, h2, h3, h4, h5⟩
  rw [← hsid] at hS
  have hek : ∀ i ∈ g.s.parties, (g.s.parties.map fun i => bytesG O "freshet/kem" (bytes seed.val ++ bytes lasting.val ++
      bytes sid.val ++ le 1 x.me.val ++ le 1 i) 64)[i - 1]! = bytesG O "freshet/kem"
      (bytes seed.val ++ bytes lasting.val ++ bytes sid.val ++ le 1 x.me.val ++ le 1 i) 64 :=
    fun i hi => upto_get _ (mem_upto.1 hi).1 (mem_upto.1 hi).2
  rw [List.flatMap_congr fun i hi => by rw [← hek i (List.mem_of_mem_filter hi)]] at h2
  rw [List.flatMap_congr fun i hi => by rw [← hek i hi]] at h4
  apply spec_bind (join_body_spec U.runs U.wide sid _ _ (by unfold Short; rw [deref_val]; omega))
  rintro body ⟨hb, -⟩
  rw [deref_val, h4] at hb
  apply spec_bind (shape_clone_spec sh)
  rintro _ rfl
  apply spec_bind (to_vec_spec _)
  intro v2 hv2
  refine (spec_ok _).2 ⟨?_, ⟨hm, hf⟩, by simp [joinedOf, hv2, hl], by simp [joinedOf, m3],
    by simpa [joinedOf, Setting.parties] using congrArg List.length h1, by simp [joinedOf, h5]⟩
  rw [← hS]
  simp only [joinedOf, sessionOf, h1, h2, h4, hv2, hb]
  rfl

end Refine.Freshet.Prepare.Dealings
