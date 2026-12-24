import Refine.GraupelReshare.Proof.Add
/-! # Round 3: an old signer deals -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
namespace Deal
/-- The nodes 0, 1, … of the dealt polynomial. -/
def node (o : Option Party) : ℕ := o.elim 0 (·.val + 1)
theorem node_inj : Function.Injective node := by
  rintro (_ | a) (_ | b) h <;> simp only [node, Option.elim] at h
  exacts [rfl, by omega, by omega, congrArg some (Fin.ext (by omega))]
theorem node_image {T : ℕ} (h1 : 1 ≤ T) (h : T ≤ 128) : (insertNone (Reshare.low T)).image node = range T := by
  ext k
  simp only [mem_image, mem_range, mem_insertNone, Reshare.low, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_ | a, ha, rfl⟩
    exacts [h1, ha a rfl]
  · intro hk
    rcases k with _ | k
    · exact ⟨none, by simp, rfl⟩
    · exact ⟨some ⟨k, by omega⟩, by rintro a ⟨⟩; exact hk, rfl⟩
/-- The vector at node j. -/
def atNode (v : Point) (s : Party → Point) (j : ℕ) : ℕ → ZQ := flat (if j = 0 then v else s (.ofNat 128 (j - 1)))
theorem flat_through {T : ℕ} (h1 : 1 ≤ T) (h : T ≤ 128) (v : Point) (s : Party → Point) (i : Party) (k : ℕ) :
    flat (through T v s i) k = ∑ j ∈ range T, basis (fun n : ℕ => (n : ZQ)) (range T) (i.val + 1 : ℕ) j * atNode v s j k := by
  rw [← flatAt_apply, through, map_sum, ← node_image h1 h, sum_image node_inj.injOn]
  refine sum_congr rfl fun o _ => ?_
  rw [map_smul, smul_eq_mul, flatAt_apply, basis, basis, ← image_erase node_inj, prod_image node_inj.injOn]
  have e (u : Option Party) : (u.elim 0 point : ZQ) = (node u : ℕ) := by cases u <;> simp [node, point]
  simp only [e, point]
  cases o <;> simp [atNode, node]
/-- The parties whose points travel under pads. -/
def farSet (T N : ℕ) : Finset Party := {i | T ≤ i.val + 1 ∧ i.val < N}
theorem card_far {T N : ℕ} (h1 : 1 ≤ T) (h2 : T ≤ N + 1) (h : N ≤ 128) : #(farSet T N) = N + 1 - T := by
  have : farSet T N = ({i : Party | i.val < N} : Finset Party) \ ({i : Party | i.val < T - 1} : Finset Party) := by
    ext i; simp [farSet]; omega
  rw [this, card_sdiff_of_subset (fun i => by simp; omega), card_below _ h, card_below _ (by omega)]; omega
theorem place_far {T N : ℕ} (h1 : 1 ≤ T) {j : Party} (hj : j ∈ farSet T N) : place (farSet T N) j = j.val + 1 - T := by
  have hj' : T ≤ j.val + 1 ∧ j.val < N := by simpa [farSet] using hj
  rw [← card_far h1 hj'.1 j.2.le]
  exact congrArg card (by ext i; simp only [farSet, mem_filter, mem_univ, true_and, Fin.lt_def]; omega)

variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) (x : graupel_reshare.Run) (o : Role C.L)
theorem keyed_new (hme : o.me.val < 128) {i : Party} (hi : i.val < C.L.n o.q.new) : o.q.Keyed o.me (newNo i) :=
  ⟨fun e => by have := congrArg Fin.val e; rw [new_val] at this; omega, .inl ⟨by rw [new_val]; omega, by rwa [new_party]⟩⟩
theorem deal0_spec (rid : Digest) (old t : Usize) (ret : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U32))) (z) (v : Point)
    (s : Party → Point) (hx : C.Joined c g r x o rid) (hme : o.me.val < 128) (ho : old.val = #o.q.signers)
    (ht : t.val = C.L.t o.q.new) (hret : ret.val = [z]) (hz : Limbs 15400 z.val.val (flat v))
    (hs : ∀ i : Party, i.val + 1 < t.val → s i = stream C g r o rid (newNo i) false) :
    @graupel_reshare.OldJoined.deal_loop0 C.X ⟨1#usize, t⟩ x.task.id x.task.old x.task.new.threshold x.task.new.order
      x.task.new.keys x.task.signers x.place x.numbers x.lasting x.fresh x.keys x.id old ret ⦃ out => out.val.length = t.val ∧
      ∀ j, ∀ h : j < out.val.length, Limbs 15400 out.val[j].val.val (atNode v s j) ⦄ := by
  obtain ⟨s1, s2, s3⟩ := C.sizes o.q.new
  have := usize_big
  have := card_le o.q.signers
  unfold graupel_reshare.OldJoined.deal_loop0
  refine index_loop _ (fun n (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U32))) => 1 ≤ n ∧ out.val.length = n ∧
    ∀ j, ∀ h : j < out.val.length, Limbs 15400 out.val[j].val.val (atNode v s j)) _ _ _ _ (by simp; omega)
    ⟨le_rfl, by simp [hret], fun j h => ?_⟩ ?_ ?_
  · obtain rfl : j = 0 := by simpa [hret] using h
    simpa [hret, atNode] using hz
  · rintro k it it' out hk en ⟨k1, ol, hout⟩
    unfold graupel_reshare.OldJoined.deal_loop0.body
    simp only [en, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hi : (Fin.ofNat 128 (k.val - 1) : Party).val = k.val - 1 := Nat.mod_eq_of_lt (by omega)
    refine spec_bind (stream_spec C c g r x o b _ (newNo (.ofNat 128 (k.val - 1))) rid false hx (keyed_new C o hme (by omega))
      (by rw [place_new (by omega)]; omega) (by decide)) fun y hy => ?_
    step as ⟨out', ho'⟩
    refine ⟨_, rfl, by omega, by simp [ho', ol], fun j hj => ?_⟩
    simp only [ho'] at hj ⊢
    by_cases e : j < out.val.length
    · rw [List.getElem_append_left e]; exact hout j e
    · obtain rfl : j = k.val := by simp at hj; omega
      rw [List.getElem_append_right (by omega), atNode, if_neg (by omega), hs _ (by omega)]
      simpa [ol] using hy
  · rintro it it' out en ⟨-, h⟩
    unfold graupel_reshare.OldJoined.deal_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem deal1_spec (rid : Digest) (old t e : Usize) (values : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U32)))
    (m₀ : alloc.vec.Vec U8) (v : Point) (s : Party → Point) (p : ByParty Point) (hx : C.Joined c g r x o rid) (hme : o.me.val < 128)
    (ho : old.val = #o.q.signers) (ht : t.val = C.L.t o.q.new) (he : e.val = C.L.n o.q.new + 1) (h0 : m₀.val.length ≤ 32 * 128)
    (hl : values.val.length = t.val) (hv : ∀ j, ∀ h : j < values.val.length, Limbs 15400 values.val[j].val.val (atNode v s j))
    (hp : ∀ i, p i = if i ∈ farSet t.val (C.L.n o.q.new) then
      some (through t.val v s i + stream C g r o rid (newNo i) true) else none) :
    @graupel_reshare.OldJoined.deal_loop1 C.X ⟨t, e⟩ x.task.id x.task.old x.task.new.threshold x.task.new.order
      x.task.new.keys x.task.signers x.place x.numbers x.lasting x.fresh x.keys x.id C.loaded.ring old values m₀ ⦃ out =>
      bytes out.val = bytes m₀.val ++ pointsBytes p ⦄ := by
  obtain ⟨s1, s2, s3⟩ := C.sizes o.q.new
  have := usize_big
  have := card_le o.q.signers
  have hon : On (· ∈ farSet t.val (C.L.n o.q.new)) p := fun i => by rw [hp i]; split_ifs with h <;> simp [h]
  unfold graupel_reshare.OldJoined.deal_loop1
  refine index_loop _ (fun n (out : alloc.vec.Vec U8) => t.val ≤ n ∧
    bytes out.val = bytes m₀.val ++ ((entries p).take (n - t.val)).flatMap fun y => limbBytes 15400 (flat y)) _ _ _ _ (by omega)
    ⟨le_rfl, by simp⟩ ?_ ?_
  · rintro k it it' out hk en ⟨k1, hout⟩
    have ol : out.val.length ≤ 32 * 128 + 323400 * 128 := by
      rw [← bytes_length, hout, List.length_append, bytes_length, Prepared.flat_length _ _ 323400 fun p _ => limbBytes_length _ _,
        List.length_take]; omega
    let i : Party := ⟨k.val - 1, by omega⟩
    have hi : i.val = k.val - 1 := rfl
    have hif : i ∈ farSet t.val (C.L.n o.q.new) := by simp only [farSet, mem_filter, mem_univ, true_and]; omega
    unfold graupel_reshare.OldJoined.deal_loop1.body
    simp only [en, bind_tc_ok, lift, Residues.zz_mut, Residues.zz_get, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    have hu : (UScalar.cast .U8 k).val = i.val + 1 := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]; omega
    refine spec_bind (value_at_spec C.loaded.ring C.ring values.deref (UScalar.cast .U8 k) (atNode v s) 15400
      (by rw [dv]; omega) (by rw [dv]; omega) (by omega) (by simpa only [dv] using hv)) fun y hy => ?_
    rw [dv, hl, hu] at hy
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine spec_bind (stream_spec C c g r x o b _ (newNo i) rid true hx (keyed_new C o hme (by omega))
      (by rw [place_new (by omega)]; omega) (by decide)) fun z hz => ?_
    refine spec_bind (Ring.add_limbs C.ring y.val.slice z.val.deref 15400 _ _ hy (dl hz)) fun w hw => ?_
    refine spec_bind (write_spec _ 15400 _ (dl (by simpa using hw)) (by norm_num)) fun u hu' => ?_
    have ul : u.val.val.length = 323400 := by rw [← bytes_length, hu', limbBytes_length]
    refine spec_bind (extend_spec out u.val.deref (by rw [dv]; omega)) fun out' ho' => ?_
    refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    have hent := entries_place hon hif
    rw [place_far (by omega) hif, hp i, if_pos hif, show i.val + 1 - t.val = k.val - t.val by omega] at hent
    rw [ho', bytes_append, hout, dv, hu', show k.val + 1 - t.val = k.val - t.val + 1 by omega, List.take_add_one, hent,
      List.flatMap_append, Option.toList_some, List.flatMap_singleton, List.append_assoc]
    refine congrArg _ (congrArg _ (limbBytes_congr fun n _ => ?_))
    rw [← flatAt_apply _ (_ + _), map_add, flatAt_apply, flatAt_apply, flat_through (by omega) (by omega), Nat.cast_succ]
  · rintro it it' out en ⟨-, h⟩
    unfold graupel_reshare.OldJoined.deal_loop1.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h, pointsBytes, List.take_of_length_le (by rw [entries_length hon, card_far (by omega) (by omega) s3]; omega)]
/-- What an old signer deals at 0, and the streams of the low parties. -/
def dealtAt (rid : Digest) : Point := (lagrange o.q.signers o.me.party • c.held.elim 0 (·.secrets.share),
  fun l => blind (C.F.prf (C.coin c g o.me) (.draw o.me o.fresh .blinds rid) l))
def streams (rid : Digest) (i : Party) : Point := (if i.val < C.L.n o.q.new then
  some (stream C g r o rid (newNo i) (decide (i ∉ Reshare.low (C.L.t o.q.new)))) else none).getD 0
/-- The model's round 3. -/
theorem advance_joined {rid : Digest} (hrun : c.runs r = .joined o rid) (hme : o.me.val < 128) (t : Number → Option Key)
    (ht : On (fun k => (o.q.Old k ∨ o.q.New k) ∧ k ≠ o.me) t) : (C.run c g (advance c r (.tags t))).1.1 =
      if ∀ k, (o.q.Old k ∨ o.q.New k) ∧ k ≠ o.me → t k = some (C.tagOf g r o rid .joined rid k k) then
        .points (fun i => if i ∈ farSet (C.L.t o.q.new) (C.L.n o.q.new) then some (through (C.L.t o.q.new) (dealtAt C c g o rid)
          (streams C g r o rid) i + stream C g r o rid (newNo i) true) else none)
          fun k => if o.q.New k ∧ k ≠ o.me then some (C.tagOf g r o rid .dealt rid k o.me) else none
      else .dropped := by
  simp only [advance, hrun, if_neg (not_le.2 hme), run_bind, run_heard C c g 0 r o _ rid .joined rid t ht]
  split_ifs
  · simp only [run_bind, run_keys]
    erw [run_whenever C c g 0 _ _ (fun i => stream C g r o rid (newNo i) (decide (i ∉ Reshare.low (C.L.t o.q.new))))
      fun _ _ => by rw [run_keys]; rfl]
    simp only [run_map]
    erw [run_tags]
    refine congrArg (Reply.points · _) (funext fun i => ?_)
    have e : i ∈ farSet (C.L.t o.q.new) (C.L.n o.q.new) ↔ i ∉ Reshare.low (C.L.t o.q.new) ∧ i.val < C.L.n o.q.new := by
      simp [farSet, Reshare.low]
    by_cases a : i ∈ Reshare.low (C.L.t o.q.new) <;> by_cases b : i.val < C.L.n o.q.new <;>
      simp only [e, a, b, not_true, not_false_iff, true_and, false_and, and_false, if_true, if_false, Option.map_some,
        Option.map_none, decide_true]
    erw [run_keys]
    unfold dealtAt streams Setting.coin
    simp only [Reshare.Ring.answer]
    congr!
  · simp only [run_pure]
theorem after_joined {rid : Digest} (hrun : c.runs r = .joined o rid) (hme : o.me.val < 128) (t : Number → Option Key)
    (ht : On (fun k => (o.q.Old k ∨ o.q.New k) ∧ k ≠ o.me) t) :
    (C.run c g (advance c r (.tags t))).1.2 = c.put r .idle ∧ (C.run c g (advance c r (.tags t))).2 = g := by
  simp only [advance, hrun, if_neg (not_le.2 hme), run_bind, run_heard C c g 0 r o _ rid .joined rid t ht]
  split_ifs
  · simp only [run_bind, run_keys]
    erw [run_whenever C c g 0 _ _ (fun i => stream C g r o rid (newNo i) (decide (i ∉ Reshare.low (C.L.t o.q.new))))
      fun _ _ => by rw [run_keys]; rfl]
    simp only [run_map]
    erw [run_tags]
    exact ⟨trivial, rfl⟩
  · exact ⟨rfl, rfl⟩
end Deal
open Deal
theorem hands_reply' (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) : ∀ st (x : Slice U8), C.OldJoined c g r st →
    C.Advances c g r (@graupel_reshare.OldJoined.deal C.X st C.loaded.ring x)
      (fun m => (∃ t, m = .tags t) ∧ C.Encodes c r (bytes x.val) m) (·.val) (fun _ _ _ => True) fun _ => .BadTag := by
  rintro st x ⟨o, rid, hrun, hj, hme, hshare⟩
  obtain ⟨s1, s2, s3⟩ := C.sizes o.q.new
  have := usize_big
  have hmem := hj.1.2.2.2.2.1
  have hmeq : o.me = oldNo o.me.party := by
    rcases number_cases o.me with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [ha, old_party]
    · rw [ha, new_val] at hme; omega
  have hsig : o.me.party ∈ o.q.signers := old_mem.1 (hmeq ▸ hmem)
  have hsl : st.run.task.signers.val.length = #o.q.signers := by rw [← bytes_length, hj.1.2.2.1, numbers_length]
  have hpl : st.run.place.val = place o.q.signers o.me.party := by
    rw [hj.1.2.2.2.2.2.2.1, ← place_old hsig, ← hmeq]
  have hT : st.run.task.new.threshold.val = C.L.t o.q.new := hj.1.2.1.1
  have hN : st.run.task.new.keys.val.length = C.L.n o.q.new := by
    have := congrArg List.length hj.1.2.1.2.2; rwa [List.length_map, List.length_map, List.length_range] at this
  have hnum : st.run.numbers.len.val = #(members o.q) := by
    rw [vec_len_val, ← nats_length, hj.1.2.2.2.2.2.2.2.1, List.length_map, length_sort]
  have hrole : C.role c r = some o := by simp [Setting.role, hrun]
  have shape (k : Number) : ((o.q.New k ∨ o.q.Old k ∧ o.me.val < 128) ∧ k ≠ o.me) ↔ k ∈ members o.q ∧ k ≠ o.me := by
    rw [mem_members]; exact and_congr_left' ⟨fun a => a.symm.imp_left And.left, fun a => a.symm.imp_right (⟨·, hme⟩)⟩
  have first : @graupel_reshare.tags_hold C.X st.run x (Array.make 6#usize [106#u8, 111#u8, 105#u8, 110#u8, 101#u8,
      100#u8]).to_slice st.run.id st.run.numbers.len ⦃ out => Verdict C g r o (members o.q) rid .joined rid x.val out ⦄ := by
    have := tags_hold_spec C c g r st.run o x (Array.make 6#usize [106#u8, 111#u8, 105#u8, 110#u8, 101#u8,
      100#u8]).to_slice st.run.id _ rid .joined hj (by decide) hnum
    rwa [hj.2.1] at this
  refine ⟨?_, fun hno => ?_⟩
  · rintro m ⟨⟨t, rfl⟩, o', ho', hon, hx⟩
    rw [hrole, Option.mem_some_iff] at ho'; subst ho'
    have hon' : On (fun k => k ∈ members o.q ∧ k ≠ o.me) t := fun k => (hon k).trans (shape k)
    intro y
    have hy := advance_joined C c g r o hrun hme t fun k => (hon' k).trans (and_congr_left' mem_members)
    rw [show y.1.1 = _ from hy]
    clear_value y
    unfold graupel_reshare.OldJoined.deal
    simp only [lift, bind_tc_ok]
    refine spec_bind first fun v hv => ?_
    have hv' := hv.2 t hon' hx
    by_cases hc : ∀ k, (o.q.Old k ∨ o.q.New k) ∧ k ≠ o.me → t k = some (C.tagOf g r o rid .joined rid k k)
    swap
    · rw [if_neg fun a => hc fun k b => a k ⟨mem_members.2 b.1, b.2⟩] at hv'
      rw [if_neg hc]; simp [hv']
    rw [if_pos fun k a => hc k ⟨mem_members.1 a.1, a.2⟩] at hv'
    rw [if_pos hc]
    simp only [hv', Coord.branch_ok, bind_tc_ok, Residues.zz_get, Residues.zz_new, Residues.zz_mut, alloc.vec.Vec.deref_mut,
      Std.uncurry_apply_pair]
    clear first hy hv hv' shape hon hon' hx hc y hnum
    have hlt := place_lt hsig
    step as ⟨v1, hv1⟩
    have hv1' : Limbs 15360 v1.slice.val (coefficient (c.held.elim 0 (·.secrets.share))) := by
      have : v1.slice.val = st.share.val.val := by simpa [alloc.vec.Vec.deref] using (congrArg (·.val) hv1).symm
      rw [this]; exact hshare
    step as ⟨a, ha⟩
    have ha' : Names a o.me.party := by
      have := numbers_place hsig
      rw [← hj.1.2.2.1, ← hpl] at this
      rw [ha]; simpa [bytes, hsl, hpl, hlt] using this
    refine spec_bind (lagrange_spec st.run.task.signers.deref a _ _ (by rw [dv]; exact hj.1.2.2.1) ha' hsig) fun κ hκ => ?_
    refine spec_bind (Ring.scale_spec C.ring v1.slice κ 15360 _ _ hv1' hκ)
      fun w hw => ?_
    refine spec_bind (blinds_spec C c g r st.run o rid hj) fun b hb => ?_
    refine spec_bind (in_a_row_spec _ b.val.deref 15360 40 _ _ (dl (by simpa using hw)) (dl hb) (by norm_num)) fun z hz => ?_
    have hz' : Limbs 15400 z.val.val (flat (dealtAt C c g o rid)) := limbs_congr (n := 15400) hz fun k _ => by
      simp only [flat, dealtAt, coefficient, map_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> first | rfl | exact mul_zero _
    have htv : (UScalar.cast .Usize st.run.task.new.threshold).val = C.L.t o.q.new := by rw [← hT]; simp
    refine spec_bind (deal0_spec C c g r st.run o rid _ _ _ z _ (streams C g r o rid) hj hme (by rw [vec_len_val, hsl]) htv
      (by simp [alloc.slice.Slice.into_vec]) hz' fun i hi => ?_) fun vals ⟨vl, hvals⟩ => ?_
    · have : i ∈ Reshare.low (C.L.t o.q.new) := by simp only [Reshare.low, mem_filter, mem_univ, true_and]; omega
      simp only [streams, this, if_pos (show i.val < C.L.n o.q.new by omega), Option.getD_some, not_true, decide_false]
    have hnl : st.run.task.new.keys.len.val = C.L.n o.q.new := by rw [vec_len_val, hN]
    rw [tag_eq]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with point_val as ⟨n, hn⟩
    step with length_any n (by omega) as ⟨len, hlen⟩
    have : i3.val * len.val ≤ 129 * 323400 := Nat.mul_le_mul (by omega) (by omega)
    refine spec_bind (Usize.mul_spec (by omega)) fun i6 h6 => ?_
    have h6' : i6.val ≤ 129 * 323400 := by rw [show i6.val = i3.val * len.val from h6]; exact this
    refine spec_bind (Usize.add_spec (by omega)) fun i7 _ => ?_
    refine spec_bind (Dealt.dealt_tags_spec C c g r st.run o rid hj hme) fun tags ⟨tl, htags⟩ => ?_
    have w0 : (alloc.vec.Vec.with_capacity U8 i7).val = [] := rfl
    refine spec_bind (extend_spec _ tags.deref (by rw [w0, dv, tl]; simp only [List.length_nil]; omega)) fun m₁ hm₁ => ?_
    rw [w0, List.nil_append, dv] at hm₁
    refine spec_bind (Usize.add_spec (by simp only [hnl]; show _ + 1 ≤ _; omega)) fun e he => ?_
    have he' : e.val = C.L.n o.q.new + 1 := by rw [← hnl]; simpa using he
    refine spec_bind (deal1_spec C c g r st.run o rid st.run.task.signers.len _ e vals m₁
      (dealtAt C c g o rid) (streams C g r o rid) _ hj hme (by rw [vec_len_val, hsl]) htv he' (by rw [hm₁]; omega) vl hvals
      fun i => by rw [htv]) fun out hout => ?_
    rw [hm₁, htags] at hout
    exact (spec_ok _).2 (congrArg some hout.symm)
  · unfold graupel_reshare.OldJoined.deal
    simp only [lift, bind_tc_ok]
    refine spec_bind first fun v hv => ?_
    rw [hv.1 fun hl => ?_]; · simp
    obtain ⟨l, l1, l2⟩ := exists_row (m := 32) (bytes x.val) (#(members o.q) - 1) (by rw [bytes_length, hl])
    obtain ⟨t, t1, t2⟩ := exists_entries ((members o.q).erase o.me) l (by rw [card_erase_of_mem hmem, l1])
    exact hno _ ⟨⟨t, rfl⟩, o, hrole, fun k => (t1 k).trans ((mem_erase.trans and_comm).trans (shape k).symm), by rw [t2, l2]⟩
theorem hands' (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) : C.Hands c g r := fun st x hst => by
  obtain ⟨h1, h2⟩ := hands_reply' C c g r st x hst
  refine ⟨fun m hm => ?_, h2⟩
  have h3 := h1 m hm
  obtain ⟨o, rid, hrun, -, hme, -⟩ := hst
  obtain ⟨⟨t, rfl⟩, o', ho', hon, -⟩ := hm
  obtain rfl : o = o' := by rw [Setting.role, hrun] at ho'; exact Option.some.inj ho'
  intro y
  refine spec_mono h3 fun out hz => ?_
  rcases out with z | k
  exacts [⟨hz.1, after_joined C c g r o hrun hme t fun k => (hon k).trans (by simp [hme, or_comm])⟩, hz]
end Refine.GraupelReshare
