import Refine.Freshet.Proof.Table.Terms
/-! # members.rs: signed bodies and lists of signatures -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (bytes_get bytes_cut cut_length cut_get sidx vidx srange vrange sfrom sto vext aext dext vpush slice_eq_cut
  nats_get sget vget alen)
open Refine.Nilas (branch_ok branch_err residual_eq)

theorem entry_at {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ y => y = v.val[i.val]! ⦄ := by
  step as ⟨y, hy⟩
  rw [hy, getElem!_pos v.val i.val h]
@[step] theorem message_spec (hw : Wide) (m : members.Members) (i : Usize) (body : Slice U8) (h : body.val.length < 2 ^ 61 + 256) :
    m.message i body ⦃ r => bytes r.val = (membersOf m).message i.val (bytes body.val) ⦄ := by
  have w := max_eq hw
  unfold members.Members.message
  simp only [lift, bind_tc_ok]
  step as ⟨o, ho⟩
  have lo : o.val.length = 61 := by rw [ho]; exact alen m.frame
  step with put_array as ⟨o1, ho1, lo1⟩
  step with vext as ⟨o2, ho2, lo2⟩
  have e : (core.num.U32.wrapping_sub (UScalar.cast .U32 i) 1#u32).val = (i.val + 2 ^ 32 - 1) % 256 ^ 4 := by
    have h1 : (UScalar.cast .U32 i).val = i.val % 2 ^ 32 := UScalar.cast_val_eq .U32 i
    have h2 : UScalar.size .U32 = 2 ^ 32 := Rust.Scalar.size_eq
    have h3 : (1#u32).val = 1 := rfl
    rw [core.num.U32.wrapping_sub_val_eq, h1, h2, h3]
    omega
  rw [ho2, ho1, u32_to_be, e, be_mod, ho, to_slice_val]
  rfl
@[step] theorem member_verify_spec [X : Ext] (hX : Runs X O) (hw : Wide) (m : members.Members) (i : Usize) (body σ : Slice U8)
    (h : body.val.length < 2 ^ 61 + 256) : m.verify i body σ ⦃ b => b = true ↔ (membersOf m).Signed O i.val (bytes body.val) (bytes σ.val) ⦄ := by
  have hl : m.keys.val.length ≤ Usize.max := m.keys.property
  unfold members.Members.verify Members.Signed
  rw [pk_len, show (membersOf m).keys = bytes m.keys.val from rfl, bytes_length]
  split
  · exact (spec_ok _).2 ⟨by simp, fun c => by scalar_tac⟩
  step as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 ⟨by simp, fun c => by scalar_tac⟩
  have l1 : 1 ≤ i.val := by scalar_tac
  have l2 : i.val ≤ m.keys.val.length / 1952 := by scalar_tac
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step with vrange m.keys i4 i5 1952 as ⟨k, hk, lk⟩
  simp only [lift, bind_tc_ok]
  step with message_spec hw m i body h as ⟨v, hv⟩
  refine spec_mono (Refine.RangeKeys.verify_spec hX.range _ k _ v.deref σ (by simp)) fun r hr => ?_
  rw [hr, deref_val, hv, hk, bytes_cut, hi4, hi3]
  simp only [l1, l2, true_and]
  rfl

/-! ## Lists -/

theorem marked_pairwise (s : Setting) (list : Bytes) : (marked s list).Pairwise (· < ·) :=
  (List.pairwise_lt_range.filter _).map _ fun _ _ => Nat.succ_lt_succ
/-- The signers of a list rise, and the list has its length. -/
theorem signers_some {c : ℕ} {list : Bytes} {who : List ℕ} (h : signers s c list = some who) :
    s.Rising who ∧ who.length = c ∧ c ≤ s.n ∧ list.length = s.listLen c := by
  unfold signers at h
  split at h
  · obtain rfl := Option.some.inj h
    obtain ⟨a1, a2, -, -, a3, a4⟩ := ‹_ ∧ _›
    refine ⟨⟨marked_pairwise s list, fun p hp => ⟨?_, a4 p hp⟩⟩, a3, a1, a2⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    omega
  · cases h
theorem all_le_last {l : List ℕ} (h : l.Pairwise (· < ·)) {n : ℕ} (hn : l[l.length - 1]! ≤ n) : ∀ i ∈ l, i ≤ n := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
  rw [getElem!_pos l _ (by omega)] at hn
  rcases Nat.lt_or_ge j (l.length - 1) with c | c
  · exact (List.pairwise_iff_getElem.1 h _ _ hj (by omega) c).le.trans hn
  · simpa only [show j = l.length - 1 by omega] using hn
theorem marked_spec (list : Slice U8) (n : Usize) (h : 2 + (n.val + 7) / 8 ≤ list.val.length) :
    members.signers_loop ⟨0#usize, n⟩ list (alloc.vec.Vec.new Usize) ⦃ r => nats r.val =
      ((List.range n.val).filter fun i => (bytes list.val)[2 + i / 8]!.val.testBit (i % 8)).map (· + 1) ⦄ := by
  have hl : list.val.length ≤ Usize.max := list.property
  unfold members.signers_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec Usize) => nats y.val =
    ((List.range k).filter fun i => (bytes list.val)[2 + i / 8]!.val.testBit (i % 8)).map (· + 1)) _ 0#usize n _ (by simp)
    (by simp [nats]) ?_ ?_
  · intro i it it' who hi e h1
    have lw : who.val.length ≤ i.val := by
      have := congrArg List.length h1
      rw [nats_length, List.length_map] at this
      exact this ▸ (List.length_filter_le _ _).trans (by simp)
    unfold members.signers_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with sidx as ⟨c, hc⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have bit : i6 = 1#u8 ↔ (bytes list.val)[2 + i.val / 8]!.val.testBit (i.val % 8) = true := by
      rw [bytes_get, byte_val, ← hi1, ← hi2, ← hc, ← hi4, Nat.testBit, ← hi5, UScalar.eq_equiv, hi6, UScalar.val_and]
      simp
    rw [List.range_succ, List.filter_append, List.map_append, ← h1]
    split
    · step as ⟨i7, hi7⟩
      step with vpush as ⟨o, ho, lo⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.filter_cons_of_pos (by exact bit.1 ‹_›), ho, nats_append]; simp [nats, hi7]
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by exact mt bit.2 ‹_›)]; simp⟩
  · intro it it' who e h1
    unfold members.signers_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
@[step] theorem signers_spec (h : SettingIs x s) (c : Usize) (list : Slice U8) :
    members.signers x c list ⦃ r => r.map (nats ·.val) = signers s c.val (bytes list.val) ⦄ := by
  have big := usize_big
  have hn := h.n
  have n128 := h.ok.2
  unfold members.signers signers
  rw [bytes_length, bytes_get, bytes_get, byte_val]
  split
  · exact (spec_ok _).2 (if_neg fun u => by scalar_tac).symm
  have l0 : c.val ≤ s.n := by scalar_tac
  step as ⟨i1, hi1⟩
  split
  · exact (spec_ok _).2 (if_neg fun u => by scalar_tac).symm
  have l1 : list.val.length = s.listLen c.val := by scalar_tac
  have l2 : 2 + (s.n + 7) / 8 ≤ list.val.length := by rw [l1, Setting.listLen]; omega
  step with sidx as ⟨i2, hi2⟩
  rw [← show i2 = list.val[0]! from hi2]
  split
  · exact (spec_ok _).2 (if_neg fun u => by have := congrArg Fin.val u.2.2.1; simp at this; scalar_tac).symm
  have l3 : byte i2 = 0 := Fin.ext (by simp; scalar_tac)
  step with sidx as ⟨i3, hi3⟩
  rw [← show i3 = list.val[1]! from hi3]
  step as ⟨i4, hi4⟩
  have e4 : i4.val = i3.val := by rw [hi4]; simp
  split
  · exact (spec_ok _).2 (if_neg fun u => by scalar_tac).symm
  have l4 : i3.val = s.n := by scalar_tac
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step with marked_spec as ⟨who, hwho⟩
  have ew : marked s (bytes list.val) = nats who.val := by rw [hwho, hi7, hi6, hi5, hn]; rfl
  have up := marked_pairwise s (bytes list.val)
  rw [ew] at up ⊢
  rw [nats_length]
  split
  swap
  · exact (spec_ok _).2 (if_neg fun u => by scalar_tac).symm
  have l5 : who.val.length = c.val := by scalar_tac
  split
  · have : who.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    exact (spec_ok _).2 (if_pos ⟨l0, l1, l3, l4, l5, by simp [this, nats]⟩).symm
  step as ⟨i9, hi9⟩
  step with entry_at as ⟨i10, hi10⟩
  have e10 : (nats who.val)[(nats who.val).length - 1]! = i10.val := by rw [nats_get, nats_length, hi10, hi9, l5]
  split
  · exact (spec_ok _).2 (if_pos ⟨l0, l1, l3, l4, l5, all_le_last up (by scalar_tac)⟩).symm
  · refine (spec_ok _).2 (if_neg fun u => ?_).symm
    have := u.2.2.2.2.2 i10.val (by
      rw [← e10, getElem!_pos _ _ (by simp; scalar_tac)]; exact List.getElem_mem _)
    scalar_tac
@[step] theorem signature_spec (h : SettingIs x s) (list : Slice U8) (j : Usize) (hj : j.val < s.n)
    (hl : s.listLen (j.val + 1) ≤ list.val.length) :
    members.signature x list j ⦃ r => bytes r.val = signature s (bytes list.val) j.val ⦄ := by
  have hb : list.val.length ≤ Usize.max := list.property
  have e : s.listLen (j.val + 1) = s.listLen j.val + 3309 := by unfold Setting.listLen; omega
  unfold members.signature
  rw [show nilas.suite.SIG_LEN = 3309#usize by unfold nilas.suite.SIG_LEN; rfl]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with part list i i2 3309 as ⟨r, hr, lr⟩
  rw [hr, bytes_cut, hi]
  rfl
theorem eq_decide {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) : b = decide p := by cases b <;> simp_all
theorem fit_of {frame keys : Bytes} {m : Members} (h : newMembers O s frame keys = .ok m) : m.Fit s := by
  rw [newMembers] at h
  split_ifs at h with c
  cases h
  exact not_not.1 c
theorem fit_spec (h : SettingIs x s) (m : members.Members) : m.fit x ⦃ b => b = true ↔ (membersOf m).Fit s ⦄ := by
  have := h.ok.2
  have := h.n
  have := usize_big
  unfold members.Members.fit Members.Fit membersOf
  rw [pk_len]
  step as ⟨i, hi⟩
  rw [bytes_length, decide_eq_true_eq]
  exact ⟨fun c => by scalar_tac, fun c => by scalar_tac⟩
theorem fit_eq (h : SettingIs x s) (m : members.Members) : m.fit x = ok (decide ((membersOf m).Fit s)) := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (fit_spec h m)
  rw [e, eq_decide hb]
@[step] theorem member_check_spec [X : Ext] (U : Under X O x s) (m : members.Members) (body : Slice U8) (c : Usize) (list : Slice U8)
    (h : body.val.length < 2 ^ 61 + 256) : m.check x body c list ⦃ b =>
      b = true ↔ (membersOf m).Fit s ∧ (membersOf m).Check O s (bytes body.val) c.val (bytes list.val) ⦄ := by
  have hs := U.setting
  unfold members.Members.check Members.Check
  rw [fit_eq hs, bind_tc_ok]
  by_cases fit : (membersOf m).Fit s
  swap
  · rw [if_neg (by simpa using fit)]; exact (spec_ok _).2 (by simp [fit])
  rw [if_pos (by simpa using fit), and_iff_right fit]
  step as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | who
  · exact (spec_ok _).2 (by simp)
  obtain ⟨-, l1, l2, l3⟩ := signers_some ho.symm
  rw [nats_length] at l1
  rw [bytes_length] at l3
  unfold members.Members.check_loop
  refine spec_mono (all_loop _ (fun j => (membersOf m).Signed O (nats who.val)[j]! (bytes body.val) (signature s (bytes list.val) j))
    0#usize c _ (by simp) ?_ ?_) fun r hr => ?_
  · intro j it it' good _ hj e
    unfold members.Members.check_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
    step with entry_at as ⟨i, hi⟩
    step with signature_spec hs list j (by omega) (by rw [l3]; unfold Setting.listLen; omega) as ⟨σ, hσ⟩
    step with member_verify_spec U.runs U.wide m i body σ h as ⟨b, hb⟩
    exact ⟨_, rfl, by rw [hb, nats_get, ← hi, hσ]; simp [*]⟩
  · intro it it' good e
    unfold members.Members.check_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [hr, ← hs.f]
    simp

theorem byte_bits : ∀ b : Fin 256, b = .ofNat 256 (∑ k ∈ Finset.range 8, if b.val.testBit k then 2 ^ k else 0) := by decide +kernel
@[step] theorem list_head_spec (h : SettingIs x s) (who : Slice Usize) (hw : nats who.val ⊆ s.parties) :
    members.head x who ⦃ r => bytes r.val = listHead s (nats who.val) ∧ r.val.length = s.listLen 0 ⦄ := by
  have big := usize_big
  have n128 := h.ok.2
  have n4 := h.ok.1
  have e0 : s.listLen 0 = 2 + (s.n + 7) / 8 := rfl
  unfold members.head members.head_loop
  step as ⟨i, hi⟩
  step with Refine.RangeKeys.vfill as ⟨o, ho⟩
  have lo : o.val.length = 2 + (s.n + 7) / 8 := by rw [ho, List.length_replicate, hi]; rfl
  step with Refine.RangeKeys.vmut' as ⟨c, back, hc, hback⟩
  step as ⟨i1, hi1⟩
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => y.val.length = 2 + (s.n + 7) / 8 ∧ y.val[0]! = 0#u8 ∧ y.val[1]! = i1 ∧
    ∀ b < (s.n + 7) / 8, ∀ u < 8, y.val[2 + b]!.val.testBit u = true ↔ 8 * b + u + 1 ∈ (nats who.val).take k) _ 0#usize who.len _
    (by simp) ⟨by simp [hback, lo], ?_, ?_, fun b hb u hu => ?_⟩ ?_ ?_
  · rw [hback, ho, getElem!_pos _ _ (by simp; omega)]; simp
  · rw [hback, ho, getElem!_pos _ _ (by simp; omega)]; simp
  · rw [hback, ho, getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (by simp; omega)]; simp
  · rintro j it it' out hj e ⟨h1, h2, h3, h4⟩
    have hj : j.val < who.val.length := by simpa using hj
    have hp : who.val[j.val]!.val ∈ s.parties := hw (by
      rw [← nats_get, getElem!_pos _ _ (by simpa using hj)]; exact List.getElem_mem _)
    rw [mem_parties] at hp
    unfold members.head_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget who rfl hj]
    rw [Refine.Nilas.nats_take_succ _ _ hj, ← getElem!_pos who.val j.val hj]
    generalize who.val[j.val]! = p at hp
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step as ⟨a5, ha5⟩
    step as ⟨a6, ha6⟩
    step as ⟨a7, ha7⟩
    step with Refine.RangeKeys.vmut' as ⟨d, back', hd, hback'⟩
    step as ⟨a9, ha9⟩
    have l7 : a7.val < out.val.length := by omega
    have get (m : ℕ) : (back' a9).val[m]! = if a7.val = m then a9 else out.val[m]! := by
      rw [hback']
      split
      · subst m; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self l7]
      · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne ‹_›]
    have e3 : a3.val = 2 ^ a2.val := by
      have : 2 ^ a2.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [ha3, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simp [U8.size, U8.numBits]; omega)]
    refine ⟨_, rfl, by simp [hback', h1], by rw [get, if_neg (by omega), h2], by rw [get, if_neg (by omega), h3], fun b hb u hu => ?_⟩
    rw [get, List.mem_append, List.mem_singleton, ← h4 b hb u hu]
    split
    · rw [ha9, UScalar.val_or, Nat.testBit_or, e3, Nat.testBit_two_pow, hd, ‹a7.val = _›, Bool.or_eq_true, decide_eq_true_iff]
      exact or_congr_right (by omega)
    · exact (or_iff_left (by omega)).symm
  · rintro it it' out e ⟨h1, h2, h3, h4⟩
    unfold members.head_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h1⟩
    rw [List.take_of_length_le (by simp)] at h4
    rw [listHead, ← h.n, ← byte_cast, ← hi1, h.n]
    refine Refine.RangeKeys.list_ext! (by simp; omega) fun m hm => ?_
    rw [bytes_get]
    rcases m with _ | _ | m
    · rw [h2]; rfl
    · rw [h3]; rfl
    · have hm : m < (s.n + 7) / 8 := by simp at hm; omega
      rw [show m + 1 + 1 = 2 + m by omega, byte_bits (byte _), getElem!_pos (_ ++ _) _ (by simp; omega),
        List.getElem_append_right (by simp)]
      simp only [List.getElem_map, List.getElem_range, List.length_append, List.length_singleton, Nat.add_sub_cancel_left, byte_val]
      exact congrArg _ (Finset.sum_congr rfl fun u hu => if_congr (h4 m hm u (by simpa using hu)) rfl rfl)

end Refine.Freshet
