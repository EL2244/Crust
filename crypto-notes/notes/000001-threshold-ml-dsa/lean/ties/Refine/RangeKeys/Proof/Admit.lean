import Refine.RangeKeys.Proof.Hello
/-! # Round 3: the test of the request, and the ciphertexts -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem ek_val : shape.EK_LEN.val = 1568 := by simp [shape.EK_LEN]
theorem byte_one (x : U8) : byte x = 1 ↔ x = 1#u8 := ⟨fun e => byte_injective e, fun e => e ▸ rfl⟩
theorem card_len_spec (h : GroupIs grp g) : keygen.card_of_join_len grp ⦃ n => n.val = cardLen g ⦄ := by
  obtain ⟨-, s2, -, -, -, -, -, s8⟩ := group_sizes h.ok
  have hn := h.n
  have he := ek_val
  have big := usize_big
  unfold keygen.card_of_join_len cardLen
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  apply spec_bind (sig_len_spec h)
  intro i2 hi2
  step as ⟨r, hr⟩
  omega
theorem cardLen_le (hg : g.Ok) : cardLen g ≤ 14387 := by
  obtain ⟨-, s2, -, -, -, -, -, s8⟩ := group_sizes hg
  unfold cardLen; omega

theorem joined_spec [X : Ext] (U : Under X O grp g) (sid : A64) (i l : Usize) (part : Slice U8) (i1 : 1 ≤ i.val)
    (i2 : i.val ≤ g.n) (l1 : 1 ≤ l.val) (l2 : l.val ≤ g.n) (hp : part.val.length = cardLen g) :
    keygen.joined grp sid i l part ⦃ b => b = true ↔ JoinedBy O g (bytes sid.val) i.val l.val (bytes part.val) ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have he := ek_val
  have big := usize_big
  have cl := small_cast8 l (by omega)
  unfold cardLen at hp
  unfold keygen.joined JoinedBy
  simp only [lift, bind_tc_ok]
  step as ⟨keys, hk⟩
  apply spec_bind (sto part keys (by omega))
  rintro s ⟨hs, ls⟩
  apply spec_bind (label_join_spec U.runs sid _ s U.wide (by omega))
  intro d hd
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  apply spec_bind (srange part b c 64 (by omega) (by omega))
  rintro s1 ⟨hs1, -⟩
  step as ⟨e, he'⟩
  apply spec_bind (srange part keys e 1568 (by omega) (by omega))
  rintro s2' ⟨hs2, -⟩
  apply spec_bind (label_key_spec U.runs s2')
  intro k hk'
  apply spec_bind (equal_spec U.runs s1 _)
  intro b1 hb1
  rw [to_slice_val, hk', hs1, hs2, bytes_cut, bytes_cut, hb, ha, hk, hn] at hb1
  split
  · apply spec_bind (list_key_spec U.group _ (by omega) (by omega))
    intro s4 hs4
    step as ⟨i7, hi7⟩
    apply spec_bind (sfrom part i7 (by omega))
    rintro s7 ⟨hs7, -⟩
    refine spec_mono (verify_spec U.runs _ s4 _ _ s7 (by rw [alen]; decide)) fun r hr => ?_
    rw [hr, U.group.set, hs4, join_label, to_slice_val, hd, cl, hs, hs7, bytes_take, bytes_drop, hi7, hk, hn, he]
    exact ⟨fun c => ⟨hb1.1 ‹_›, c⟩, fun c => c.2⟩
  · exact (spec_ok _).2 ⟨fun c => by simp at c, fun c => absurd (hb1.2 c.1) ‹_›⟩

theorem flagged_spec (h : GroupIs grp g) (req : Slice U8) :
    keygen.flagged grp req ⦃ b => b = true ↔ g.Flagged (bytes req.val) ⦄ := by
  have hn := h.n
  unfold keygen.flagged Group.Flagged
  dsimp only
  split
  · exact (spec_ok _).2 ⟨fun c => by simp at c, fun c => by have := c.1; rw [bytes_length] at this; scalar_tac⟩
  have hl : g.n ≤ req.val.length := by scalar_tac
  unfold keygen.flagged_loop
  refine spec_mono (all_loop _ (fun l => ((bytes req.val)[l]!).val ≤ 1) 0#usize grp.n true (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    unfold keygen.flagged_loop.body
    simp only [e, bind_tc_ok]
    apply spec_bind (sidx req i (by omega))
    intro y hy
    rw [bytes_get, ← hy, byte_val]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simp; scalar_tac⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp; scalar_tac⟩
  · intro it it' x e
    unfold keygen.flagged_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · intro r hr
    simpa [hn, hl] using hr

theorem others_spec (h : GroupIs grp g) (me : Usize) (flags : Slice U8) (hl : g.n ≤ flags.val.length) :
    keygen.others grp me flags ⦃ r => nats r.val = others g me.val (bytes flags.val) ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  unfold keygen.others keygen.others_loop
  step as ⟨e, he⟩
  refine party_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range' 1 k).filter (fun l => l ≠ me.val ∧
    (bytes flags.val)[l - 1]! = 1) ∧ v.val.length ≤ k) _ g.n e _ (by omega) (by simp [nats]) ?_ ?_
  · rintro i k it it' v hi hk e' ⟨h1, h2⟩
    unfold keygen.others_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    rw [upto_succ, List.filter_append, ← h1]
    split
    · have c : k + 1 ≠ me.val := by scalar_tac
      step as ⟨j, hj⟩
      apply spec_bind (sidx flags j (by omega))
      intro y hy
      have ey : (bytes flags.val)[k]! = byte y := by rw [bytes_get, hy, show j.val = k by omega]
      split
      · apply spec_bind (vpush v i (by omega))
        rintro v1 ⟨b1, l1⟩
        exact (spec_ok _).2 ⟨_, rfl, by
          rw [one_yes (by exact decide_eq_true ⟨c, ey.trans ((byte_one y).2 ‹_›)⟩), b1, nats_append, ← hi]; rfl, by omega⟩
      · exact (spec_ok _).2 ⟨_, rfl, by
          rw [one_no (by exact fun c => ‹¬ y = _› ((byte_one y).1 (ey.symm.trans (of_decide_eq_true c).2))), List.append_nil], by omega⟩
    · have c : k + 1 = me.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simp [c], by omega⟩
  · rintro it it' v e' h'
    unfold keygen.others_loop.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h'.1⟩

/-- Distinct numbers of parties. -/
def Inside (g : Group) (P : List ℕ) : Prop := P.Nodup ∧ P.length ≤ g.n ∧ ∀ l ∈ P, 1 ≤ l ∧ l ≤ g.n
theorem inside_filter (p : ℕ → Bool) : Inside g (g.parties.filter p) :=
  ⟨(List.nodup_range' 1).filter _, (List.length_filter_le _ _).trans (by simp [Group.parties]),
    fun _ h => mem_upto.1 (List.mem_of_mem_filter h)⟩
theorem get_mem {α : Type} [Inhabited α] {l : List α} {j : ℕ} (h : j < l.length) : l[j]! ∈ l := by
  rw [getElem!_pos l j h]; exact List.getElem_mem h

theorem admit_spec [X : Ext] (U : Under X O grp g) (x : keygen.Joined) (req : Slice U8) (hx : Own g x.group (JoinedGood g x)) :
    keygen.Joined.admit x grp req ⦃ r => Gives id (fun v : alloc.vec.Vec Usize => nats v.val)
      (fun v => JoinedGood g x ∧ Inside g (nats v.val) ∧ req.val.length = g.n + cardLen g * v.val.length) r
      ((joinedOf x).admit O g (bytes req.val)) ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have big := usize_big
  have hc := cardLen_le U.group.ok
  generalize hS : Joined.admit O g _ _ = S
  unfold Joined.admit at hS
  dsimp only [joinedOf] at hS
  unfold keygen.Joined.admit
  apply spec_bind (group_name_spec U.group)
  intro a ha
  simp only [ne_group U.group _ a ha, bind_tc_ok, decide_eq_true_eq]
  split
  · exact (spec_ok _).2 (yes hS ‹_›)
  rename_i c0
  replace hS := no hS c0
  have good := hx (not_not.1 c0)
  apply spec_bind (flagged_spec U.group req)
  intro b1 hb1
  split
  swap
  · exact (spec_ok _).2 (yes hS fun e => ‹¬ _› (hb1.2 e))
  have hf := hb1.1 ‹_›
  replace hS := no hS (not_not.2 hf)
  apply spec_bind (others_spec U.group x.me req (by simpa using hf.1))
  intro P hP
  have ins : Inside g (nats P.val) := hP ▸ inside_filter _
  have lP : P.val.length ≤ g.n := by simpa using ins.2.1
  rw [← hP, nats_length, bytes_length] at hS
  step as ⟨i1, hi1⟩
  apply spec_bind (quorum_spec U.group)
  intro i2 hi2
  split
  · exact (spec_ok _).2 (yes hS (by scalar_tac))
  replace hS := no hS (by scalar_tac)
  apply spec_bind (card_len_spec U.group)
  intro len hlen
  have bd : ∀ j ≤ 128, cardLen g * j ≤ 14387 * 128 := fun j hj => Nat.mul_le_mul hc hj
  have := bd P.val.length (by omega)
  step as ⟨i5, hi5⟩
  rw [hlen, vec_len_val] at hi5
  step as ⟨i6, hi6⟩
  split
  · exact (spec_ok _).2 (yes hS (by scalar_tac))
  have hl : req.val.length = g.n + cardLen g * P.val.length := by scalar_tac
  replace hS := no hS (not_not.2 hl)
  unfold keygen.Joined.admit_loop
  apply spec_bind (all_loop _ (fun j => JoinedBy O g (bytes x.sid.val) x.me.val (nats P.val)[j]!
    (cut (bytes req.val) (g.n + cardLen g * j) (cardLen g))) 0#usize P.len true (by simp) ?_ ?_)
  · intro ok' hok
    split
    · exact (spec_ok _).2 ⟨yes hS (by simpa using hok.1 ‹_›), good, ins, hl⟩
    · exact (spec_ok _).2 (no hS fun c => ‹¬ _› (hok.2 (by simpa using c))).symm
  · intro j it it' y _ hj e
    have hj' : j.val < P.val.length := by simpa using hj
    have b1 := bd j.val (by omega)
    have b2 := bd (j.val + 1) (by omega)
    have b3 : cardLen g * (j.val + 1) ≤ cardLen g * P.val.length := Nat.mul_le_mul_left _ hj'
    unfold keygen.Joined.admit_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i3, hi3⟩
    rw [hlen] at hi3
    step as ⟨i4, hi4⟩
    step as ⟨i5', hi5'⟩
    have b4 : len.val * i5'.val ≤ 14387 * 128 := by rw [hlen, hi5']; exact b2
    step as ⟨i6', hi6'⟩
    rw [hlen, hi5'] at hi6'
    step as ⟨i7, hi7⟩
    apply spec_bind (srange req i4 i7 (cardLen g) (by rw [hi7, hi6', hi4, hi3, Nat.mul_succ]; omega) (by omega))
    rintro part ⟨hp, lp⟩
    apply spec_bind (vidx P j hj')
    intro l hl'
    have ml := ins.2.2 l.val (by rw [hl', ← nats_get]; exact get_mem (by simpa using hj'))
    apply spec_bind (joined_spec U x.sid x.me l part good.1 good.2.1 ml.1 ml.2 lp)
    intro b hb
    rw [hp, bytes_cut, hi4, hi3, hn, hl', ← nats_get] at hb
    split
    · exact (spec_ok _).2 ⟨_, rfl, fun c => ⟨c, hb.1 ‹_›⟩, fun c => c.1⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using fun _ c => ‹¬ _› (hb.2 c)⟩
  · intro it it' y e
    unfold keygen.Joined.admit_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.RangeKeys
