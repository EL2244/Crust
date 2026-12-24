import Refine.Freshet.Proof.Prepare.Label
import Refine.Freshet.Proof.Members
import Refine.RangeKeys.Proof.Invite
/-! # The coordinator: lives, relays and joins -/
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

theorem kem_val : shape.KEM_LEN.val = 1568 := by simp [shape.KEM_LEN]
theorem echo_val : shape.ECHO_LEN.val = 32 := by simp [shape.ECHO_LEN]
theorem length_spec (rs : Strings) (l : Usize) {k : ℕ} (h : l.val = k + 1) :
    coordinator.length rs l ⦃ r => r.val = (owned rs.val)[k]!.length ⦄ := by
  obtain ⟨j, ej, hj⟩ := less l h
  unfold coordinator.length
  dsimp only
  split
  · simp only [ej, bind_tc_ok, sget rs hj (by scalar_tac)]
    exact (spec_ok _).2 (by rw [owned_get, bytes_length, vec_len_val])
  · exact (spec_ok _).2 (by rw [owned_out (by scalar_tac)]; rfl)
theorem inside {l : List (alloc.vec.Vec U8)} {k : ℕ} (h : (owned l)[k]!.length ≠ 0) : k < l.length := by
  by_contra c
  exact h (by rw [owned_out (by omega)]; rfl)

theorem lives_spec (h : GroupIs grp g) (rs : Strings) : coordinator.lives grp rs ⦃ r => bytes r.val = lives g (owned rs.val) ⦄ := by
  obtain ⟨s1, s2⟩ := h.setting.ok
  have hn := h.setting.n
  have big := usize_big
  unfold coordinator.lives coordinator.lives_loop
  step as ⟨e, he⟩
  refine spec_mono (flat_loop _ (fun l => if (owned rs.val)[l - 1]!.length = 64 then (owned rs.val)[l - 1]! else zeros 64) 64 1#usize e
    g.s.n _ (by scalar_tac) ?_ ?_) fun r hr => by
      rw [hr.1, lives, show (1#usize).val = 1 from rfl, upto_eq, List.flatMap_map]; rfl
  · intro i it it' v i1 hi e' hv
    rw [new_val, List.length_nil] at hv
    have i1' : 1 ≤ i.val := by simpa using i1
    obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
    unfold coordinator.lives_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, lift]
    apply spec_bind (length_spec rs i (k := i.val - 1) (by omega))
    intro m hm
    split
    · have c : (owned rs.val)[i.val - 1]!.length = 64 := by scalar_tac
      simp only [ej, bind_tc_ok, sget rs hj (inside (by omega))]
      rw [if_pos c]
      rw [owned_get, bytes_length] at c
      apply spec_bind (dext v _ (by omega))
      rintro v1 ⟨b1, l1⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [b1, owned_get], by omega⟩
    · apply spec_bind (aext 64 v _ (by omega))
      rintro v1 ⟨b1, l1⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by scalar_tac), b1, bytes_zeros']; rfl, by omega⟩
  · intro it it' v e
    unfold coordinator.lives_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem tags_for_spec (h : GroupIs grp g) (rs : Strings) (l : Usize) (hl : l.val < g.s.n) : coordinator.tags_for grp rs l ⦃ r =>
    bytes r.val = (List.range g.s.n).flatMap fun i =>
      if (owned rs.val)[i]!.length = 32 * g.s.n then cut (owned rs.val)[i]! (32 * l.val) 32 else zeros 32 ⦄ := by
  obtain ⟨s1, s2⟩ := h.setting.ok
  have hn := h.setting.n
  have big := usize_big
  obtain ⟨a, ea, ha⟩ := times _ 32 grp.setting.n (by omega) echo_val
  obtain ⟨b, eb, hb⟩ := times _ 32 l (by omega) echo_val
  obtain ⟨c, ec, hc⟩ := more l (by omega)
  obtain ⟨d, ed, hd⟩ := times _ 32 c (by omega) echo_val
  unfold coordinator.tags_for coordinator.tags_for_loop
  step as ⟨e, he⟩
  refine spec_mono (flat_loop _ (fun i => if (owned rs.val)[i - 1]!.length = 32 * g.s.n then cut (owned rs.val)[i - 1]! (32 * l.val) 32
    else zeros 32) 32 1#usize e g.s.n _ (by scalar_tac) ?_ ?_) fun r hr => by
      rw [hr.1, show (1#usize).val = 1 from rfl, upto_eq, List.flatMap_map]; rfl
  · intro i it it' v i1 hi e' hv
    rw [new_val, List.length_nil] at hv
    have i1' : 1 ≤ i.val := by simpa using i1
    obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
    unfold coordinator.tags_for_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, lift, ea, eb, ec, ed]
    apply spec_bind (length_spec rs i (k := i.val - 1) (by omega))
    intro m hm
    split
    · have c : (owned rs.val)[i.val - 1]!.length = 32 * g.s.n := by scalar_tac
      simp only [ej, bind_tc_ok, sget rs hj (inside (by omega))]
      rw [if_pos c]
      rw [owned_get, bytes_length] at c
      apply spec_bind (vrange _ b d 32 (by omega) (by omega))
      rintro s ⟨hs, ls⟩
      apply spec_bind (vext v _ (by omega))
      rintro v1 ⟨b1, l1⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [b1, hs, bytes_cut, hb, owned_get], by omega⟩
    · apply spec_bind (aext 32 v _ (by omega))
      rintro v1 ⟨b1, l1⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by scalar_tac), b1, bytes_zeros']; rfl, by omega⟩
  · intro it it' v e
    unfold coordinator.tags_for_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem relay_spec (h : GroupIs grp g) (rs : Strings) : coordinator.relay grp rs ⦃ r => owned r.val = relay g (owned rs.val) ⦄ := by
  obtain ⟨s1, s2⟩ := h.setting.ok
  have big := usize_big
  unfold coordinator.relay coordinator.relay_loop
  refine spec_mono (list_loop _ (fun v : alloc.vec.Vec U8 => bytes v.val) _ 0#usize grp.setting.n g.s.n
    (by simpa using h.setting.n) ?_ ?_) fun r hr => by rw [relay, List.range_eq_range' (n := g.s.n)]; exact hr
  · intro i it it' v _ hi e hv
    unfold coordinator.relay_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (tags_for_spec h rs i (by simpa using hi))
    intro y hy
    apply spec_bind (vpush v y (by omega))
    rintro v1 ⟨b1, -⟩
    exact (spec_ok _).2 ⟨_, _, rfl, b1, by rw [hy, List.range_eq_range']⟩
  · intro it it' v e
    unfold coordinator.relay_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem key_at_spec (i l : Usize) (i1 : 1 ≤ i.val) (i2 : i.val ≤ 128) (l1 : 1 ≤ l.val) (hne : i.val ≠ l.val) :
    coordinator.key_at i l ⦃ a => a.val = 1568 * if i.val < l.val then i.val - 1 else i.val - 2 ⦄ := by
  have big := usize_big
  have he := kem_val
  unfold coordinator.key_at
  split
  · step as ⟨j, hj⟩
    exact spec_mono (umul _ j (by rw [he]; omega)) fun r hr => by rw [hr, he, if_pos (by scalar_tac), hj]
  · step as ⟨j, hj⟩
    exact spec_mono (umul _ j (by rw [he]; omega)) fun r hr => by rw [hr, he, if_neg (by scalar_tac), hj]

theorem admitted_spec [X : Ext] (U : At X O grp g) (sid : A64) (l : Usize) (join : Slice U8) (l1 : 1 ≤ l.val) (l2 : l.val ≤ g.s.n) :
    coordinator.admit grp sid l join ⦃ r => bytes r.val = admitted O g (bytes sid.val) l.val (bytes join.val) ⦄ := by
  obtain ⟨s1, s2⟩ := U.group.setting.ok
  have hn := U.group.setting.n
  have big := usize_big
  have he := kem_val
  have hsig := sig_len
  generalize hS : admitted O g _ _ _ = S
  unfold admitted at hS
  dsimp only at hS
  unfold coordinator.admit coordinator.admit_loop
  step as ⟨i, hi⟩
  apply spec_bind (umul _ i (by rw [he]; omega))
  intro e he'
  rw [he, hi, hn] at he'
  apply spec_bind (uadd e _ (by omega))
  intro i3 hi3
  split
  · exact (spec_ok _).2 (no hS fun c => by have := c.1; rw [bytes_length] at this; scalar_tac)
  have hl : join.val.length = 1568 * (g.s.n - 1) + 3309 := by scalar_tac
  step as ⟨i4, hi4⟩
  let I (k : ℕ) (s : alloc.vec.Vec U8 × Bool) : Prop := bytes s.1.val = (List.range' 1 k).flatMap (fun i =>
    if i = l.val then zeros 64 else keyDig O (keyIn (bytes join.val) i l.val)) ∧ s.1.val.length = 64 * k ∧
    (s.2 = true ↔ ∀ i ∈ List.range' 1 k, i ≠ l.val → O.kemValid (keyIn (bytes join.val) i l.val) = true)
  apply spec_bind (party_loop _ I (I g.s.n) g.s.n i4 (_, true) (by omega) ⟨rfl, rfl, by simp⟩ ?_ ?_)
  · rintro ⟨ds, valid⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [uncurry_apply_pair]
    split
    swap
    · exact (spec_ok _).2 (no hS fun c => ‹¬ _› (h3.2 c.2.1))
    apply spec_bind (join_body_spec U.runs U.wide sid l _ (by rw [Short, deref_val]; omega))
    rintro d ⟨hd, ld⟩
    apply spec_bind (sfrom join e (by omega))
    rintro s ⟨hs, -⟩
    apply spec_bind (member_verify_spec U.runs U.wide _ l _ s (by rw [deref_val]; omega))
    intro b hb
    rw [U.group.members, deref_val, hd, deref_val, h1, hs, bytes_drop, he'] at hb
    split
    · exact (spec_ok _).2 (h1.trans (yes hS ⟨by rw [bytes_length, hl], h3.1 ‹_›, hb.1 ‹_›⟩).symm)
    · exact (spec_ok _).2 (no hS fun c => ‹¬ b = true› (hb.2 c.2.2))
  · rintro j k it it' ⟨ds, valid⟩ hj hk e' ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold coordinator.admit_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, lift]
    split
    · have c : k + 1 = l.val := by scalar_tac
      apply spec_bind (aext 64 ds _ (by omega))
      rintro d1 ⟨b1, n1⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, by dsimp only; omega, ?_⟩
      · rw [b1, upto_succ, List.flatMap_append, h1, List.flatMap_singleton, if_pos c, bytes_zeros']; rfl
      · rw [h3, upto_succ]; simp [or_imp, forall_and, c]
    · have c : k + 1 ≠ l.val := by scalar_tac
      obtain ⟨a, ea, ha⟩ := spec_imp_exists (key_at_spec j l (by omega) (by omega) l1 (by omega))
      have hb : a.val + 1568 ≤ join.val.length := by rw [ha]; split <;> omega
      obtain ⟨b, eb, hb'⟩ := spec_imp_exists (uadd a shape.KEM_LEN (by omega))
      obtain ⟨s, es, hs, -⟩ := spec_imp_exists (srange join a b 1568 (by omega) (by omega))
      have ks : bytes s.val = keyIn (bytes join.val) (k + 1) l.val := by rw [hs, bytes_cut, ha, hj]; rfl
      simp only [ea, eb, es, bind_tc_ok, ext.key_fits, U.runs.valid, ks]
      refine spec_bind (Pₘ := fun v : Bool => v = true ↔ valid = true ∧ O.kemValid (keyIn (bytes join.val) (k + 1) l.val) = true) ?_ ?_
      · split <;> exact (spec_ok _).2 (by simp [*])
      intro v1 hv1
      apply spec_bind (label_key_spec U.runs U.wide s)
      intro d hd
      apply spec_bind (aext 64 ds _ (by omega))
      rintro d1 ⟨b1, n1⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, by dsimp only; omega, ?_⟩
      · rw [b1, upto_succ, List.flatMap_append, h1, List.flatMap_singleton, if_neg c, hd, ks]
      · rw [hv1, h3, upto_succ]; simp [or_imp, forall_and, c]
  · rintro it it' ⟨ds, valid⟩ e' h
    unfold coordinator.admit_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem admitted_cases (sid : Bytes) (l : ℕ) (join : Bytes) : admitted O g sid l join = [] ∨
    (admitted O g sid l join).length = 64 * g.s.n ∧ join.length = 1568 * (g.s.n - 1) + 3309 := by
  unfold admitted
  dsimp only
  split
  · refine Or.inr ⟨?_, by simp [*]⟩
    rw [flatMap_const _ _ (m := 64) fun i _ => by split <;> simp [zeros, keyDig, bytesG, Refine.Nilas.first]]
    simp [Setting.parties]
  · exact Or.inl rfl

end Refine.Freshet.Prepare.Check
