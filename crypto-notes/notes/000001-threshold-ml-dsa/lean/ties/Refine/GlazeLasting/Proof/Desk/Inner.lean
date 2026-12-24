import Refine.GlazeLasting.Proof.Desk.Combine
/-! # The block of glaze-joined's coordinator on a group in the plain or the tossed form -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze (Vec unpack pack depth)
open GlazeJoined GlazeJoined.Coord
namespace Inner

variable [glaze_joined.Ext] {g : keys.Group} {A Φ}
variable (w64 : Words64) (h : Built g A Φ)
include h
theorem numbers : let Γ := setting g A Φ; 5 ≤ Γ.T ∧ Γ.T ≤ Γ.signers ∧ Γ.signers ≤ 25 ∧ 2 ≤ Γ.per ∧ Γ.per ≤ 306 ∧ depth Γ.per ≤ 16 ∧ 32 ≤ Γ.secret ∧ Γ.secret ≤ 64 := by
  have a := (row_sizes h.row.1).signers; have b := (row_sizes h.row.1).per
  refine ⟨a.1, a.2.1, by show g.row.core.signers.val ≤ 25; omega, b.1, b.2, (Nat.clog_le_iff_le_pow (by norm_num)).2 (b.2.trans (by norm_num)), ?_⟩
  show 32 ≤ secretOf _ ∧ secretOf _ ≤ 64
  unfold secretOf; split <;> omega
include w64
theorem new_spec (p : pool.Public) (b : Usize) (x : Replies) : coordinator.Block.new g p b x ⦃ r => r.map deskOf =
    (if p.set.length = (setting g A Φ).signers then Desk.start cshake (setting g A Φ) (bytes p.sid.val) (nats p.set.val) b.val (owned x.val) else none) ∧
    ∀ d ∈ r, Good g (setting g A Φ) d ⦄ := by
  have es : g.row.core.signers.val = (setting g A Φ).signers := rfl
  have big := w64.max; have s := h.shape.1; have nb := Inner.numbers h; have b11 := (row_sizes h.row.1).bits.1
  have hN : glaze.ring.N.val = 256 := by simp [glaze.ring.N]
  have ep : g.row.core.per_block.val = (setting g A Φ).per := rfl
  unfold coordinator.Block.new Desk.start
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok]
  generalize hΓ : setting g A Φ = Γ at *
  step with Built.cells_bytes h as ⟨size, hz⟩
  step as ⟨k, hk⟩
  rw [← h.params, hΓ] at hk; rw [hΓ] at hz
  have k8 : k.val ≤ 8 := by omega
  have p1 : g.row.core.per_block.val * k.val ≤ 306 * 8 := Nat.mul_le_mul (by omega) k8
  step as ⟨i1, e1⟩; step as ⟨n, en⟩
  have en' : n.val = Γ.per * Γ.cells := by rw [en, e1, hN, ep, hk, Setting.cells, Nat.mul_assoc]
  have c8 : Γ.cells ≤ 2048 := by rw [Setting.cells]; omega
  have cb : size.val ≤ 2816 := by rw [hz, Setting.cb]; omega
  split <;> rename_i c
  · rw [spec_ok, if_neg (by scalar_tac)]; simp
  have hp : p.set.length = Γ.signers := by scalar_tac
  rw [if_pos hp]
  split
  · rename_i c
    rw [spec_ok, guard, if_neg fun z => by rw [owned_length, nats_length] at z; scalar_tac]; simp
  rename_i c
  have lx : x.val.length = p.set.val.length := by scalar_tac
  have p2 : g.row.core.per_block.val * size.val ≤ 306 * 2816 := Nat.mul_le_mul (by omega) cb
  step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
  have e5' : i5.val = 64 + Γ.per * Γ.cb := by rw [e5, e4, ep, hz]
  step with all_of_spec x i5 as ⟨a, ha⟩
  split <;> rename_i c
  swap
  · rw [spec_ok, guard, if_neg fun z => c (ha.2 (e5' ▸ z.2))]; simp
  rw [guard, if_pos ⟨by rw [owned_length, nats_length, lx], e5' ▸ ha.1 c⟩]
  step with added_spec w64 x _ b11 n ⟨by rw [en, hN]; omega, by rw [en, hN]; omega⟩ (fun y m => by
    have : y.val.length = i5.val := by simpa using ha.1 c _ (List.mem_map_of_mem m)
    constructor <;> scalar_tac) as ⟨o, ho⟩
  rw [← en']
  cases e : (owned x.val).mapM fun y => unpack 11 n.val (y.drop 64) with
  | none => rw [e] at ho; subst ho; simp
  | some v =>
    rw [e] at ho
    obtain ⟨cms, acc, rfl, o1, o2, o3⟩ := ho
    simp only [branch_some, bind_tc_ok]
    step with cut_spec w64 p.sid b acc.deref g.row.core.per_block _ b11 Γ.cells c8 (by omega) (by rw [deref_val, o2, en', ep])
      (by rw [deref_val, o2]; exact fun i hi => o3 i hi ▸ Nat.mod_lt _ (by norm_num)) as ⟨sums, lv, c1, c2, c3⟩
    have ls : sums.val.length = Γ.per := by simpa [owned, ep] using congrArg List.length c1
    have ll : (strs lv.val).length = Γ.per := by rw [c2]; simp [owned, ls]
    step with sum_tree_spec w64 lv.deref (by simp only [strs, List.length_map] at ll; simp; omega) as ⟨t, ht⟩
    rw [deref_val] at ht c1
    have es : owned sums.val = (List.range Γ.per).map fun k => pack 11 ((List.range Γ.cells).map fun x => (v.map (·[k * Γ.cells + x]!)).sum % 2 ^ 11) := by
      rw [c1, ep]
      refine List.map_congr_left fun j hj => congrArg _ (List.map_congr_left fun i hi => o3 _ ?_)
      have := Nat.mul_le_mul_right Γ.cells (List.mem_range.1 hj)
      have := List.mem_range.1 hi
      rw [en']; rw [Nat.succ_mul] at *; omega
    have sh := levels_shape (sumNode cshake) 64 (strs lv.val)
    rw [← ht, ll, List.length_map] at sh
    refine ⟨?_, ?_⟩
    · simp only [Option.map_some, deskOf, o1, ht, c2, es, Option.bind_eq_bind, Option.bind_some, pure, Array.repeat_val]; rfl
    · rintro _ ⟨⟩
      exact ⟨rfl, hp, by rw [← hp]; simpa [strs, owned, lx] using congrArg List.length o1, ⟨ls, c3⟩, sh, by simp, ⟨by simp, by simp⟩, by simp⟩
variable {d : coordinator.Block} (k : Good g (setting g A Φ) d)
include k
theorem score_request_spec (x : Vec (Option steer.Pick)) (hx : PicksOk (setting g A Φ) x) : d.score_request x ⦃ r =>
    (text r.1, deskOf r.2) = (deskOf d).scoreRequest (setting g A Φ) (x.val.map (·.map pickOf)) ∧ Good g (setting g A Φ) r.2 ⦄ := by
  unfold coordinator.Block.score_request
  rw [k.group]
  step with head_spec d.pool.sid d.block as ⟨o, o1, o2⟩
  step with Built.hash_bytes h as ⟨n, n1, n2⟩
  step with score_loop w64 x hx.1 o o2 n (by omega) as ⟨r, hr⟩
  exact ⟨by rw [hr, o1, n1]; rfl, rfl, k.set, k.cms, k.sums, k.tree, k.seeds, hx, by simp⟩
theorem steer_spec (j : Usize) : d.steer j ⦃ r => r.map pickOf = (deskOf d).pick cshake (setting g A Φ) j.val ⦄ := by
  have nb := Inner.numbers h; have := k.set
  unfold coordinator.Block.steer Desk.pick
  simp only [get_eq, deref_val, bind_tc_ok, k.group, deskOf, owned, List.getElem?_map]
  cases e : d.sums.val[j.val]? with
  | none => simp
  | some y =>
    have := k.sums.2 y (List.mem_of_getElem? e)
    simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_eq_bind, Option.bind_some]
    step with Built.open_sum h w64 d.pool.sid d.pool.set.deref (by simp; omega) d.block j y.deref d.seeds.deref (by simp; scalar_tac) as ⟨o, ho⟩
    simp only [deref_val] at ho
    rw [text, show (setting g A Φ).secret = 32 from h.secret, ← ho]
    cases o with
    | none => simp
    | some c => simpa [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, setting] using h.steers d.mu c.deref
theorem prove_request_spec (j : Usize) : d.prove_request j ⦃ r => text r = (deskOf d).proveRequest j.val ∧ r.val.length < 2 ^ 32 ⦄ := by
  have big := w64.max; have nb := Inner.numbers h
  unfold coordinator.Block.prove_request Desk.proveRequest
  simp only [deskOf, List.length_map]
  split
  · rw [if_pos (by scalar_tac)]; simp [text]
  rw [if_neg (by scalar_tac)]
  have hj : j.val < d.scores.val.length := by scalar_tac
  have hp : j.val < (setting g A Φ).per := by have := k.scores.1; omega
  have := k.sums.1; have := k.seeds
  step with head_spec d.pool.sid d.block as ⟨o, o1, o2⟩
  have o2 : o.val.length = 12 := o2
  simp only [lift, bind_tc_ok]
  step as ⟨o3, e3⟩; step as ⟨v, ev⟩
  have lv : v.val.length ≤ 2816 := k.sums.2 v (ev ▸ List.getElem_mem _)
  have l3 : o3.val.length = 14 := by rw [e3]; simp [o2]
  have : o3.val.length + v.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
  step as ⟨o4, e4⟩
  have l4 : o4.val.length ≤ 2830 := by rw [e4]; simp; omega
  step with add_path_spec w64 o4 (by omega) d.tree.deref j _ nb.2.2.2.2.2.1 (by rw [deref_val]; exact k.tree) (hp.trans_le (Glaze.le_pow_depth _)) as ⟨o5, e5, l5⟩
  have : o5.val.length + d.seeds.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
  step as ⟨o6, e6⟩
  have l6 : o6.val.length ≤ 6000 := by rw [e6]; simp; omega
  step as ⟨u, eu⟩
  have hu := k.scores.2 u (eu ▸ List.getElem_mem _)
  step with put_fps_spec u.deref (u.val.map fp) (by rw [deref_val]; exact ⟨hu.1, rfl⟩) (by simp; omega) as ⟨w, w1, w2⟩
  have lw : w.val.length ≤ 200 := by simp at w2; omega
  have : o6.val.length + w.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
  step as ⟨r, er⟩
  refine ⟨?_, by rw [er, List.length_append, deref_val]; omega⟩
  rw [text, er, e6, bytes_append, bytes_append, ← text, e5, text, e4, e3, bytes_append, bytes_append, ← text, o1, to_slice_val, Glaze.two_bytes,
    Base.map_at _ _ _ hj, ← eu, owned, Base.map_at _ _ _ (by omega), ← ev]
  simp only [deref_val] at w1 ⊢
  rw [← w1]; rfl
theorem take_scores_spec (x : Replies) (hx : ∀ y ∈ x.val, y.length < 2 ^ 32) : d.take_scores x ⦃ r =>
    (r.1, deskOf r.2) = (deskOf d).takeScores (setting g A Φ) (owned x.val) ∧ Good g (setting g A Φ) r.2 ⦄ := by
  have nb := Inner.numbers h; have := k.cms
  have ep : g.row.core.per_block.val = (setting g A Φ).per := rfl
  unfold coordinator.Block.take_scores Desk.takeScores
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, k.group]
  have l1 : (deskOf d).cms.length = d.cms.val.length := by simp [deskOf, strs]
  have l2 : (deskOf d).picks.length = d.picks.val.length := by simp [deskOf]
  rw [l1, l2, owned_length, guard]
  split
  · rw [if_neg fun z => by scalar_tac]; exact (spec_ok _).2 ⟨rfl, k⟩
  split
  · rw [if_neg fun z => by scalar_tac]; exact (spec_ok _).2 ⟨rfl, k⟩
  have c : x.val.length = d.cms.val.length ∧ d.picks.val.length = (setting g A Φ).per := by constructor <;> scalar_tac
  rw [if_pos c]
  refine spec_bind (alloc.vec.from_elem_spec _ _ g.row.core.per_block (by
    obtain ⟨s', e, z⟩ := spec_imp_exists (Slice.clone_spec (clone := Fp.Insts.CoreCloneClone.clone) (s := (alloc.vec.Vec.with_capacity Fp x.len).slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← z])) fun s0 ⟨e0, l0⟩ => ?_
  step with scores_loop w64 d.scores x ⟨by omega, hx⟩ g.row.core.per_block s0 ⟨l0, fun j hj => by
    rw [e0, getElem!_pos _ _ (by simpa using hj)]; simp [Holds]⟩ as ⟨b, r, hr⟩
  rw [ep] at hr
  simp only [Option.bind_eq_bind, pure, Option.bind_some]
  cases e : (owned x.val).mapM (unpackF (setting g A Φ).per) with
  | none => rw [e] at hr; obtain ⟨rfl, rfl⟩ := hr; exact ⟨rfl, rfl, k.set, k.cms, k.sums, k.tree, k.seeds, k.picks, k.scores⟩
  | some v =>
    rw [e] at hr
    obtain ⟨rfl, r1, r2⟩ := hr
    have lv : v.length = x.val.length := by rw [(mapM_shape (Q := fun _ => True) (fun _ _ _ => trivial) e).1, owned_length]
    refine ⟨?_, rfl, k.set, k.cms, k.sums, k.tree, k.seeds, k.picks, .inr ⟨r1, c.2⟩, fun y m => ?_⟩
    · simp only [deskOf, Prod.mk.injEq, true_and, Desk.mk.injEq]
      refine List.ext_getElem (by simp [r1]) fun j j1 j2 => ?_
      have hj : j < r.val.length := by simpa using j1
      rw [List.getElem_map, List.getElem_map, List.getElem_range, ← (r2 j (r1 ▸ hj)).2, getElem!_pos r.val j hj]
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show y ∈ r.val from m)
      have := r2 j (r1 ▸ hj)
      rw [getElem!_pos r.val j hj] at this
      exact ⟨this.1, by have := congrArg List.length this.2; simp at this; omega⟩
theorem take_seeds_spec (M : Slice U8) (hM : M.length < 2 ^ 32) (x : Replies) (hx : x.length < 2 ^ 32) : d.take_seeds M x ⦃ r =>
    (r.1, deskOf r.2) = (deskOf d).takeSeeds cshake (setting g A Φ) (bytes M.val) (owned x.val) ∧ Good g (setting g A Φ) r.2 ⦄ := by
  have big := w64.max; have nb := Inner.numbers h; have := k.cms; have := k.set
  have l1 : (deskOf d).cms.length = d.cms.val.length := by simp [deskOf, strs]
  unfold coordinator.Block.take_seeds Desk.takeSeeds
  rw [l1, owned_length, k.group]
  step with seed_bytes h as ⟨n, hn⟩
  have : n.val * x.len.val ≤ 64 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by scalar_tac)
  step as ⟨i1, e1⟩
  have em : core.cmp.Ord.min.trait_default core.cmp.OrdUsize x.len d.cms.len ⦃ r => r.val = min x.len.val d.cms.len.val ⦄ := by step*
  step with em as ⟨m, hm⟩
  have hm : m.val = min x.val.length d.cms.val.length := by simpa using hm
  step with seeds_loop w64 d.pool d.block d.cms x n m (by omega) (by omega) (alloc.vec.Vec.with_capacity U8 i1) rfl as ⟨p, s, s0, s1, s2, s3⟩
  subst s0
  have q : n.val * d.cms.len.val ≤ 64 * 25 := Nat.mul_le_mul (by omega) (by scalar_tac)
  step as ⟨i7, e7⟩
  have same : ({ d with group := g } : coordinator.Block) = d := by rw [← k.group]
  rw [hn] at s2
  split
  · rename_i c
    rw [if_neg fun z => ?_]; · exact (spec_ok _).2 ⟨by rw [same], by rw [same]; exact k⟩
    have := s2.2 fun l hl => z.2 l (by omega)
    rw [hm, z.1, Nat.min_self, ← hn] at this
    scalar_tac
  split
  · rw [if_neg fun z => by scalar_tac]; exact (spec_ok _).2 ⟨by rw [same], by rw [same]; exact k⟩
  rename_i c1 c2
  have c : x.val.length = d.cms.val.length := by scalar_tac
  have em' : m.val = x.val.length := by omega
  have ls : s.val.length = n.val * m.val := by
    rw [em', c, ← vec_len_val, ← vec_len_val, ← e7]; simpa [UScalar.eq_equiv] using c1
  rw [if_pos ⟨c, em' ▸ s2.1 (hn ▸ ls)⟩]
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok]
  step with Built.mu h M as ⟨a, ea⟩
  refine ⟨?_, rfl, k.set, k.cms, k.sums, k.tree, by rw [ls, em', c]; exact q, k.picks, k.scores⟩
  simp only [deskOf, ea, s3 ls, em', List.take_of_length_le (owned_length x.val).le]
theorem combine_spec (j : Usize) (x : Replies) (hx : ∀ y ∈ x.val, y.length < 2 ^ 32) : d.combine j x ⦃ r =>
    r.map text = (deskOf d).combine (setting g A Φ) A (text g.public.pk) (g.centre.map (·.val.map ip)) j.val (owned x.val) ⦄ := by
  have nb := Inner.numbers h; have := k.cms
  have l1 : (deskOf d).cms.length = d.cms.val.length := by simp [deskOf, strs]
  have ep : (deskOf d).picks[j.val]?.join = d.picks.val[j.val]?.join.map pickOf := by
    simp only [deskOf, List.getElem?_map]; cases d.picks.val[j.val]? <;> rfl
  unfold coordinator.Block.combine
  simp only [get_eq, deref_val, bind_tc_ok, k.group, core.option.Option.as_ref]
  rcases e : d.picks.val[j.val]? with _ | _ | y <;> rw [e] at ep
  · simp [Desk.combine, ep]
  · simp [Desk.combine, ep]
  simp only [branch_some, bind_tc_ok]
  split
  · unfold Desk.combine
    rw [spec_ok, ep]
    simp only [Option.join_some, Option.map_some, Option.bind_eq_bind, Option.bind_some, guard]
    rw [if_neg (by rw [l1, owned_length]; scalar_tac)]; rfl
  · have c : x.val.length = d.cms.val.length := by scalar_tac
    exact Inner.combined_spec h w64 y (k.picks.2 _ (List.mem_of_getElem? e) y rfl) x ⟨by omega, hx⟩ _ _ ep (by rw [l1, owned_length, c])
end Inner
end Refine.GlazeLasting
