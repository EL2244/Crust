import Refine.PingoHelped.Proof.Dealt.DeskBase
/-! # Common parts, and parts of deals -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open glaze_helped.dealt.coordinator
open List (range)
variable {G : Group} {co : Coordinator} {D : Desk}

theorem node_length (E : Deal) (l : Bytes) : ∀ h q, (E.nodeAt l h q).length = 64
  | 0, q => by unfold Deal.nodeAt; split; exacts [List.length_ofFn, List.length_replicate]
  | _ + 1, _ => List.length_ofFn
/-- parts ends, leaves the bytes of the step, and gives each place at most its length. -/
theorem parts_run (E : Deal) (l : Bytes) : (E.parts l []).run = some (.error .Malformed) ∨
    ∃ y, (E.parts l []).run = some (.ok (y, [])) ∧ y.2.length = 25 ∧ ∀ q < 25, y.2[q]!.length ≤ E.partLength q := by
  have key : (within l (Deal.values (listed E.a E.residues) (listed E.a E.small)) []).run = some (.error .Malformed) ∨
      ∃ v, (within l (Deal.values (listed E.a E.residues) (listed E.a E.small)) []).run = some (.ok (v, [])) := by
    simp only [run_within, Deal.values, residues, run_bind, run_take, run_orElse, run_pure, Option.bind_eq_bind, Option.bind_some]
    split_ifs
    · dsimp only
      rcases getAll _ _ with _ | v
      · exact .inl rfl
      simp only [Option.elim_some, Option.bind_some]
      split_ifs
      · dsimp only
        rcases getBits _ _ with _ | w
        · exact .inl rfl
        simp only [Option.elim_some, Option.map_some]
        split_ifs
        exacts [.inr ⟨_, rfl⟩, .inl rfl]
      · exact .inl rfl
    · exact .inl rfl
  rw [Deal.parts, run_bind]
  rcases key with e | ⟨v, e⟩ <;> rw [e]
  · exact .inl rfl
  refine .inr ⟨_, rfl, by simp, fun q hq => ?_⟩
  dsimp only
  rw [getElem!_pos _ _ (by simpa using hq), List.getElem_map, List.getElem_range, Deal.partLength]
  rcases E.member q with _ | i
  · simp
  have a := flatten_le (l := (reads E.a E.residues i).map fun r => (l.drop (10 * r.2.1)).take 10) (n := 10) (by
    intro x m; obtain ⟨r, -, rfl⟩ := List.mem_map.1 m; simp)
  simp only [Option.elim_some, Deal.part, List.length_append, putBits_length, List.sum_replicate, smul_eq_mul, List.length_flatMap, node_length,
    List.map_const', List.length_range, List.length_map, List.length_flatten, List.map_map] at a ⊢
  have e : (List.map (List.length ∘ fun r : ℕ × ℕ × Bool => (l.drop (10 * r.2.1)).take 10) (reads E.a E.residues i)) =
    List.map (fun r => ((l.drop (10 * r.2.1)).take 10).length) (reads E.a E.residues i) := rfl
  rw [e] at a
  omega

theorem hand_one_loop_spec (hw : Words64) (reply : Slice U8) (p len : Usize) (hl : len.val ≤ reply.length) (hn : len.val < 2 ^ 41)
    (parts : alloc.vec.Vec (alloc.vec.Vec U8)) (lp : parts.val.length = 25) (hp : ∀ j < 25, (owned parts.val)[j]!.length < 2 ^ 41)
    (out : Slice (alloc.vec.Vec U8)) (lo : out.val.length = 25) (ho : ∀ j < 25, (owned out.val)[j]!.length < 2 ^ 50) :
    hand_one_loop ⟨0#usize, out.len⟩ reply p len out parts ⦃ r => r.val.length = 25 ∧ ∀ j < 25, (owned r.val)[j]! =
      (owned out.val)[j]! ++ if j ≠ p.val then (bytes reply.val).take len.val ++ (owned parts.val)[j]! else [] ⦄ := by
  have m := hw.max
  unfold hand_one_loop
  refine index_loop _ (fun k (r : Slice (alloc.vec.Vec U8)) => r.val.length = 25 ∧ ∀ j < 25, (owned r.val)[j]! =
      (owned out.val)[j]! ++ if j < k ∧ j ≠ p.val then (bytes reply.val).take len.val ++ (owned parts.val)[j]! else []) _ _ _ _ (by simp) ⟨lo, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < 25 := by simpa [lo] using hi
    simp only [hand_one_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · have ne : i.val ≠ p.val := by scalar_tac
      step as ⟨v, back, hv, hb⟩
      have ev : bytes v.val = (owned out.val)[i.val]! := by
        rw [hv, ← owned_get _ _ (by omega), h2 _ hi, if_neg (by omega), List.append_nil]
      have lv : v.val.length < 2 ^ 50 := by rw [← bytes_length, ev]; exact ho _ hi
      step as ⟨s, hs, ls⟩
      have es : bytes s.val = (bytes reply.val).take len.val := by rw [hs]; simp [List.slice, bytes_take]
      step with extend_spec v s (by simp at ls; omega) as ⟨v1, hv1⟩
      step as ⟨v2, back1, hv2, hb1⟩
      · simp [hb]; omega
      have e2 : v2 = v1 := by rw [hv2]; simp [hb]
      subst e2
      step as ⟨v3, hv3⟩
      have e3 : bytes v3.val = (owned parts.val)[i.val]! := by rw [hv3, owned_get _ _ (by omega)]
      have l3 : v3.val.length < 2 ^ 41 := by rw [← bytes_length, e3]; exact hp _ hi
      step with extend_spec v2 v3.deref (by simp [hv1] at ls ⊢; omega) as ⟨v4, hv4⟩
      refine ⟨_, rfl, by simp [hb1, hb, h1], fun j hj => ?_⟩
      have eo : (back1 v4).val = r.val.set i.val v4 := by simp [hb1, hb]
      rw [owned_get _ _ (by simp [eo]; omega)]
      simp only [eo, List.getElem_set]
      split
      · rename_i q
        subst q
        rw [if_pos ⟨by omega, ne⟩, hv4, hv1, bytes_append, bytes_append, deref_val, ev, es, e3, List.append_assoc]
      · rw [← owned_get _ _ (by omega), h2 _ hj]
        exact congrArg _ (if_congr (by omega) rfl rfl)
    · have q : i.val = p.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj => by rw [h2 _ hj]; exact congrArg _ (if_congr (by omega) rfl rfl)⟩
  · rintro it it' r e ⟨h1, h2⟩
    simp only [hand_one_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, fun j hj => by rw [h2 _ hj]; exact congrArg _ (if_congr (by simp [lo]; omega) rfl rfl)⟩

theorem snoc_get {α : Type} [Inhabited α] (l : List α) (a : α) (q : ℕ) (h : q < l.length) : (l ++ [a])[q]! = l[q]! := by
  rw [getElem!_pos (l ++ [a]) _ (by simp; omega), List.getElem_append_left h, getElem!_pos l q h]

theorem grow {A i a b : ℕ} (ha : a ≤ A + i * 2 ^ 42) (hb : b ≤ 2 ^ 40 + 2 ^ 40) : a + b ≤ A + (i + 1) * 2 ^ 42 := by omega

theorem hand_runs (hw : Words64) (x : Slice (alloc.vec.Vec U8)) (ds : Slice glaze_helped.dealt.deal.Deal) (E : ℕ → Deal) (ld : ds.val.length = 25)
    (hd : ∀ q, ∀ d ∈ ds.val[q]?, IsDeal d (E q)) (len : Usize) (hn : len.val < 2 ^ 40) (head : Slice U8) (hh : head.val.length < 2 ^ 20) :
    glaze_helped.dealt.coordinator.hand x ds len head ⦃ r => ∃ y, (hand (owned x.val) E len.val (bytes head.val) []).run = some y ∧
      Res (fun a z => owned a.1.val = z.1.1 ∧ owned a.2.val = z.1.2 ∧ ∀ v ∈ a.1.val, v.length < 2 ^ 56) r y ⦄ := by
  have mx := hw.max
  have dl := (deals hw).2
  unfold glaze_helped.dealt.coordinator.hand Dealt.hand
  rw [run_bind, run_need, owned_length]
  by_cases lx : x.val.length = 25
  swap
  · rw [if_neg lx, if_pos (by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  rw [if_pos lx, if_neg (by scalar_tac)]
  simp only [Option.bind_eq_bind, Option.bind_some, run_bind]
  step as ⟨v, hv⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) v ds.len (vec_clone v) as ⟨o, ho, lo⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  set m := owned x.val with hm
  set g := fun q => (do need (m[q]!.length = len.val + (E q).listingLength) .Malformed; (E q).parts (m[q]!.drop len.val) : P (Bytes × List Bytes)) with hg
  have all : hand_all x ds len (alloc.vec.Vec.new _) o.slice ⦃ r c s => ∃ y, ((range 25).mapM g []).run = some y ∧
      Res (fun _ z => owned c.val = m.map (·.take len.val) ∧ (∀ v ∈ c.val, v.length < 2 ^ 56) ∧ z.2 = [] ∧ owned s.val = (range 25).map fun j =>
        bytes head.val ++ ((range 25).filter (· ≠ j)).flatMap fun q => m[q]!.take len.val ++ z.1[q]!.2[j]!) r y ⦄ := by
    unfold hand_all hand_all_loop
    refine span_loop stepsSize _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8) × Slice (alloc.vec.Vec U8)) => ∃ ys, ys.length = k ∧
      ((range k).mapM g []).run = some (.ok (ys, [])) ∧ owned z.1.val = (m.take k).map (·.take len.val) ∧ (∀ v ∈ z.1.val, v.length < 2 ^ 56) ∧
      z.2.val.length = 25 ∧ ∀ j < 25, (owned z.2.val)[j]! = bytes head.val ++ (((range k).filter (· ≠ j)).flatMap fun q => m[q]!.take len.val ++ ys[q]!.2[j]!) ∧
        (owned z.2.val)[j]!.length ≤ 2 ^ 20 + k * 2 ^ 42) _ _ _ _ ⟨[], rfl, rfl, rfl, by simp, show o.val.length = 25 by simpa [ld] using lo, fun j hj => ?_⟩ ?_ ?_
    · have : (owned o.slice.val)[j]! = bytes head.val := by
        rw [show o.slice.val = o.val from rfl, owned_get _ _ (by simp [ho, ld]; omega)]; simp [ho, hv]
      rw [this]; simp; omega
    · rintro i it it' ⟨c, s⟩ - hi e ⟨ys, ly, h0, h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      have hi : i.val < 25 := by simpa [ld] using hi
      have lc : c.val.length = i.val := by simpa [hm, lx, hi.le] using congrArg List.length h1
      have next (y) (e : (g i.val []).run = some y) : ((range (i.val + 1)).mapM g []).run = some (y.map fun v => (ys ++ [v.1], v.2)) := by
        rw [List.range_succ, List.mapM_append, run_bind, h0]
        simp only [Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, run_bind, e]
        cases y <;> rfl
      have stop (e : (g i.val []).run = some (.error .Malformed)) : ((range 25).mapM g []).run = some (.error .Malformed) := by
        rw [show 25 = i.val + 1 + (24 - i.val) by omega, List.range_add, List.mapM_append, run_bind, next _ e]; rfl
      simp only [hand_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, hu⟩
      step as ⟨d, hd'⟩
      have em : m[i.val]! = bytes u.val := by rw [hm, owned_get _ _ (by omega), hu]
      obtain ⟨l1, l2, l3, -⟩ := dl d (E i.val) (hd _ _ (hd' ▸ List.getElem?_eq_getElem _))
      unfold hand_one
      step with l1 as ⟨n, n1, n2⟩
      step as ⟨t, ht⟩
      have lq : u.deref.len.val = u.val.length := by simp
      split
      · simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]
        refine .inr ⟨_, rfl, _, stop ?_, rfl⟩
        rw [hg]; dsimp only
        rw [run_bind, run_need, if_neg (by rw [em]; simp; scalar_tac)]; rfl
      have lu : u.val.length = len.val + n.val := by scalar_tac
      have eg : (g i.val []).run = ((E i.val).parts (m[i.val]!.drop len.val) []).run := by
        rw [hg]; dsimp only
        rw [run_bind, run_need, if_pos (by rw [em, bytes_length, lu, n1])]; rfl
      step as ⟨w, hw', _⟩
      have ew : bytes w.val = m[i.val]!.drop len.val := by rw [hw', em]; simp [bytes_drop]
      have run := l3 w
      rw [ew, ← eg] at run
      rcases parts_run (E i.val) (m[i.val]!.drop len.val) with k | ⟨y, k, y1, y2⟩ <;> rw [← eg] at k <;> rw [k] at run
      · step with (show _ ⦃ _ ⦄ from run) as ⟨r, hr⟩
        rcases r with _ | _ <;> cases hr
        simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]
        exact .inr ⟨_, rfl, _, stop k, rfl⟩
      step with (show _ ⦃ _ ⦄ from run) as ⟨r, hr⟩
      rcases r with ⟨root, ps⟩ | _ <;> first | exact hr.elim | skip
      have ep : owned ps.val = y.2 := hr.2
      have small (j : ℕ) (hj : j < 25) : List.length y.2[j]! < 2 ^ 40 := by
        obtain ⟨r, -, a, b⟩ := spec_imp_exists (l2 (Usize.ofNatCore j (by have := usize_big; scalar_tac)) hj)
        exact (y2 j hj).trans_lt ((show r.val = (E i.val).partLength j from a) ▸ b)
      simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
      step with hand_one_loop_spec hw u.deref i len (by simp; omega) (by omega) ps (by rw [← owned_length, ep, y1])
        (fun j hj => by have := small j hj; rw [ep]; omega) s h3 (fun j hj => by have := (h4 j hj).2; omega) as ⟨s', s1, s2⟩
      simp only [branch_ok, bind_tc_ok]
      step as ⟨u1, hu1⟩
      obtain rfl : u1 = u := hu1.trans hu.symm
      step as ⟨a, ha, la⟩
      step as ⟨b, hb⟩
      step as ⟨c', hc⟩
      refine .inl ⟨_, rfl, ys ++ [y], by simp [ly], next _ k, ?_, fun v hv => ?_, s1, fun j hj => ?_⟩
      · rw [hc, owned_snoc, h1, hm, owned_take _ _ (by omega), List.map_append, hb, ha, ← hu]; simp [List.slice, bytes_take]
      · rw [hc] at hv
        rcases List.mem_append.1 hv with v1 | v1
        · exact h2 v v1
        · rw [List.mem_singleton.1 v1]; simp [hb] at la ⊢; omega
      · obtain ⟨a1, a2⟩ := h4 j hj
        have := small j hj
        dsimp only
        rw [s2 j hj, deref_val, ← em, ep]
        refine ⟨?_, ?_⟩
        swap
        · rw [List.length_append]
          refine grow a2 ?_
          split
          · rw [List.length_append]; exact Nat.add_le_add ((List.length_take_le ..).trans hn.le) this.le
          · exact Nat.zero_le _
        rw [a1, List.range_succ, List.filter_append, List.flatMap_append, List.append_assoc]
        congr 2
        · exact List.flatMap_congr fun q hq => by rw [snoc_get _ _ _ (by simp at hq; omega)]
        · have : (ys ++ [y])[i.val]! = y := by rw [getElem!_pos _ _ (by simp; omega)]; simp [← ly]
          by_cases c : j = i.val
          · simp [c]
          · rw [List.filter_cons_of_pos (by simpa using Ne.symm c), if_pos c, List.filter_nil, List.flatMap_singleton, this]
    · rintro it it' ⟨c, s⟩ e ⟨ys, ly, h0, h1, h2, h3, h4⟩
      simp only [hand_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      rw [show max (0#usize).val ds.len.val = 25 by simp [ld]] at h0 h1 h4
      rw [List.take_of_length_le (by simp [hm, lx])] at h1
      refine ⟨_, rfl, _, h0, h1, h2, rfl, List.ext_getElem (by simpa using h3) fun j a b => ?_⟩
      have hj : j < 25 := by simpa using b
      rw [← getElem!_pos, (h4 j hj).1]; simp
  step with all as ⟨r, c, s, y, e, hr⟩
  rw [e]
  rcases r with _ | a <;> rcases y with b | z <;> first | exact hr.elim | skip
  · simp only [branch_ok, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hr.1, hr.2.2.2, hr.2.1⟩
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨_, rfl, hr⟩

end Refine.PingoHelped.Dealt
