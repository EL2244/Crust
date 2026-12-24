import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundReply
open Common _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills)
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G} {n : ℕ} {fl : wire.Field} {f : MoulinMajority.Field G}
variable {F : coordinator.Round} {M : Round G} {b : Board G}

theorem zip_succ {ι : Type} {l : List ι} {k} (h : k < l.length) : l.zipIdx.take (k + 1) = l.zipIdx.take k ++ [(l[k], k)] := by
  rw [List.take_add_one, List.getElem?_zipIdx, List.getElem?_eq_getElem h]; simp
theorem clear_le (ok : Packed.Ok t) (x m) : (clearPacked b t x m).length ≤ 2 ^ 42 := by
  unfold clearPacked; split_ifs with e
  · have := shown_small ok (m := m) (by omega) (by omega); have := size_one_le (false, t.slots * openedIn t m); rw [plen]; dsimp only at this; omega
  · exact Nat.zero_le _
variable [X : MoulinMajority.Rust.Ext]
theorem reply_any (h : QuorumFits c t) (e : RoundAt c t F M) (full : M.Full t) (word : M.b.Worded t) {k} (a : k < F.fields.val.length) (hk : k < M.b.fields.length)
    {g} (hg : GatheredIs t M k g M.b.fields[k]) (cm : alloc.vec.Vec U8) (hc : cm.val.length < 2 ^ 49) {P : Slice (alloc.vec.Vec U8)} {pv : Party G → Bytes}
    (hP : owned P.val = t.partyList.map pv) (s : ∀ j, (pv j).length < 2 ^ 49) :
    Gathered.reply g F.fields.val[k] c cm P ⦃ r cm' P' => if M.b.fields[k] = .packed 3 → M.b.Squared t M.m then ∃ hd, r = .Ok hd ∧
      owned hd.val = heldC F.fields.val M.b t M.m (M.b.fields[k], k) ∧ bytes cm'.val = bytes cm.val ++ comF M.b t M.m (M.b.fields[k], k) ∧
      (comF M.b t M.m (M.b.fields[k], k)).length ≤ 2 ^ 42 ∧ owned P'.val = t.partyList.map fun j => pv j ++ ownF M.b t M.m j (M.b.fields[k], k) else ∃ x, r = .Err x ⦄ := by
  have st := stands_at e.fields a hk
  have tb := (List.forall₂_iff_get.1 e.tabled).2 k a hk
  have fk := List.getElem?_eq_getElem hk
  simp only [List.get_eq_getElem] at tb
  generalize M.b.fields[k] = f at st tb fk hg ⊢
  by_cases q : ∃ m, f = .packed m
  · obtain ⟨m, rfl⟩ := q
    refine spec_mono (reply_packed h st tb full word (List.mem_of_getElem? fk) hg cm hc hP s) ?_
    rintro ⟨r, cm', P'⟩ u
    simp only [uncurry', Field.packed.injEq] at u ⊢
    split_ifs at u ⊢
    · obtain ⟨hd, a1, a2, a3, a4⟩ := u
      exact ⟨hd, a1, by rw [a2, heldC, List.getElem?_eq_getElem a]; rfl, a3, clear_le (Out.packed_ok h st.formal.1) _ _, by simpa [ownF, Field.sources] using a4⟩
    · exact u
  push Not at q
  refine spec_mono (reply_spec h e full word q st fk hg cm hc hP s) ?_
  rintro ⟨r, cm', P'⟩ u
  simp only [uncurry'] at u ⊢
  rw [if_pos fun z => (q 3 z).elim, show heldC F.fields.val M.b t M.m (f, k) = heldF M.b t M.m (f, k) by cases f <;> first | rfl | exact (q _ rfl).elim]
  exact u
theorem replies_at (h : QuorumFits c t) (e : RoundAt c t F M) (full : M.Full t) (word : M.b.Worded t) (n : Usize) :
    F.replies n ⦃ r => if M.b.Squared t M.m then ∃ y rs, r = .Ok (y, rs) ∧ bytes y.common.val.val = M.b.fields.zipIdx.flatMap (comF M.b t M.m) ∧
      y.held.val.map (owned ·.val) = M.b.fields.zipIdx.map (heldC F.fields.val M.b t M.m) ∧ y.common.val.val.length ≤ 2 ^ 44 ∧
      rs.val.map replyOf = t.partyList.map fun j => if j ∈ M.b.readers t then (bytes y.common.val.val, M.b.own t M.m j, n.val) else ([], [], n.val)
      else ∃ x, r = .Err x ⦄ := by
  have l := e.fields.length_eq
  have few := e.few
  have le := olds_le h
  have ec := e.group
  have fo := formal_of e
  have last (cm : alloc.vec.Vec U8) (P' : alloc.vec.Vec (alloc.vec.Vec U8))
      (a2 : owned P'.val = t.partyList.map (M.b.own t M.m ·)) (r : core.ops.range.Range Usize) (er : Spans t r (M.b.readers t)) :
      Round.replies_loop0_loop0 ⟨0#usize, P'.len⟩ n P' ⟨cm⟩ r (alloc.vec.Vec.new _) ⦃ rs =>
      rs.val.map replyOf = t.partyList.map fun j => if j ∈ M.b.readers t then (bytes cm.val, M.b.own t M.m j, n.val) else ([], [], n.val) ⦄ := by
    have pl : P'.val.length = t.partyList.length := by simpa [owned] using congrArg List.length a2
    unfold Round.replies_loop0_loop0
    refine span_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec link.Reply) =>
      (x.1.val.length = t.partyList.length ∧ ∀ i, k ≤ i → x.1.val[i]? = P'.val[i]?) ∧
      x.2.val.map replyOf = (t.partyList.take k).map fun j => if j ∈ M.b.readers t then (bytes cm.val, M.b.own t M.m j, n.val) else ([], [], n.val)) _ _ _ _ (by simp) (by simp [pl])
      (fun k it it' ⟨y, rs⟩ _ hk en ⟨⟨y1, y2⟩, r1⟩ => ?_) fun it ⟨y, rs⟩ en I => ?_
    · have hk : k.val < t.partyList.length := by simpa [pl] using hk
      have rd := Spans.mem er (at_of hk)
      simp only [Round.replies_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index, core.mem.replace,
        alloc.sync.Arc.Insts.CoreCloneClone.clone, blank, alloc.sync.Arc.new]
      dsimp only at y1 y2 r1
      have : rs.val.length ≤ 128 := by have := congrArg List.length r1; simp at this; omega
      by_cases u : t.partyList[k.val] ∈ M.b.readers t
      swap
      · have out : ∀ rs' : alloc.vec.Vec link.Reply, rs'.val = rs.val ++ [⟨⟨alloc.vec.Vec.new U8⟩, alloc.vec.Vec.new U8, n⟩] → rs'.val.map replyOf =
            (t.partyList.take (k.val + 1)).map fun j => if j ∈ M.b.readers t then (bytes cm.val, M.b.own t M.m j, n.val) else ([], [], n.val) := fun rs' ers => by
          rw [ers, List.map_append, r1, List.take_add_one, List.getElem?_eq_getElem hk, List.map_append]; simp [replyOf, u]
        split_ifs with c1 c2
        · step as ⟨rs', ers⟩; exact ⟨y1, fun i hi => y2 i (by omega), out _ ers⟩
        · step as ⟨rs', ers⟩; exact ⟨y1, fun i hi => y2 i (by omega), out _ ers⟩
        · exact (u (rd.2 ⟨by scalar_tac, by scalar_tac⟩)).elim
      have := rd.1 u
      rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
      step as ⟨v, back, ev, eb⟩
      step as ⟨rs', ers⟩
      refine ⟨by simp [eb, y1], fun i hi => by rw [← y2 i (by omega)]; simp [eb, List.getElem?_set_ne (show k.val ≠ i by omega)], ?_⟩
      have : bytes v.val = M.b.own t M.m t.partyList[k.val] := by
        have u := congrArg (·[k.val]?) a2
        have w := y2 k.val le_rfl
        simp only [owned, List.getElem?_map, ← w, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (show k.val < y.val.length by omega)] at u
        simpa [ev] using u
      rw [ers, List.map_append, r1, List.take_add_one, List.getElem?_eq_getElem hk, List.map_append]
      simp [replyOf, this, u]
    · simp only [Round.replies_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 (by simpa [pl] using I.2)
  unfold Round.replies
  step with rooms_spec h e false as ⟨P, eP⟩
  unfold Round.replies_loop0
  refine span_loop _ (fun k (r : alloc.vec.Vec Gathered × alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8))) =>
    let Z := M.b.fields.zipIdx.take k
    (r.1.val.length = M.b.fields.length ∧ ∀ i, k ≤ i → r.1.val[i]? = F.gathered.val[i]?) ∧
    (bytes r.2.1.val = Z.flatMap (comF M.b t M.m) ∧ r.2.1.val.length ≤ k * 2 ^ 42) ∧
    (owned r.2.2.1.val = t.partyList.map (fun j => Z.flatMap (ownF M.b t M.m j)) ∧ ∀ j, (Z.flatMap (ownF M.b t M.m j)).length ≤ k * 2 ^ 42) ∧
    r.2.2.2.val.map (owned ·.val) = Z.map (heldC F.fields.val M.b t M.m) ∧ (Field.packed 3 ∈ M.b.fields.take k → M.b.Squared t M.m)) _ _ _ _ (by simp) (by simp [e.count, eP])
    (fun k it it' ⟨gs, cm, P', hd⟩ _ hk en ⟨⟨g1, g2⟩, ⟨c1, c2⟩, ⟨p1, p2⟩, h1, sq⟩ => ?_) fun it ⟨gs, cm, P', hd⟩ en ⟨_, ⟨c1, c2⟩, ⟨p1, _⟩, h1, sq⟩ => ?_
  · simp only [Round.replies_loop0.body, en, bind_tc_ok, uncurry_apply_pair, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.index_mut_slice_index,
      core.mem.replace, alloc.vec.Vec.deref_mut, Std.lift, ec]
    dsimp only at g1 g2 c1 c2 p1 p2 h1
    have hk : k.val < M.b.fields.length := by simpa [l] using hk
    have st := stands_at e.fields (show k.val < _ by omega) hk
    have fk := List.getElem?_eq_getElem hk
    have hl : hd.val.length ≤ 4 := by have := congrArg List.length h1; simp at this; omega
    step as ⟨g, back, eg, eb⟩
    step as ⟨fl, efl⟩
    subst efl
    refine spec_bind (reply_any h e full word (by omega) hk (e.gathered k.val g _ (by rw [← g2 _ le_rfl, eg]; simp) fk) cm (by omega) (P := P'.slice) p1
      (fun j => by have := p2 j; omega)) ?_
    rintro ⟨r0, cm', s⟩ u
    simp only [uncurry', uncurry_apply_pair] at u ⊢
    split_ifs at u with q
    swap
    · obtain ⟨x, rfl⟩ := u
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame, spec_ok]
      rw [if_neg fun z => q fun _ => z]; exact ⟨_, rfl⟩
    obtain ⟨v, er0, a1, a2, a3, a4⟩ := u
    simp only [er0, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨hd', ehd⟩
    rw [zip_succ hk]
    simp only [List.flatMap_append, List.map_append, List.flatMap_singleton, List.map_singleton, List.length_append]
    refine ⟨by simp [eb, g1], fun i hi => by rw [← g2 i (by omega)]; simp [eb, List.getElem?_set_ne (show k.val ≠ i by omega)],
      by rw [a2, c1], by rw [← bytes_length, a2, List.length_append, bytes_length]; omega, a4, fun j => ?_, by rw [ehd, List.map_append, h1, ← a1]; rfl,
      fun u => by rw [List.take_add_one, fk, List.mem_append] at u; exact u.elim sq fun u => q (List.mem_singleton.1 u).symm⟩
    have := ownF_le (j := j) e full st h fk fun w x u => u ▸ word.2.2.1 w x (u ▸ List.getElem_mem hk)
    have := p2 j
    omega
  · simp only [Round.replies_loop0.body, en, bind_tc_ok, uncurry_apply_pair, alloc.sync.Arc.new, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, ec]
    rw [List.take_of_length_le (by simp [l])] at c1 p1 h1 sq
    step with Out.readers h F.fields.deref (by simpa using e.fields) (by simpa using e.reads) as ⟨sd, es⟩
    step with Out.places h sd as ⟨r, er⟩
    step with last cm P' (by simpa [own_eq fo] using p1) r (es ▸ er) as ⟨rs, ers⟩
    rw [if_pos (show M.b.Squared t M.m from fun u => sq u u)]
    exact ⟨_, _, rfl, c1, h1, c2.trans (by simp; omega), ers⟩
theorem strings_spec (h : QuorumFits c t) (e : RoundAt c t F M) (full : M.Full t) (n1 : M.b.n = 1) :
    F.strings ⦃ r => owned r.val = t.partyList.map fun j => M.b.own t M.m j (· matches .deal _ | .packed _) ⦄ := by
  have l := e.fields.length_eq
  have few := e.few
  have ec := e.group
  unfold Round.strings Round.strings_loop
  step with rooms_spec h e true as ⟨P, eP⟩
  let o (j : Party G) (y : MoulinMajority.Field G × ℕ) := if y.1 matches .deal _ | .packed _ then ownF M.b t M.m j y else []
  refine span_loop _ (fun k (r : alloc.vec.Vec Gathered × alloc.vec.Vec (alloc.vec.Vec U8)) => let Z := M.b.fields.zipIdx.take k
    (r.1.val.length = M.b.fields.length ∧ ∀ i, k ≤ i → r.1.val[i]? = F.gathered.val[i]?) ∧
    owned r.2.val = t.partyList.map (fun j => Z.flatMap (o j)) ∧ ∀ j, (Z.flatMap (o j)).length ≤ k * 2 ^ 42) _ _ _ _ (by simp) (by simp [e.count, eP])
    (fun k it it' ⟨gs, P'⟩ _ hk en ⟨⟨g1, g2⟩, p1, p2⟩ => ?_) fun it ⟨gs, P'⟩ en ⟨_, p1, _⟩ => ?_
  · simp only [Round.strings_loop.body, en, bind_tc_ok, uncurry_apply_pair, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.index_mut_slice_index,
      core.mem.replace, alloc.vec.Vec.deref_mut, Std.lift, ec]
    dsimp only at g1 g2 p1 p2
    have hk : k.val < M.b.fields.length := by simpa [l] using hk
    have st := stands_at e.fields (show k.val < _ by omega) hk
    have fk := List.getElem?_eq_getElem hk
    step as ⟨g, back, eg, eb⟩
    step as ⟨fl, efl⟩
    have hg := e.gathered k.val g _ (by rw [← g2 _ le_rfl, eg]; simp) fk
    have gs' (z) : (back z).val.length = M.b.fields.length ∧ ∀ i, k.val + 1 ≤ i → (back z).val[i]? = F.gathered.val[i]? :=
      ⟨by simp [eb, g1], fun i hi => by rw [← g2 i (by omega)]; simp [eb, List.getElem?_set_ne (show k.val ≠ i by omega)]⟩
    rw [efl, route_of st.is, bind_tc_ok, zip_succ hk]
    simp only [List.flatMap_append, List.flatMap_singleton, List.length_append]
    have tb := (List.forall₂_iff_get.1 e.tabled).2 k.val (by omega) hk
    simp only [List.get_eq_getElem] at tb
    generalize M.b.fields[k.val] = f at st fk hg tb
    by_cases q : ∃ m, f = .packed m
    · obtain ⟨m, rfl⟩ := q
      obtain rfl : m = 2 := st.is.2.2.2.1.trans (by rw [n1])
      obtain ⟨D, rfl, hD⟩ := hg
      obtain ⟨-, y, ey, dy⟩ := tb
      simp only [routeFor, if_true]
      step as ⟨f1, e1⟩
      have ey : f1.packing.val.deals = some y := e1 ▸ ey
      simp only [ey]
      step with again_packed h st full dy hD (P := P'.slice) p1 (fun j => by have := p2 j; omega) as ⟨s, a3⟩
      refine ⟨(gs' _).1, (gs' _).2, a3.trans (List.map_congr_left fun j _ => congrArg _ (List.append_nil _).symm), fun j => ?_⟩
      have := ownF_le (j := j) e full st h fk nofun
      have := p2 j
      rw [show o j (.packed 2, k.val) = ownF M.b t M.m j (.packed 2, k.val) from rfl]; omega
    by_cases d : ∃ b, f = .deal b
    · obtain ⟨b, rfl⟩ := d
      obtain ⟨E, rfl, hE⟩ := hg
      simp only [routeFor]
      step as ⟨f1, e1⟩
      step with hand_out_spec (f := .deal b) h (e1 ▸ st) trivial (full_fills e full fk) E hE (alloc.vec.Vec.new U8) (by simp) (P := P'.slice) p1
        (fun j => by have := p2 j; omega) as ⟨_, _, s, _, _, a3⟩
      refine ⟨(gs' _).1, (gs' _).2, a3, fun j => ?_⟩
      have := ownF_le (j := j) e full st h fk nofun
      have := p2 j
      rw [show o j (.deal b, k.val) = ownF M.b t M.m j (.deal b, k.val) from rfl]; omega
    · have z (j) : o j (f, k.val) = [] := by cases f <;> first | rfl | exact (d ⟨_, rfl⟩).elim | exact (q ⟨_, rfl⟩).elim
      simp only [z, List.append_nil, List.length_nil]
      have fin (j) : ((M.b.fields.zipIdx.take k.val).flatMap (o j)).length + 0 ≤ (k.val + 1) * 2 ^ 42 :=
        (p2 j).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      cases g <;> cases f <;> first | exact (d ⟨_, rfl⟩).elim | exact (q ⟨_, rfl⟩).elim | exact st.formal.elim | exact (spec_ok _).2 ⟨rfl, (gs' _).1, (gs' _).2, p1, fin⟩ |
        (simp only [routeFor]; cases M.b.summed <;> exact (spec_ok _).2 ⟨rfl, (gs' _).1, (gs' _).2, p1, fin⟩)
  · simp only [Round.strings_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [l])] at p1
    refine (spec_ok _).2 (p1.trans (List.map_congr_left fun j _ => ?_))
    rw [own_eq (formal_of e)]
end Refine.MoulinMajorityFull.Coordinator.Cf
