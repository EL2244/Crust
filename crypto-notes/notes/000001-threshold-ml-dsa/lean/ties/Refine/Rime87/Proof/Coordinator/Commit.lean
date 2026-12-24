import Refine.Rime87.Proof.Coordinator.Base
/-! # coordinator.rs: the Commit values and the Reveal requests -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Coord
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

/-- What the lists hold after i values: the parts of each value c m. -/
def Read (c : ℕ → Dig × Masked.Wraps ρ × Dig) (i : ℕ) (all : coordinator.Commits) : Prop :=
  bytes all.cms.val = (List.range i).flatMap (fun m => (c m).1.bytes) ∧ Kept (fun m v => AreWraps v.val (c m).2.1) i all.sws.val ∧
    Kept (fun m v => bytes v.val = (c m).2.2.bytes) i all.next.val
theorem read_commit_spec {row : params.Row} (hr : IsRow row ρ) (j : U16) (b : Slice U8) (all : coordinator.Commits) {i : ℕ} (hi : i < 8)
    (h : all.cms.val.length = 64 * i ∧ all.sws.val.length = i ∧ all.next.val.length = i) : coordinator.read_commit row j b all ⦃ r all' =>
      if b.val.length = 64 + 2560 * ρ.K + 64 then r = .Ok () ∧ ∀ c : Dig × Masked.Wraps ρ × Dig, bytes b.val = commitBytes c →
        bytes all'.cms.val = bytes all.cms.val ++ c.1.bytes ∧ (∃ v, all'.sws.val = all.sws.val ++ [v] ∧ AreWraps v.val c.2.1) ∧
          ∃ v, all'.next.val = all.next.val ++ [v] ∧ bytes v.val = c.2.2.bytes
      else r = .Err (.Party j) ⦄ := by
  obtain ⟨-, -, -, -, k256, -⟩ := sizes ρ hr.mem
  have := big; have hK := hr.attempts; have k6 := hr.level.k
  have l : b.length = b.val.length := rfl
  have s : (64#usize).val = 64 := rfl
  have bad : ∀ {r : pack.Reader}, r.refusal = .Party j → b.val.length ≠ 64 + 2560 * ρ.K + 64 → ∀ {Q : Res Unit → coordinator.Commits → Prop},
      (do let r8 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) (.Err r.refusal)
          ok (r8, all) : Result (Res Unit × coordinator.Commits)) ⦃ r all' =>
        if b.val.length = 64 + 2560 * ρ.K + 64 then Q r all' else r = .Err (.Party j) ⦄ := fun e c Q => by
    rw [Sess.residual, bind_tc_ok, spec_ok]; exact (if_neg c).mpr (by rw [e])
  unfold coordinator.read_commit
  refine spec_bind (reader_new_spec _) fun r ⟨r0, r1⟩ => spec_bind (reader_take_spec r b _ (by omega)) ?_
  rintro ⟨x, r2⟩ ⟨e2, h2⟩
  split_ifs at h2 with c2
  swap
  · rw [h2.1]; exact try_err _ _ (bad r1 (by omega))
  obtain ⟨⟨cm, rfl, hcm⟩, a2⟩ := h2
  refine try_ok _ _ (spec_bind (part_len_at hr) fun n hn => spec_bind (Usize.mul_spec (by rw [hn, hK]; omega)) fun n1 hn1 => ?_)
  rw [hn, hK] at hn1
  refine spec_bind (reader_take_spec r2 b _ (by omega)) ?_
  rintro ⟨x, r4⟩ ⟨e4, h4⟩
  split_ifs at h4 with c4
  swap
  · rw [h4.1]; exact try_err _ _ (bad (e2.trans r1) (by omega))
  obtain ⟨⟨sw, rfl, hsw⟩, a4⟩ := h4
  refine try_ok _ _ (spec_bind (reader_take_spec r4 b _ (by omega)) ?_)
  rintro ⟨x, r6⟩ ⟨e6, h6⟩
  split_ifs at h6 with c6
  swap
  · rw [h6.1]; exact try_err _ _ (bad (e4.trans (e2.trans r1)) (by omega))
  obtain ⟨⟨nx, rfl, hnx⟩, a6⟩ := h6
  refine try_ok _ _ (spec_bind (reader_done_spec r6 b) fun x hx => ?_)
  split_ifs at hx with c7 <;> subst hx
  swap
  · exact try_err _ _ (bad (e6.trans (e4.trans (e2.trans r1))) (by omega))
  have hl : b.val.length = 64 + 2560 * ρ.K + 64 := by omega
  obtain ⟨c, hc⟩ := commitBytes_of (ρ := ρ) (bytes b.val) (by simpa using hl)
  have parts : ∀ c : Dig × Masked.Wraps ρ × Dig, bytes b.val = commitBytes c →
      bytes cm.val = c.1.bytes ∧ bytes sw.val = wraps c.2.1 ∧ bytes nx.val = c.2.2.bytes := fun c e => by
    obtain ⟨p1, p2, p3⟩ := commit_parts c
    rw [← p1, ← p2, ← p3, ← e, hcm, hsw, hnx, a4, a2, r0, hn1]
    simp [bytes_take, bytes_drop]
  refine try_ok _ _ (spec_bind (extend_spec _ _ (by rw [deref_val, hcm]; simp; omega)) fun v hv => ?_)
  rw [bits_at hr, bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by rw [k6, hK]; omega)) fun n3 hn3 =>
    spec_bind (take_wraps _ n3 (by rw [hn3, k6, hK]) c.2.1 (by rw [deref_val, (parts c hc).2.1])) fun w hw =>
    spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v2 h2 => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v3 h3 =>
    (spec_ok _).2 ((if_pos hl).mpr ⟨rfl, fun c' e => ?_⟩)
  obtain ⟨p1, p2, p3⟩ := parts c' e
  exact ⟨by rw [hv, deref_val, bytes_append, p1], ⟨w, h2, wraps_inj (p2.symm.trans (parts c hc).2.1) ▸ hw⟩, nx, h3, p3⟩
theorem read_commits_spec {row : params.Row} (hr : IsRow row ρ) (l : Slice U16) (v : Slice (alloc.vec.Vec U8))
    (hl : l.val.length = ρ.t) (hv : v.val.length = ρ.t) :
    coordinator.read_commits row l v ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ ⦃ r all => ∃ fine w,
      Verdict ρ.t (fun m => (v.val[m]!).val.length = 64 + 2560 * ρ.K + 64) (fun m => .Party l.val[m]!) fine w ∧ if fine then r = .Ok () ∧
        ∀ c : ℕ → Dig × Masked.Wraps ρ × Dig, (∀ m < ρ.t, bytes (v.val[m]!).val = commitBytes (c m)) → Read c ρ.t all else r = .Err w ⦄ := by
  obtain ⟨-, tn, n5, -⟩ := sizes ρ hr.mem
  unfold coordinator.read_commits coordinator.read_commits_loop
  refine spec_bind (try_loop _ _ (fun m => (v.val[m]!).val.length = 64 + 2560 * ρ.K + 64) (fun m => .Party l.val[m]!)
    (fun i (x : coordinator.Commits) => (x.cms.val.length = 64 * i ∧ x.sws.val.length = i ∧ x.next.val.length = i) ∧
      ∀ c : ℕ → Dig × Masked.Wraps ρ × Dig, (∀ m < i, bytes (v.val[m]!).val = commitBytes (c m)) → Read c i x) _ _
      (by simp [Read, Kept]) ?_ ?_ ?_) ?_
  · rintro i it it' s w hi e ⟨h1, h2⟩
    have hi : i.val < ρ.t := by simpa [hl] using hi
    unfold coordinator.read_commits_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, if_true]
    refine spec_bind (slice_index _ i (by omega)) fun j hj => spec_bind (slice_index _ i (by omega)) fun a ha =>
      spec_bind (read_commit_spec hr j _ s (i := i.val) (by omega) h1) ?_
    rintro ⟨x, s'⟩ hx
    rw [deref_val, ha] at hx
    split_ifs at hx with c
    · obtain ⟨rfl, hx⟩ := hx
      refine (spec_ok _).2 (.inl ⟨c, _, rfl, ?_, fun d hd => ?_⟩)
      · obtain ⟨d, hd⟩ := commitBytes_of (ρ := ρ) (bytes (v.val[i.val]!).val) (by simpa using c)
        obtain ⟨p1, ⟨_, p2, -⟩, _, p3, -⟩ := hx d hd
        have := congrArg List.length p1
        simp at this
        simp [p2, p3]; omega
      · obtain ⟨p1, ⟨_, p2, q2⟩, _, p3, q3⟩ := hx (d i.val) (hd _ (by omega))
        obtain ⟨u1, u2, u3⟩ := h2 d fun m hm => hd m (by omega)
        exact ⟨by rw [p1, u1, List.range_succ, List.flatMap_append]; simp, p2 ▸ u2.push q2, p3 ▸ u3.push q3⟩
    · subst hx hj; exact (spec_ok _).2 (.inr ⟨c, _, rfl⟩)
  · intro i it it' s w e
    unfold coordinator.read_commits_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro it it' ⟨s, f, w⟩ e
    unfold coordinator.read_commits_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro ⟨s, f, w⟩ ⟨a, b⟩
    have e : (Slice.len l).val = ρ.t := by simpa using hl
    rw [e] at a b
    cases f
    · exact (spec_ok _).2 ⟨_, w, a, by simp⟩
    · exact (spec_ok _).2 ⟨_, w, a, by simpa using (b rfl).2⟩
theorem sum_of_spec {K n : ℕ} (sws : Slice (alloc.vec.Vec Poly)) (count : Usize) (hc : count.val = 8 * K) (x : ℕ → Fin K → Wrap 1)
    (h : Kept (fun m v => AreWraps v.val (x m)) n sws.val) :
    coordinator.sum_of sws 10#u32 count ⦃ r => AreWraps r.val (∑ m ∈ Finset.range n, x m) ⦄ := by
  unfold coordinator.sum_of coordinator.sum_of_loop
  refine spec_bind (zeros_spec count) fun z ⟨z1, z2⟩ => index_loop _ (fun i (s : alloc.vec.Vec Poly) => AreWraps s.val (∑ m ∈ Finset.range i, x m))
    _ _ _ _ (by simp) ⟨z1.trans hc, fun k i => ?_⟩ ?_ ?_
  · have := k.isLt; have := i.isLt
    rw [z2 _ (by omega)]; simp
  · intro i it it' s hi e hs
    have hi : i.val < n := by simpa [h.1] using hi
    unfold coordinator.sum_of_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (slice_index _ i (by rw [h.1]; exact hi)) fun a ha =>
      spec_bind (add_wraps (x := x i.val) _ s.slice (by rw [deref_val, ha]; exact h.2 _ hi) hs) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Finset.sum_range_succ]; exact hr
  · intro it it' s e hs
    unfold coordinator.sum_of_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h.1] using hs⟩

variable {y : group.Group} {g : Group (G φ κ)} {x : coordinator.Session} {t : Desk φ κ}
theorem ready_at (h : IsDesk O g x t) (hg : dig y.gid = g.gid) (k : U8) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.ready_for x y k (Slice.len v) =
    ok (if t.stage ≠ k.val ∨ v.length ≠ ρ.t then .Err .Refused else .Ok ()) := by
  rw [ready_for_eq, if_pos (h.gid.trans hg.symm), ready_spec, h.stage, parties_len h.members]; rfl
theorem range_members (S : SignerSet (G φ κ)) {β : Type} (f : Fin ρ.n → List β) (d : Fin ρ.n) :
    (List.range ρ.t).flatMap (fun m => f ((listOf S.1).getD m d)) = (listOf S.1).flatMap f := by
  rw [← count S, ← List.flatMap_map (g := f)]
  congr 1
  exact List.ext_getElem (by simp) fun m h1 h2 => by rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem]
theorem committed_spec (hr : IsRow y.row ρ) (hg : dig y.gid = g.gid) (R : Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.committed x y v ⦃ r x' =>
    AtStage R g t 0 v r x' (fun _ b => ∃ c : Dig × Masked.Wraps ρ × Dig, b = commitBytes c)
      (∀ c : Fin ρ.n → Dig × Masked.Wraps ρ × Dig, (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = commitBytes (c j)) →
        Gives r (fun out => Each out.val (listOf t.S.1) fun j => (c j).2.2.bytes) ∧
          R.desk g x' { t with stage := 1, cm := fun j => (c j).1, sw := fun j => (c j).2.1 }) ⦄ := by
  obtain ⟨t2, tn, -, -, k256, -⟩ := sizes ρ hr.mem
  have := big; have hK := hr.attempts; have k6 := hr.level.k
  unfold coordinator.Session.committed AtStage
  rw [hR]
  dsimp only
  rw [ready_at h hg, bind_tc_ok]
  by_cases c0 : t.stage ≠ 0 ∨ v.length ≠ ρ.t
  · rw [if_pos (by exact c0)]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact (if_pos c0).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by exact c0)]
  simp only [if_neg c0]
  obtain ⟨s0, hv⟩ : t.stage = 0 ∧ v.val.length = ρ.t := by simpa using c0
  refine try_ok _ _ (spec_bind (read_commits_spec hr _ v (by rw [deref_val, parties_len h.members]) hv) ?_)
  rintro ⟨r, all⟩ ⟨fine, w, hw, ha⟩
  rw [deref_val] at hw
  refine Rime.Tie.Heard.heard_bind ?_
  rw [hw.judging h.members fun m hm => by
    rw [entry_at hv hm, not_not]
    exact ⟨fun e => commitBytes_of _ (by simpa using e), fun ⟨c, e⟩ => by simpa using congrArg List.length e⟩]
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_pos rfl] at ha
  rw [Verdict, if_pos rfl] at hw
  obtain ⟨rfl, ha⟩ := ha
  have d : Fin ρ.n := ⟨0, by omega⟩
  choose c₀ hc₀ using fun m (hm : m < ρ.t) => commitBytes_of (ρ := ρ) (bytes (v.val[m]!).val) (by simpa using hw m hm)
  have a₀ := ha (fun m => if hm : m < ρ.t then c₀ m hm else 0) fun m hm => by rw [dif_pos hm]; exact hc₀ m hm
  refine try_ok _ _ ?_
  dsimp only
  rw [bits_at hr, bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by rw [k6, hK]; omega)) fun n hn =>
    spec_bind (sum_of_spec _ n (by rw [hn, k6, hK]) _ (by rw [deref_val]; exact a₀.2.1)) fun s hs =>
    spec_bind (put_wraps _ (by rw [deref_val]; exact hs) k256) fun sum hsum => (spec_ok _).2 fun c hc => ?_
  have e (m) (hm : m < (listOf t.S.1).length) : bytes (v.val[m]!).val = commitBytes (c (listOf t.S.1)[m]) :=
    (entry_at hv hm).symm.trans (hc _ (mem_at hm))
  obtain ⟨a1, a2, a3⟩ := ha (fun m => c ((listOf t.S.1).getD m d)) fun m hm => by
    rw [List.getD_eq_getElem _ _ (count t.S ▸ hm)]; exact e m _
  have at' (m) (hm : m < (listOf t.S.1).length) : (listOf t.S.1).getD m d = (listOf t.S.1)[m] := List.getD_eq_getElem _ _ hm
  refine ⟨⟨_, rfl, map_eq a3.1 fun m hm => by rw [← at' m hm]; exact a3.2 m (count t.S ▸ hm)⟩,
    rfl, fun _ => h.want (by omega), h.bound, h.gid, h.set, h.members, h.handles, ⟨h.made.1, fun _ => h.made.2 (by omega)⟩,
    ⟨h.passed.1, fun _ => h.passed.2 (by omega)⟩, fun _ => ⟨?_, ?_, a2.1, fun m hm => ?_⟩, by simp, by simp⟩
  · exact a1.trans ((range_members t.S (fun j => (c j).1.bytes) d).trans (members_eq _ _).symm)
  · rw [hsum, Desk.sum, ← sum_list]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm := Finset.mem_range.1 hm
    have hm' : m < (listOf t.S.1).length := count t.S ▸ hm
    have := (hc₀ m hm).symm.trans (e m hm')
    dsimp only
    rw [dif_pos hm, List.getElem?_eq_getElem hm']
    exact wraps_inj ((commit_parts _).2.1.symm.trans (this ▸ (commit_parts _).2.1))
  · rw [← at' m hm]; exact a2.2 m (count t.S ▸ hm)

theorem reveal_spec (hρ : ρ ∈ served) (h : IsDesk O g x t) (ctx msg : Slice U8) (hm : Room msg.length) :
    coordinator.Session.reveal x ctx msg ⦃ r x' => if 255 < ctx.length ∨ t.stage ≠ 1 then Refuses r .refused ∧ IsDesk O g x' t else
      Gives r (fun out => Each out.val (listOf t.S.1) fun j => revealBytes (t.hd j) t.S t.cm t.sum (bytes ctx.val) (bytes msg.val)) ∧
        IsDesk O g x' { t with stage := 2, ctx := bytes ctx.val, msg := bytes msg.val } ⦄ := by
  obtain ⟨-, tn, n5, -, k256, -⟩ := sizes ρ hρ
  unfold coordinator.Session.reveal
  dsimp only
  by_cases c : 255 < ctx.length
  · rw [if_pos (by scalar_tac), spec_ok]; exact (if_pos (.inl c)).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by scalar_tac), ready_spec, bind_tc_ok, h.stage]
  by_cases s1 : t.stage = 1
  swap
  · rw [if_pos (.inl (by exact s1))]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact (if_pos (.inr s1)).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by simp [s1])]
  simp only [if_neg (not_or.2 ⟨c, not_not.2 s1⟩)]
  obtain ⟨c1, c2, c3, c4⟩ := h.commits s1.ge
  have l1 : x.cms.val.length = 64 * ρ.t := by rw [of_bytes c1, members_eq, row_length, count]
  have l2 : x.sum.val.length = 2560 * ρ.K := by rw [of_bytes c2, wraps_length]
  have l3 : ctx.val.length ≤ 255 := not_lt.1 c
  have l4 : msg.val.length + 2 ^ 22 ≤ Usize.max := hm
  refine try_ok _ _ (spec_bind (to_vec_spec ctx) fun v hv => spec_bind (to_vec_spec msg) fun v1 hv1 => ?_)
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (pack_join_spec _ _ (by simp; omega)) fun t0 h0 => ?_
  have e0 : t0.val.length = 2 + 64 * ρ.t := by simp [h0, l1]
  refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun t1 h1 => ?_
  have e1 : t1.val.length = 2 + 64 * ρ.t + 2560 * ρ.K := by simp [h1, e0, l2]
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun t2 h2 => spec_bind (extend_spec _ _ (by simp [h2]; omega)) fun t3 h3 =>
    spec_bind (extend_spec _ _ (by simp [h3, h2]; omega)) fun t4 h4 =>
    spec_bind (addressed_spec _ _ (by simp [h4, h3, h2]; omega)) fun out ho => (spec_ok _).2 ⟨⟨_, rfl, ?_⟩,
      rfl, fun _ => h.want (by omega), h.bound, h.gid, h.set, h.members, h.handles, ⟨h.made.1, fun _ => h.made.2 (by omega)⟩,
      ⟨h.passed.1, fun _ => h.passed.2 (by omega)⟩, fun _ => ⟨c1, c2, c3, c4⟩,
      fun _ => ⟨by rw [hv], by rw [hv1], by simp; omega, by simpa using hm⟩, by simp⟩
  have b : byte (UScalar.cast .U8 (Slice.len ctx)) = .ofNat 256 (bytes ctx.val).length := Fin.ext (by simp [UScalar.cast_val_eq])
  show owned out.val = _
  rw [ho, deref_val, deref_val, show (fun a : Array U8 64#usize => bytes a.val ++ bytes t4.val) = (· ++ bytes t4.val) ∘ (bytes ·.val) from rfl,
    ← List.map_map, h.handles, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp, revealBytes, h4, h3, h2, h1, h0, deref_val, bytes_append, bytes_cons, to_slice_val, u16_to_le,
    c1, c2, b, le16_eq, show x.s.val = _ from h.set, List.append_assoc, List.cons_append, List.nil_append]
end Rime.Mldsa87.MaskedForm.Tie.Coord
