import Refine.Rime.Proof.Coordinator
import Refine.Rime.Proof.Gated.Gates
/-! # Bound sessions: the calls of the coordinator meet their claims -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form] [Gates]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Encoding Sess Coord
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {y : group.Group} {g : Group (G φ κ)} {x : coordinator.Session} {t : Desk φ κ}

theorem on (h : IsDesk O g x t) : x.bound = true := h.bound.trans Gates.on
omit [Form] [Gates] in
/-- A call that meets Q a under each a with P, of which there is one, meets them all. -/
theorem spec_all {α β : Type} {m : Result α} {P : β → Prop} {Q : β → α → Prop} (h : ∃ a, P a) (h' : ∀ a, P a → m ⦃ Q a ⦄) :
    m ⦃ r => ∀ a, P a → Q a r ⦄ := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨r, e, -⟩ := spec_imp_exists (h' a ha)
  rw [e, spec_ok]
  exact fun b hb => by have := h' b hb; rwa [e, spec_ok] at this
theorem binding_spec (hρ : ρ ∈ served) (s : U16) (S : SignerSet (G φ κ)) (hd : Fin ρ.n → Dig) (v : Slice (Array U8 64#usize))
    (hs : s.val = setNo S.1) (hv : v.val.map (bytes ·.val) = (listOf S.1).map fun j => (hd j).bytes) : coordinator.binding true s v ⦃ r =>
      bytes r.val = le16 (setNo S.1) ++ members S.1 (hd ·) ∧ r.val.length ≤ 2 ^ 20 ⦄ := by
  obtain ⟨t2, tn, n5, -⟩ := sizes ρ hρ
  have := big; have ct := count S
  have lv : v.val.length = ρ.t := by simpa [S.2] using congrArg List.length hv
  unfold coordinator.binding coordinator.put_handles coordinator.put_handles_loop
  simp only [if_true, Std.lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun out ho => ?_
  have eo : bytes out.val = le16 (setNo S.1) := by rw [ho, le16_eq, ← hs, ← u16_to_le]; simp
  refine index_loop _ (fun i (u : alloc.vec.Vec U8) => u.val.length = 2 + 64 * i ∧
    bytes u.val = le16 (setNo S.1) ++ ((listOf S.1).take i).flatMap fun j => (hd j).bytes) _ _ _ _ (by simp)
    ⟨(of_bytes eo).trans rfl, by simpa using eo⟩ ?_ ?_
  · rintro i it it' u hi e ⟨l, hu⟩
    have hi : i.val < (listOf S.1).length := by simp at hi; omega
    unfold coordinator.put_handles_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (slice_index _ i (by omega)) fun a ha => spec_bind (extend_spec _ _ (by simp; omega)) fun u' h' =>
      (spec_ok _).2 ⟨_, rfl, by simp [h']; omega, ?_⟩
    rw [take_next hi, List.flatMap_append, ← List.append_assoc, ← hu, h', bytes_append, to_slice_val, ha, map_at hv hi, List.flatMap_singleton]
  · rintro it it' u e ⟨l, hu⟩
    unfold coordinator.put_handles_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [ct, ← lv]; simp), ← members_eq] at hu, by simp [lv] at l; omega⟩
theorem seeds_any (hρ : ρ ∈ served) {S : SignerSet (G φ κ)} {v : Slice (alloc.vec.Vec U8)} {w} (h : Are S v.val (clearBytes S w)) :
    coordinator.seeds_of v ⦃ r => bytes r.val = (listOf S.1).flatMap fun j => (cleared S w j).bytes ⦄ := by
  obtain ⟨t2, tn, n5, -⟩ := sizes ρ hρ
  have := big; have ct := count S; have h1 := h.1
  unfold coordinator.seeds_of coordinator.seeds_of_loop
  refine index_loop _ (fun i (s : alloc.vec.Vec U8) => bytes s.val = ((listOf S.1).take i).flatMap fun j => (cleared S w j).bytes)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < (listOf S.1).length := by simp at hi; omega
    unfold coordinator.seeds_of_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index _ i (by omega)) fun a ha => ?_
    have ea : bytes a.val = clearBytes S w (listOf S.1)[i.val] := ha ▸ h.2 _ hi
    have la : a.val.length = 48 + 32 * (ρ.t - 1) := by rw [of_bytes ea, clear_length (mem_at hi)]
    have ls : s.val.length ≤ 48 * 5 := by rw [of_bytes hs, row_length, List.length_take]; omega
    step as ⟨p, hp, lp⟩
    refine spec_bind (extend_spec _ _ (by simp at lp; omega)) fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [take_next hi, List.flatMap_append, ← hs, h', bytes_append, hp, List.slice, List.drop_zero, bytes_take, ea, List.flatMap_singleton]
    exact congrArg _ (List.take_left' (length_B _))
  · intro it it' s e hs
    unfold coordinator.seeds_of_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [ct, ← h1]; simp)] at hs⟩
theorem clear_all_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (s1 : 1 ≤ t.stage) {v : Slice (alloc.vec.Vec U8)} {w}
    (hv : Are t.S v.val (clearBytes t.S w)) : coordinator.Session.open_clear x y v ⦃ r =>
      if ∃ j ∈ t.S.1, (hs O (.commit g.gid j (cleared t.S w j))).1 ≠ t.cm j then ∃ e, r = .Err e else
        ∃ p out, r = .Ok (p, out) ∧ ArePads g O p.val (listOf t.S.1) (cleared t.S w) ∧
          Each out.val (listOf t.S.1) fun j => signRequest j (t.hd j) t.S (cleared t.S w) (tagsFor w j) ⦄ := by
  have hρ := hy.row.mem
  obtain ⟨t2, tn, n5, -⟩ := sizes ρ hρ
  have := big; have ct := count t.S; have lm := parties_len h.members
  have len : coordinator.Session.reveal_len x ⦃ r => r.val = 48 + 32 * (ρ.t - 1) ⦄ := by
    unfold coordinator.Session.reveal_len
    rw [on h]
    refine spec_bind (Usize.sub_spec (by simp; omega)) fun a ha => spec_bind (Usize.mul_spec (by simp at ha ⊢; omega)) fun c hc => ?_
    have e : c.val = 32 * (ρ.t - 1) := by simp at ha hc; omega
    have z := from_bool true
    simp only [Std.lift, bind_tc_ok]
    exact spec_bind (Usize.mul_spec (by rw [z, e]; simp; omega)) fun d hd => spec_mono (Usize.add_spec (by simp [hd, z, e]; omega)) fun r hr => by
      simp [hr, hd, z, e]
  have ent (m) (hm : m < (listOf t.S.1).length) : entry v.val (listOf t.S.1) (listOf t.S.1)[m] = clearBytes t.S w (listOf t.S.1)[m] :=
    (entry_at hv.1 hm).trans (hv.2 m hm)
  have sd (m) (hm : m < (listOf t.S.1).length) : fix 48 (entry v.val (listOf t.S.1) (listOf t.S.1)[m]) = cleared t.S w (listOf t.S.1)[m] := by
    rw [ent m hm]; exact fix_append _ _
  unfold coordinator.Session.open_clear
  refine spec_bind (pads_any hX hy h s1 len (by omega) v hv.1) ?_
  rintro r ⟨fine, e, hw, ha⟩
  unfold Coord.Verdict at hw
  cases fine
  · subst ha
    obtain ⟨m, hm, bad, -⟩ := (if_neg Bool.false_ne_true).mp hw
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, spec_ok]
    refine (if_pos ⟨_, mem_at (ct ▸ hm), fun a => bad fun hm' => ⟨by rw [ent m hm', clear_length (mem_at hm')], ?_⟩⟩).mpr ⟨_, rfl⟩
    beta_reduce; rw [sd m hm']; exact a
  obtain ⟨pads, rfl, hp⟩ := (if_pos rfl).mp ha
  have good : ¬ ∃ j ∈ t.S.1, (hs O (.commit g.gid j (cleared t.S w j))).1 ≠ t.cm j := by
    rintro ⟨j, hj, bad⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
    have := ((if_pos rfl).mp hw m (ct ▸ hm) hm).2
    beta_reduce at this; rw [sd m hm] at this; exact bad this
  refine try_ok _ _ (spec_bind (seeds_any hρ hv) fun sds a1 => ?_)
  have a2 : sds.val.length ≤ 48 * 5 := by rw [of_bytes a1, row_length]; omega
  refine spec_bind (addressed_spec _ _ (by rw [deref_val]; omega)) fun out ho => ?_
  rw [deref_val, deref_val, a1, show (fun a : Array U8 64#usize => bytes a.val ++ _) = (· ++ _) ∘ (bytes ·.val) from rfl,
    ← List.map_map, h.handles, List.map_map] at ho
  have ao : Are t.S out.val fun j => signBytes (t.hd j) t.S (cleared t.S w) :=
    ⟨by simpa [owned, t.S.2] using congrArg List.length ho, fun m hm => map_at (f := fun a : alloc.vec.Vec U8 => bytes a.val) ho hm⟩
  rw [on h]
  simp only [if_true, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (tag_requests_spec hρ hv out.slice ao fun j => by rw [signBytes, List.length_append, length_B, row_length]; omega) fun q hq =>
    (spec_ok _).2 ((if_neg good).mpr ⟨_, _, rfl, hp.trans (List.map_congr_left fun j hj => ?_), map_eq hq.1 hq.2⟩)
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
  dsimp only; rw [sd m hm]
theorem revealed_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (R : Tie.Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t)
    (v : Slice (alloc.vec.Vec U8)) : coordinator.Session.revealed x y v ⦃ r x' =>
    AtStage R g t 2 v r x' (fun _ b => b.length + 32 = 80 * ρ.t)
      (∀ w, (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = valueBytes j t.S (w j)) → let sd := cleared t.S w
        let t' : Desk φ κ := { t with pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).2 }
        if (∃ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).1 ≠ t.cm j) ∨ ∀ k, t'.pick O g k = none then Refuses r .nobody ∧ R.desk g x' t else
          Gives r (fun out => Each out.val (listOf t.S.1) fun j => signRequest j (t.hd j) t.S sd (tagsFor w j)) ∧
            R.desk g x' { t' with stage := 3, made := (Finset.univ.filter fun k => (t'.pick O g k).isSome).card }) ⦄ := by
  have hρ := hy.row.mem
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hρ
  have := big; have ct := count t.S
  have md : Form.mode ≠ .wanted := Gates.mode
  by_cases c0 : t.stage ≠ 2 ∨ v.length ≠ ρ.t
  · unfold coordinator.Session.revealed AtStage
    rw [hR]
    dsimp only
    rw [ready_at h hy.gid, bind_tc_ok, if_pos (by exact c0)]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]
    simp only [uncurry', if_pos c0]; exact ⟨⟨_, rfl, rfl⟩, h⟩
  obtain ⟨s0, hv⟩ : t.stage = 2 ∧ v.val.length = ρ.t := by simpa using c0
  obtain ⟨bad, eb, hb⟩ := spec_imp_exists (misfit_spec hρ x.members.deref (by rw [deref_val]; exact h.members) hv)
  rw [deref_val] at hb
  have nm := Coord.Verdict.judging (v := v.val) h.members (fails := fun j => ¬ (entry v.val (listOf t.S.1) j).length + 32 = 80 * ρ.t) (h := hb) fun m hm => by
    rw [entry_at hv hm, Rust.bytes_length, not_not]
  unfold AtStage
  simp only [if_neg c0, nm, hR]
  by_cases z : bad = 0#u16
  swap
  · unfold coordinator.Session.revealed coordinator.Session.open_all
    dsimp only
    rw [ready_at h hy.gid, bind_tc_ok, if_neg (by exact c0)]
    refine try_ok _ _ ?_
    dsimp only
    rw [if_neg (by simp [hy.row.wanted, md]), on h, if_pos rfl, eb, bind_tc_ok, if_pos (by simpa using z), bind_tc_ok, decide_eq_false z]
    refine Rime.Tie.Heard.heard_bind (try_err _ _ ?_)
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  rw [decide_eq_true z] at hb ⊢
  refine spec_mono (spec_all (P := fun w : Fin ρ.n → Seed × (Fin ρ.n → B 80) => ∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = valueBytes j t.S (w j))
    (Q := fun w (z : Res (alloc.vec.Vec (alloc.vec.Vec U8)) × coordinator.Session) => let sd := cleared t.S w
      let t' : Desk φ κ := { t with pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).2 }
      if (∃ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).1 ≠ t.cm j) ∨ ∀ k, t'.pick O g k = none then Refuses z.1 .nobody ∧ IsDesk O g z.2 t else
        Gives z.1 (fun out => Each out.val (listOf t.S.1) fun j => signRequest j (t.hd j) t.S sd (tagsFor w j)) ∧
          IsDesk O g z.2 { t' with stage := 3, made := (Finset.univ.filter fun k => (t'.pick O g k).isSome).card })
    ⟨_, fun j hj => (value_of hj _ ?_).symm⟩ fun w hw => ?_) fun ⟨_, _⟩ a => a
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
    have := (if_pos rfl).mp hb m (ct ▸ hm)
    rw [entry_at hv hm, Rust.bytes_length]; omega
  unfold coordinator.Session.revealed coordinator.Session.open_all
  dsimp only
  rw [ready_at h hy.gid, bind_tc_ok, if_neg (by exact c0)]
  refine try_ok _ _ ?_
  dsimp only
  rw [if_neg (by simp [hy.row.wanted, md]), on h, if_pos rfl, eb, bind_tc_ok, if_neg (by simp [z])]
  simp only [bind_assoc_eq]
  refine spec_bind (clear_values_spec hρ (w := w) ⟨hv, fun m hm => (entry_at hv hm).symm.trans (hw _ (mem_at hm))⟩) fun c hc =>
    spec_bind (clear_all_spec hX hy h (by omega) (w := w) (by rw [deref_val]; exact hc)) fun r hr => ?_
  split_ifs at hr with shut
  · obtain ⟨e, rfl⟩ := hr
    rw [bind_tc_ok]
    refine Rime.Tie.Heard.heard_bind (try_err _ _ ?_)
    dsimp only; rw [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ((if_pos (.inl shut)).mpr ⟨⟨_, rfl, congrArg why (ite_self _)⟩, h⟩)
  obtain ⟨pads, out, rfl, hp, ho⟩ := hr
  rw [bind_tc_ok]
  refine Rime.Tie.Heard.heard_bind ?_
  obtain ⟨c1, c2, c3, c4⟩ := h.commits (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := h.text (by omega)
  have l3 : x.ctx.val.length < 256 := by rwa [of_bytes e1]
  have l4 : x.msg.val.length + 2 ^ 22 ≤ Usize.max := by rwa [of_bytes e2]
  refine try_ok _ _ (spec_bind (mu_spec hX hy _ _ (by rwa [deref_val]) (by rw [deref_val, deref_val]; omega)) fun mu hmu =>
    spec_bind (steer_all_spec hX hy mu _ (by rw [deref_val]; exact c2) _ (by rw [deref_val]; exact hp)) fun picks hk => ?_)
  rw [deref_val, deref_val, e1, e2] at hmu
  rw [hmu, padOf_listOf] at hk
  generalize ht' : ({ t with pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (cleared t.S w j))).2 } : Desk φ κ) = t'
  have mu' : t'.mu O g = muAt O g t.ctx t.msg := by
    subst ht'; simp only [Desk.mu, digest, value_bind, value_pure, value_hf]; rfl
  have hk : ArePicks g picks.val (t'.mu O g) t'.opened (t'.pick O g) := by
    unfold Desk.pick; rw [mu']; subst ht'; exact hk
  refine spec_bind (some_spec (by rw [deref_val]; exact hk)) fun q hq => ?_
  cases q
  · have : ∀ k, t'.pick O g k = none := fun k => by simpa using fun a => (nomatch hq.2 ⟨k, a⟩ : False)
    exact (spec_ok _).2 ((if_pos (.inr this)).mpr ⟨⟨_, rfl, rfl⟩, h⟩)
  have : ¬ ∀ k, t'.pick O g k = none := fun a => by obtain ⟨k, hk⟩ := hq.1 rfl; simp [a k] at hk
  have m0 : x.made.val = 0 := h.made.1.trans (h.made.2 (by omega))
  refine spec_bind (count_picks_spec k256 (by rw [deref_val]; exact hk)) fun n hn =>
    spec_bind (U64.add_spec (by scalar_tac)) fun n' hn' => (spec_ok _).2 ((if_neg (not_or.2 ⟨shut, this⟩)).mpr ⟨⟨_, rfl, ho⟩, ?_⟩)
  subst ht'
  have all := h.want (by omega) md
  exact ⟨rfl, fun _ _ => all, Gates.on.symm, h.gid, h.set, h.members, h.handles, ⟨by rw [hn', m0, hn, zero_add], by simp⟩,
    ⟨h.passed.1, fun _ => h.passed.2 (by omega)⟩, fun _ => ⟨c1, c2, c3, c4⟩, fun _ => ⟨e1, e2, e3, e4⟩,
    fun _ => by rw [show cut _ _ = _ from cut_all all _]; exact hk, by simp, by simp⟩

theorem coordinates [rime.Ext] (hX : Computes φ O) (R : Links φ κ) (hR : R.desk = IsDesk O) (hy : Serves O y g) : Coordinates O R y g := by
  have hr := hy.keyed.row
  have md : Form.mode ≠ .wanted := Gates.mode
  have len {x t} (h' : IsDesk O g x t) : pair.Session.peer_reveal_len x ⦃ n => n.val = 128 ⦄ := by
    unfold pair.Session.peer_reveal_len coordinator.Session.is_bound
    rw [on h', bind_tc_ok]; exact value_len_any true
  refine ⟨desks hX _ hR hy, fun s hds salts => ?_, fun x t v h => revealed_spec hX hy.keyed _ hR (hR ▸ h) v, fun x t v i b c h => ⟨?_, ?_⟩,
    fun x t i b c h hb => ?_, fun x t j b h => ?_, fun x t h => ?_⟩
  · refine spec_mono (begin_any (O := O) hr hy.keyed.gid s hds salts (fun S hd => le16 (setNo S.1) ++ members S.1 (hd ·)) fun S hd v a b => by
      rw [hr.bound, Gates.on]; exact binding_spec hr.mem s S hd v a b) fun r ⟨a, b⟩ => ⟨a, fun S e => ?_⟩
    have := b S e
    split_ifs at this ⊢ with c
    · exact this
    dsimp only
    generalize hn : judging (φ := φ) (κ := κ) (listOf S.1) _ _ = o at this ⊢
    cases o
    swap; · exact this
    obtain ⟨z, rfl, z1, z2⟩ := this
    obtain ⟨c1, c2⟩ : hds.val.length = ρ.t ∧ salts.val.length = ρ.t := by simpa using c
    refine ⟨z, rfl, z1.trans (List.ext_getElem (by simp [c1, c2, S.2]) fun m h1 h2 => ?_), hR ▸ z2⟩
    have hm : m < (listOf S.1).length := by simp at h2 ⊢; omega
    have l64 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (Option.map_eq_none_iff.1 hn)) _ (List.getElem_mem hm)
    simp only [decide_eq_true_eq, not_not] at l64
    rw [List.getElem_zipWith, List.getElem_zipWith, commitRequest, bytes_fix_self _ l64, entry_at c1 hm, getElem!_pos hds.val m, key_bytes,
      List.append_assoc (_ ++ _)]
  · have h' : IsDesk O g x t := hR ▸ h
    unfold coordinator.Session.revealed_first
    dsimp only
    rw [ready_at h' hy.keyed.gid, bind_tc_ok]
    split
    · refine try_err _ _ ?_
      dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
    · refine try_ok _ _ (spec_bind (has_spec _ _) fun q _ => ?_)
      rw [if_neg (by simp [hr.wanted, md])]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  · have h' : IsDesk O g x t := hR ▸ h
    have s6 : t.stage ≠ 6 := fun e => by obtain ⟨_, _, a, _⟩ := h'.picks.2.2 e; exact md a
    unfold coordinator.Session.follow
    dsimp only
    rw [ready_for_eq, if_pos (h'.gid.trans hy.keyed.gid.symm), ready_spec, bind_tc_ok, h'.stage, if_pos (.inl s6)]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  · have hb : b.length + 2 ^ 22 ≤ Usize.max := hb
    have h' : IsDesk O g x t := hR ▸ h
    have ht := hr.t
    unfold pair.Session.pair_request pair.serves
    simp only [form_at hr, masked_masked, masked_flags, bind_tc_ok, ne_eq, decide_not, Bool.not_or_self, Bool.and_true, decide_eq_true_eq]
    by_cases t2 : ρ.t = 2
    swap
    · rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ((if_pos (.inl t2)).mpr ⟨_, rfl, rfl⟩)
    rw [if_pos (by scalar_tac)]
    refine spec_bind (len h') fun n hn => ?_
    unfold coordinator.Session.test_early
    dsimp only
    rw [ready_for_eq, if_pos (h'.gid.trans hy.keyed.gid.symm), ready_spec, bind_tc_ok, h'.stage, on h']
    by_cases s2 : t.stage = 2
    swap
    · rw [if_pos (.inl s2)]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Sess.residual]
      exact (spec_ok _).2 ((if_pos (.inr (.inl s2))).mpr ⟨_, rfl, rfl⟩)
    rw [if_neg (by simp [s2])]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc_eq]
    refine spec_bind (has_spec _ _) fun q hq => ?_
    have has : q = true ↔ ∃ j ∈ t.S.1, j.val + 1 = i.val := by
      rw [hq, Bool.and_eq_true, decide_eq_true_eq, show x.s.val = setNo t.S.1 from h'.set, testBit_setNo]
      exact ⟨fun ⟨a, b, c⟩ => ⟨_, c, by dsimp only; omega⟩, fun ⟨j, a, b⟩ => ⟨by omega, by omega, by
        rwa [show (⟨i.val - 1, _⟩ : Fin ρ.n) = j from Fin.ext (by dsimp only; omega)]⟩⟩
    by_cases d : q = true
    swap
    · simp only [if_neg d, bind_tc_ok, Sess.residual]
      exact (spec_ok _).2 ((if_pos (.inr (.inr fun j a b => d (has.2 ⟨j, a, b⟩)))).mpr ⟨_, rfl, rfl⟩)
    obtain ⟨j, hj, ej⟩ := has.1 d
    have c1 : ¬ (¬ ρ.t = 2 ∨ ¬ t.stage = 2 ∨ ∀ j ∈ t.S.1, ¬ j.val + 1 = i.val) := fun a => a.elim (· t2) (·.elim (· s2) fun a => a j hj ej)
    by_cases l : c.length = 128
    · rw [if_pos d, if_neg (by scalar_tac)]
      simp only [if_true, bind_tc_ok]
      exact spec_bind (pack_join_spec b c (by omega)) fun v hv => (spec_ok _).2 ((if_neg c1).mpr ((if_pos l).mpr ⟨_, rfl, hv⟩))
    · rw [if_pos d, if_pos (by scalar_tac)]
      simp only [Rime.Tie.Heard.sender_eq, bind_tc_ok, Sess.residual]
      exact (spec_ok _).2 ((if_neg c1).mpr ((if_neg l).mpr ⟨_, rfl, Coord.why_sent ..⟩))
  · have h' : IsDesk O g x t := hR ▸ h
    unfold pair.Session.split_reply
    rw [Rime.Tie.Heard.sender_eq, bind_tc_ok]
    refine spec_bind (reader_new_spec _) fun r ⟨r0, r1⟩ => spec_bind (len h') fun n hn => spec_bind (reader_take_spec r b n (by omega)) ?_
    rintro ⟨u, r2⟩ ⟨-, c⟩
    split_ifs at c with l
    · obtain ⟨⟨v, rfl, hv⟩, a⟩ := c
      refine try_ok _ _ (spec_bind (reader_rest_spec r2 b (by omega)) ?_)
      rintro ⟨u, r3⟩ ⟨-, ⟨w, rfl, hw⟩, -⟩
      exact try_ok _ _ ((spec_ok _).2 ((if_neg (by omega)).mpr ⟨_, rfl, by rw [hv, r0, hn]; rfl, by rw [hw, a, r0, hn]⟩))
    · rw [c.1]
      refine try_err _ _ ?_
      dsimp only; rw [Sess.residual]; exact (spec_ok _).2 ((if_pos (by omega)).mpr ⟨_, rfl, by rw [r1]; exact Coord.why_sent ..⟩)
  · have h' : IsDesk O g x t := hR ▸ h
    exact ⟨(spec_ok _).2 ⟨h'.made.1, h'.passed.1⟩, (spec_ok _).2 (by rw [deref_val]; exact h'.members), (spec_ok _).2 (on h')⟩
end Rime.Tie.Gated
