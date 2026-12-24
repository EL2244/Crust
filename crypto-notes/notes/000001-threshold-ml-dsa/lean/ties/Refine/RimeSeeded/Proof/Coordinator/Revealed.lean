import Refine.RimeSeeded.Proof.Coordinator.Commit
/-! # coordinator.rs: the Reveal values and the Sign requests -/
noncomputable section
namespace Rime.Tie.Seeded.Signing.Coord
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Tie.Coord
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps)
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {K : ℕ}
variable {y : group.Group} {g : Group (G φ κ)} {x : coordinator.Session} {t : Desk φ κ}
theorem commit_head (gid : Dig) (j : Fin ρ.n) (s : Seed) (n : ℕ) :
    (first (O.shake256 (Estimates.Repair.Encoding.inputFlags (W := world φ κ) (.commit gid j s))) (64 + n)).take 64 = (hs O (.commit gid j s)).1.bytes :=
  cut_take _ (by omega)
theorem opens_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (s1 : 1 ≤ t.stage) (m : Usize)
    (hm : m.val < (listOf t.S.1).length) (b : Slice U8) : coordinator.Session.opens x y m b ⦃ r =>
      if b.val.length = 48 ∧ (hs O (.commit g.gid (listOf t.S.1)[m.val] (fix 48 (bytes b.val)))).1 = t.cm (listOf t.S.1)[m.val] then
        ∃ p, r = .Ok p ∧ bytes p.val = first (O.shake256 (Estimates.Repair.Encoding.inputFlags (W := world φ κ)
          (.commit g.gid (listOf t.S.1)[m.val] (fix 48 (bytes b.val))))) (64 + 1920 * ρ.K)
      else r = .Err (.Party x.members.val[m.val]!) ⦄ := by
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hy.row.mem
  obtain ⟨c1, -, c3, c4⟩ := h.commits s1
  have := big
  have lm := parties_len h.members
  have hm' : m.val < ρ.t := count t.S ▸ hm
  have l1 : x.cms.val.length = 64 * ρ.t := by rw [of_bytes c1, members_eq, row_length, count]
  have len : coordinator.Session.reveal_len x ⦃ r => r.val = 48 ⦄ := by
    unfold coordinator.Session.reveal_len
    rw [h.bound]
    refine spec_bind (Usize.sub_spec (by simp; omega)) fun a ha => spec_bind (Usize.mul_spec (by simp at ha ⊢; omega)) fun c _ => ?_
    simp only [Std.lift, bind_tc_ok, core.convert.num.FromUsizeBool.from, Bool.false_eq_true, if_false]
    refine spec_bind (Usize.mul_spec (by simp)) fun d hd => spec_mono (Usize.add_spec (by simp [hd]; omega)) fun r hr => by simp [hr, hd]
  unfold coordinator.Session.opens
  refine spec_bind (vec_index _ m (by omega)) fun i hi => spec_bind len fun n hn => ?_
  by_cases c : b.val.length = 48
  swap
  · rw [if_pos (by scalar_tac), spec_ok, if_neg (fun a => c a.1), hi]
  rw [if_neg (by scalar_tac)]
  refine spec_bind (vec_index _ m (by omega)) fun i3 hi3 => ?_
  step as ⟨sd, hsd, _⟩
  have hsd : bytes sd.val = B.bytes (fix 48 (bytes b.val)) := by
    rw [bytes_fix_self _ (by simpa using c), hsd]; simp [List.slice, ← c]
  refine spec_bind (opened_spec hX hy (hi3 ▸ party_at h.members hm) sd hsd) fun st hst => ?_
  have ls : st.val.length = 64 + 1920 * ρ.K := by rw [of_bytes hst, first_length]
  step as ⟨s1, hs1, _⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨s2, hs2, _⟩
  refine spec_bind (same_spec s1 s2) fun q hq => ?_
  have e : s1.val = s2.val ↔ (hs O (.commit g.gid (listOf t.S.1)[m.val] (fix 48 (bytes b.val)))).1 = t.cm (listOf t.S.1)[m.val] := by
    rw [← Rust.bytes_inj, ← inj_B, ← commit_head (O := O) _ _ _ (1920 * ρ.K), ← hst,
      ← row_slot (listOf t.S.1) t.cm (List.getElem?_eq_getElem hm), ← members_eq, ← c1, hs1, hs2]
    simp [List.slice, bytes_take, bytes_drop, hi4, hi5, hi6]
  by_cases q' : s1.val = s2.val
  swap
  · rw [hq, if_neg (by simpa using q'), spec_ok, if_neg (fun a => q' (e.2 a.2)), hi]
  rw [hq, if_pos (by simpa using q'), bits_at hy.row, bind_tc_ok]
  refine spec_bind (vec_index _ m (by omega)) fun v hv => ?_
  have lv : v.val.length = 6 * ρ.K := hv ▸ (c4 _ hm).1
  have cl : alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize core.clone.CloneI32) v ⦃ w => w.val = v.val ⦄ :=
    Steer.copy_spec core.clone.CloneI32 (fun _ => rfl) v.slice
  refine spec_bind cl fun high hh => ?_
  step as ⟨s3, hs3, l3⟩
  refine spec_bind (pack_take_spec s3 _ _ (by simp) (by simp [hh, lv, l3, ls]; omega)) fun v1 ⟨a1, _⟩ => ?_
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (pack_add_wrapped_spec _ _ high.slice _ (by simp) ((congrArg List.length (deref_val v1)).trans (a1.trans (vec_len_val high)))) fun s6 ⟨b1, b2⟩ =>
    spec_bind (pack_below_spec _ _) fun z hz => ?_
  rw [hz, if_pos (decide_eq_true fun i hi => ?_), spec_ok, if_pos ⟨c, e.1 q'⟩]
  · exact ⟨_, rfl, hst⟩
  · rw [deref_val]
    have hi : i < 256 * high.slice.length := by simpa [← b1] using hi
    show coef s6.val i < 1024
    rw [b2 i hi]
    exact Int.emod_lt_of_pos _ (by simp)
theorem pads_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (s1 : 1 ≤ t.stage) (v : Slice (alloc.vec.Vec U8))
    (hv : v.val.length = ρ.t) : let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf t.S.1) j)
    coordinator.Session.pads x y v ⦃ r => ∃ fine w, Verdict ρ.t (fun m => ∀ hm : m < (listOf t.S.1).length,
      (entry v.val (listOf t.S.1) (listOf t.S.1)[m]).length = 48 ∧
        (hs O (.commit g.gid (listOf t.S.1)[m] (sd (listOf t.S.1)[m]))).1 = t.cm (listOf t.S.1)[m])
      (fun m => .Party x.members.val[m]!) fine w ∧ if fine then ∃ p, r = .Ok p ∧ ArePads g O p.val (listOf t.S.1) sd else r = .Err w ⦄ := by
  intro sd
  unfold coordinator.Session.pads coordinator.Session.pads_loop
  refine spec_bind (try_loop _ _ (fun m => ∀ hm : m < (listOf t.S.1).length, (entry v.val (listOf t.S.1) (listOf t.S.1)[m]).length = 48 ∧
      (hs O (.commit g.gid (listOf t.S.1)[m] (sd (listOf t.S.1)[m]))).1 = t.cm (listOf t.S.1)[m]) (fun m => .Party x.members.val[m]!)
    (fun i (p : alloc.vec.Vec (alloc.vec.Vec U8)) => Kept (fun m a => ∀ hm : m < (listOf t.S.1).length, bytes a.val = first (O.shake256
      (Estimates.Repair.Encoding.inputFlags (W := world φ κ) (.commit g.gid (listOf t.S.1)[m] (sd (listOf t.S.1)[m])))) (64 + 1920 * ρ.K)) i p.val)
    _ _ (by simp [Kept]) ?_ ?_ ?_) ?_
  · intro i it it' s w hi e hs
    have hi : i.val < v.val.length := by simpa using hi
    have hm : i.val < (listOf t.S.1).length := by rw [count, ← hv]; exact hi
    unfold coordinator.Session.pads_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, if_true]
    refine spec_bind (slice_index _ i hi) fun a ha => spec_bind (opens_spec hX hy h s1 i hm _) fun r hr => ?_
    rw [deref_val, ha, ← Rust.bytes_length, ← entry_at hv hm] at hr
    split_ifs at hr with c
    · obtain ⟨p, rfl, hp⟩ := hr
      exact spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [hs.1]; scalar_tac)) fun s' h' => (spec_ok _).2
        (.inl ⟨fun _ => c, _, rfl, h' ▸ hs.push fun _ => hp⟩)
    · subst hr; exact (spec_ok _).2 (.inr ⟨fun a => c (a hm), _, rfl⟩)
  · intro i it it' s w e
    unfold coordinator.Session.pads_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro it it' ⟨s, f, w⟩ e
    unfold coordinator.Session.pads_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro ⟨s, f, w⟩ ⟨a, b⟩
    have e : (Slice.len v).val = ρ.t := by simpa using hv
    rw [e] at a b
    cases f
    · exact (spec_ok _).2 ⟨_, w, a, by simp⟩
    · exact (spec_ok _).2 ⟨_, w, a, (if_pos rfl).mpr ⟨_, rfl, map_eq (b rfl).1 fun m hm => (b rfl).2 m (count t.S ▸ hm) hm⟩⟩
theorem seeds_of_spec (v : Slice (alloc.vec.Vec U8)) (hn : v.val.length ≤ 10) (h : ∀ m < v.val.length, (v.val[m]!).val.length = 48) :
    coordinator.seeds_of v ⦃ r => bytes r.val = (List.range v.val.length).flatMap (fun m => bytes (v.val[m]!).val) ∧
      r.val.length = 48 * v.val.length ⦄ := by
  have := big
  unfold coordinator.seeds_of coordinator.seeds_of_loop
  refine index_loop _ (fun i (s : alloc.vec.Vec U8) => bytes s.val = (List.range i).flatMap (fun m => bytes (v.val[m]!).val) ∧
    s.val.length = 48 * i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    unfold coordinator.seeds_of_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index _ i hi) fun a ha => ?_
    have la : a.val.length = 48 := ha ▸ h _ hi
    step as ⟨p, hp, _⟩
    have hp : p.val = a.val := by rw [hp]; simp [List.slice, ← la]
    refine spec_bind (extend_spec _ _ (by rw [hp]; omega)) fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_, by simp [h', hp, h2, la]; omega⟩
    rw [h', bytes_append, h1, hp, ha, List.range_succ, List.flatMap_append]; simp
  · rintro it it' s e hs
    unfold coordinator.seeds_of_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
theorem bump (c : U64) (h : c.val ≤ 480) (b : Bool) :
    (c + core.convert.num.FromU64Bool.from b : Result U64) ⦃ r => r.val = c.val + if b then 1 else 0 ⦄ := by
  cases b <;> exact spec_mono (U64.add_spec (by simp [core.convert.num.FromU64Bool.from]; scalar_tac)) fun r hr => by
    simp [hr, core.convert.num.FromU64Bool.from]
theorem count_picks_spec (hK : ρ.K ≤ 480) {picks : Slice (Option rime.steer.Pick)} {mu W p} (h : ArePicks g picks.val mu W p) :
    coordinator.count_picks picks ⦃ r => r.val = (Finset.univ.filter fun k => (p k).isSome).card ⦄ := by
  unfold coordinator.count_picks coordinator.count_picks_loop
  refine count_loop (Slice.len picks) (by simpa using h.1) _ _ ?_ ?_
  · intro i it it' c hi e hc
    unfold coordinator.count_picks_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (slice_index _ i (h.1 ▸ hi)) fun o ho => spec_bind (bump c (by omega) _) fun c' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h', core.option.Option.is_some, ho, ← h.isSome ⟨_, hi⟩]
  · intro it it' c e
    unfold coordinator.count_picks_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
theorem open_all_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (s1 : 1 ≤ t.stage)
    (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = ρ.t) : let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf t.S.1) j)
    coordinator.Session.open_all x y v ⦃ r => ∃ fine w, Verdict ρ.t (fun m => ∀ hm : m < (listOf t.S.1).length,
      (entry v.val (listOf t.S.1) (listOf t.S.1)[m]).length = 48 ∧
        (hs O (.commit g.gid (listOf t.S.1)[m] (sd (listOf t.S.1)[m]))).1 = t.cm (listOf t.S.1)[m])
      (fun m => .Party x.members.val[m]!) fine w ∧ if fine then ∃ p out, r = .Ok (p, out) ∧ ArePads g O p.val (listOf t.S.1) sd ∧
        Each out.val (listOf t.S.1) fun j => signBytes (t.hd j) t.S sd else r = .Err w ⦄ := by
  intro sd
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hy.row.mem
  have := big
  unfold coordinator.Session.open_all coordinator.Session.open_clear
  simp only [h.bound, Bool.false_eq_true, if_false]
  refine spec_bind (pads_spec hX hy h s1 v hv) ?_
  rintro r ⟨fine, w, hw, ha⟩
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [residual]; exact (spec_ok _).2 ⟨_, w, hw, rfl⟩
  obtain ⟨pads, rfl, hp⟩ := (if_pos rfl).mp ha
  have l48 (m) (hm : m < v.val.length) : (v.val[m]!).val.length = 48 := by
    have hm' : m < (listOf t.S.1).length := by rw [count, ← hv]; exact hm
    rw [← Rust.bytes_length, ← entry_at hv hm']; exact ((if_pos rfl).mp hw m (hv ▸ hm) hm').1
  refine try_ok _ _ (spec_bind (seeds_of_spec v (by omega) l48) fun sds ⟨a1, a2⟩ =>
    spec_bind (addressed_spec _ _ (by rw [deref_val]; omega)) fun out ho => (spec_ok _).2 ⟨_, w, hw, (if_pos rfl).mpr ⟨_, _, rfl, hp, ?_⟩⟩)
  show owned out.val = _
  rw [ho, deref_val, deref_val, show (fun a : Array U8 64#usize => bytes a.val ++ bytes sds.val) = (· ++ bytes sds.val) ∘ (bytes ·.val) from rfl,
    ← List.map_map, h.handles, List.map_map, a1, hv]
  refine List.map_congr_left fun j hj => congrArg (B.bytes (t.hd j) ++ ·) ?_
  rw [← range_members t.S _ j]
  refine List.flatMap_congr fun m hm => ?_
  have hm : m < ρ.t := List.mem_range.1 hm
  rw [List.getD_eq_getElem _ _ (count t.S ▸ hm)]
  dsimp only [sd]
  rw [entry_at hv, bytes_fix_self _ (by simpa using l48 m (hv ▸ hm))]
theorem revealed_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (R : Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t)
    (v : Slice (alloc.vec.Vec U8)) : coordinator.Session.revealed x y v ⦃ r x' =>
    let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf t.S.1) j)
    let t' : Desk φ κ := { t with pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (sd j))).2 }
    AtStage R g t 2 v r x' (fun j b => b.length = 48 ∧ (hs O (.commit g.gid j (sd j))).1 = t.cm j)
      (if ∀ k, t'.pick O g k = none then Refuses r .nobody ∧ R.desk g x' t else
        Gives r (fun out => Each out.val (listOf t.S.1) fun j => signBytes (t.hd j) t.S sd) ∧
          R.desk g x' { t' with stage := 3, made := (Finset.univ.filter fun k => (t'.pick O g k).isSome).card }) ⦄ := by
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hy.row.mem
  have := big
  unfold coordinator.Session.revealed AtStage
  rw [hR]
  dsimp only
  rw [ready_at h hy.gid, bind_tc_ok]
  by_cases c0 : t.stage ≠ 2 ∨ v.length ≠ ρ.t
  · rw [if_pos (by exact c0)]
    refine try_err _ _ ?_
    dsimp only; rw [residual, bind_tc_ok, spec_ok]
    exact (if_pos c0).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by exact c0)]
  simp only [if_neg c0]
  obtain ⟨s0, hv⟩ : t.stage = 2 ∧ v.val.length = ρ.t := by simpa using c0
  refine try_ok _ _ ?_
  dsimp only
  rw [if_neg (by simp [hy.row.wanted])]
  refine spec_bind (open_all_spec hX hy h (by omega) v hv) ?_
  rintro r ⟨fine, w, hw, ha⟩
  refine Rime.Tie.Heard.heard_bind ?_
  rw [judging_of (h := hw) h.members fun m hm => ⟨fun a => not_not.2 (a hm), fun a _ => not_not.1 a⟩]
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_pos rfl] at ha
  obtain ⟨pads, out, rfl, hp, ho⟩ := ha
  obtain ⟨c1, c2, c3, c4⟩ := h.commits (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := h.text (by omega)
  have l3 : x.ctx.val.length < 256 := by rwa [of_bytes e1]
  have l4 : x.msg.val.length + 2 ^ 22 ≤ Usize.max := by rwa [of_bytes e2]
  refine try_ok _ _ (spec_bind (mu_spec hX hy _ _ (by rwa [deref_val]) (by rw [deref_val, deref_val]; omega)) fun mu hmu =>
    spec_bind (steer_all_spec hX hy mu _ (by rw [deref_val]; exact c2) _ (by rw [deref_val]; exact hp)) fun picks hk => ?_)
  rw [deref_val, deref_val, e1, e2] at hmu
  rw [hmu, padOf_listOf] at hk
  generalize ht' : ({ t with pad := ∑ j ∈ t.S.1, (hs O (.commit g.gid j (fix 48 (entry v.val (listOf t.S.1) j)))).2 } : Desk φ κ) = t'
  have mu' : t'.mu O g = muAt O g t.ctx t.msg := by
    subst ht'; simp only [Desk.mu, digest, value_bind, value_pure, value_hf]; rfl
  have hk : ArePicks g picks.val (t'.mu O g) t'.opened (t'.pick O g) := by
    unfold Desk.pick; rw [mu']; subst ht'; exact hk
  refine spec_bind (some_spec (by rw [deref_val]; exact hk)) fun q hq => ?_
  cases q
  · have : ∀ k, t'.pick O g k = none := fun k => by simpa using fun a => (nomatch hq.2 ⟨k, a⟩ : False)
    exact (spec_ok _).2 ((if_pos this).mpr ⟨⟨_, rfl, rfl⟩, h⟩)
  have : ¬ ∀ k, t'.pick O g k = none := fun a => by obtain ⟨k, hk⟩ := hq.1 rfl; simp [a k] at hk
  have m0 : x.made.val = 0 := h.made.1.trans (h.made.2 (by omega))
  refine spec_bind (count_picks_spec (by omega) (by rw [deref_val]; exact hk)) fun n hn =>
    spec_bind (U64.add_spec (by scalar_tac)) fun n' hn' => (spec_ok _).2 ((if_neg this).mpr ⟨⟨_, rfl, ho⟩, ?_⟩)
  subst ht'
  exact ⟨rfl, by simp, h.bound, h.gid, h.set, h.members, h.handles, ⟨by rw [hn', m0, hn, zero_add], by simp⟩,
    ⟨h.passed.1, fun _ => h.passed.2 (by omega)⟩, fun _ => ⟨c1, c2, c3, c4⟩, fun _ => ⟨e1, e2, e3, e4⟩,
    fun _ => hk, by simp⟩
theorem test_early_spec [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (i : U16) (c : Slice U8) (n : Usize)
    (hn : n.val = 48) : coordinator.Session.test_early x y i c n ⦃ r =>
      if t.stage ≠ 2 ∨ ∀ j ∈ t.S.1, j.val + 1 ≠ i.val then r = .Err .Refused else ∀ j : Fin ρ.n, j.val + 1 = i.val →
        if c.length = 48 ∧ (hs O (.commit g.gid j (fixed 48 c.val))).1 = t.cm j then r = .Ok () else r = .Err (Rime.Tie.Heard.sent i c) ⦄ := by
  unfold coordinator.Session.test_early
  dsimp only
  rw [ready_for_eq, if_pos (h.gid.trans hy.gid.symm), ready_spec, bind_tc_ok, h.stage]
  by_cases s2 : t.stage = 2
  swap
  · rw [if_pos (.inl s2)]
    refine try_err _ _ ?_
    dsimp only; rw [residual, spec_ok]; exact (if_pos (.inl s2)).mpr rfl
  rw [if_neg (by simp [s2])]
  refine try_ok _ _ (spec_bind (has_spec _ _) fun q hq => ?_)
  have has : q = true ↔ ∃ j ∈ t.S.1, j.val + 1 = i.val := by
    rw [hq, Bool.and_eq_true, decide_eq_true_eq, show x.s.val = setNo t.S.1 from h.set, testBit_setNo]
    exact ⟨fun ⟨a, b, c⟩ => ⟨_, c, by dsimp only; omega⟩, fun ⟨j, a, b⟩ => ⟨by omega, by omega, by
      rwa [show (⟨i.val - 1, _⟩ : Fin ρ.n) = j from Fin.ext (by dsimp only; omega)]⟩⟩
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 ((if_pos (.inr fun j a b => d (has.2 ⟨j, a, b⟩))).mpr rfl)
  obtain ⟨j, hj, ej⟩ := has.1 d
  have c0 : ¬ (t.stage ≠ 2 ∨ ∀ j ∈ t.S.1, j.val + 1 ≠ i.val) := fun a => a.elim (· s2) fun a => a j hj ej
  simp only [if_neg c0]
  refine spec_ite (fun l => ?_) fun l => ?_
  · rw [Rime.Tie.Heard.sender_eq, bind_tc_ok]; exact (spec_ok _).2 fun _ _ => (if_neg fun a => by have := a.1; scalar_tac).mpr rfl
  obtain ⟨lr, er⟩ := List.getElem?_eq_some_iff.1 (listOf_rank hj)
  rw [h.bound, if_neg (by simp)]
  refine spec_bind (place_model h.set (i := j) ej.symm) fun p hp => spec_bind (opens_spec hX hy h (by omega) p (hp ▸ lr) c) fun r hr => ?_
  have ep : (listOf t.S.1)[p.val]'(hp ▸ lr) = j := by simp only [hp, er]
  rw [ep] at hr
  split at hr
  · obtain ⟨_, rfl, -⟩ := hr
    exact try_ok _ _ ((spec_ok _).2 fun j' e => by obtain rfl : j' = j := Fin.ext (by omega); exact (if_pos ‹_›).mpr rfl)
  · subst hr
    refine try_err _ _ ?_
    dsimp only; rw [residual, spec_ok]
    intro j' e
    obtain rfl : j' = j := Fin.ext (by omega)
    refine (if_neg ‹_›).mpr ?_
    rw [Rime.Tie.Heard.sent_of (by scalar_tac)]
    refine congrArg (fun u => core.result.Result.Err (Abort.Party u)) (UScalar.eq_of_val_eq ?_)
    have := party_at h.members lr
    rw [er] at this; rw [hp, ← ej]; exact this
end Rime.Tie.Seeded.Signing.Coord
