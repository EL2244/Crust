import Refine.RimeEarned.Proof.Coordinator.Combine
import Refine.RimeEarned.Proof.Coordinator.Waits
/-! # Responded and Again -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}

/-- The session with each reply that is no wait. -/
def kept (t : Desk) (v : List Bytes) : Desk :=
  { t with given := (List.range t.given.length).map fun a =>
      let b := v[t.pending.idxOf a]!; if a ∈ t.pending ∧ ¬ t.Waits a b then b else t.given[a]! }
/-- The end of responded, once all replies are in. -/
def closed (φ : Fns) (s : Group) (t : Desk) (v : List Bytes) : Except Why (Desk × Answer) :=
  t.names s (s.Framed v[·]!) >>= fun _ => ended φ s t v (t.attempts t.asked) >>= fun sig =>
    pure ({ t with stage := .ask, waits := [], attempts := fun j => if j = t.asked then none else t.attempts j }, sig.elim .failed .signed)
theorem responded_eq (v : List Bytes) : t.responded φ s v =
    need ((t.stage = .respond ∨ t.stage = .again) ∧ v.length = t.pending.length) .refused >>= fun _ => need ([] ∉ v) .nobody >>= fun _ =>
    need (∀ a < s.ρ.T, (kept t v).given[a]! = [] ∨ (kept t v).Echoes a (kept t v).given[a]!) .stale >>= fun _ =>
    if (kept t v).pending ≠ [] then need (t.stage = .respond) .waited >>= fun _ =>
      pure ({ kept t v with stage := .waiting }, .waiting (kept t v).pending)
    else closed φ s (kept t v) ((kept t v).given.map (·.drop 16)) := by
  unfold Desk.responded closed
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => if_congr Iff.rfl rfl ?_)))
  refine congrArg _ (funext fun _ => ?_)
  show _ = ended φ s (kept t v) _ (t.attempts t.asked) >>= _
  generalize t.attempts t.asked = a
  rcases a with _ | ⟨_, _, _, _, _, _ | z⟩
  · rfl
  · rfl
  · simp only [ended, bind_assoc]; rfl
theorem mem_pending {a : ℕ} : a ∈ t.pending ↔ a < t.given.length ∧ t.given[a]! = [] := by
  simp only [Desk.pending, List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem keep_spec (hw : u.waits.val.map (bytes ·.val) = t.waits) (hg : owned u.given.val = t.given) (pl : Slice Usize)
    (hp : nats pl.val = t.pending) (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = t.pending.length) : coordinator.Session.keep u pl v
      ⦃ w => ∃ gi, w = { u with given := gi } ∧ owned gi.val = (kept t (owned v.val)).given ⦄ := by
  have lp : pl.val.length = t.pending.length := by rw [← hp, nats_length]
  have lg : u.given.val.length = t.given.length := by rw [← hg, owned_length]
  have nd : t.pending.Nodup := List.nodup_range.filter _
  unfold coordinator.Session.keep coordinator.Session.keep_loop
  refine index_loop _ (fun k (w : coordinator.Session) => ∃ gi, w = { u with given := gi } ∧ gi.val.length = t.given.length ∧
    ∀ a < t.given.length, bytes (gi.val[a]!).val = let b := (owned v.val)[t.pending.idxOf a]!
      if a ∈ t.pending.take k ∧ ¬ t.Waits a b then b else t.given[a]!) _ _ _ _ (by simp)
    ⟨u.given, rfl, lg, fun a ha => by rw [← owned_get _ (by omega), hg]; simp⟩ ?_ ?_
  · rintro k it it' _ hk e ⟨gi, rfl, i1, i2⟩
    have hk : k.val < t.pending.length := by simpa [lp] using hk
    unfold coordinator.Session.keep_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index pl k (by omega)) fun a ha => spec_bind (slice_index v k (by omega)) fun b hb => ?_
    have ea : a.val = t.pending[k.val] := by rw [ha, ← nats_get _ (by omega), hp, getElem!_pos t.pending _ hk]
    have ia : t.pending.idxOf a.val = k.val := by rw [ea]; exact nd.idxOf_getElem _ _
    have la : a.val < t.given.length := (mem_pending.1 (ea ▸ List.getElem_mem hk)).1
    have eb : (owned v.val)[k.val]! = bytes b.val := by rw [owned_get _ (by omega), hb]
    have more (c : ℕ) : c ∈ t.pending.take (k.val + 1) ↔ c ∈ t.pending.take k.val ∨ c = a.val := by
      rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton, ea]
    refine spec_bind (is_wait_spec (t := t) (by exact hw) a b.deref) fun c hc => ?_
    rw [deref_val] at hc
    split <;> rename_i d
    · refine (spec_ok _).2 ⟨_, rfl, gi, rfl, i1, fun j hj => (i2 j hj).trans (if_congr (and_congr_left fun z => ?_) rfl rfl)⟩
      rw [more]
      refine (or_iff_left ?_).symm
      rintro rfl
      exact z (by rw [ia, eb]; exact hc.1 d)
    · refine spec_bind (slice_index v k (by omega)) fun b' hb' => ?_
      obtain rfl : b' = b := hb'.trans hb.symm
      rw [vec_clone, bind_tc_ok]
      refine spec_bind (slice_index pl k (by omega)) fun a' ha' => ?_
      obtain rfl : a' = a := ha'.trans ha.symm
      refine spec_bind (vec_index_mut gi a' (by omega)) ?_
      rintro ⟨o, back⟩ ⟨-, hb⟩
      refine (spec_ok _).2 ⟨_, rfl, back b', rfl, by rw [hb, List.length_set, i1], fun j hj => ?_⟩
      rw [hb, get_set _ _ _ _ (by omega)]
      split <;> rename_i z
      · subst z
        rw [ia, eb, if_pos ⟨(more _).2 (.inr rfl), mt hc.2 d⟩]
      · exact (i2 j hj).trans (if_congr (and_congr_left fun _ => by rw [more, or_iff_left z]) rfl rfl)
  · rintro it it' _ e ⟨gi, rfl, i1, i2⟩
    unfold coordinator.Session.keep_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, gi, rfl, List.ext_getElem (by simp [owned_length, kept, i1]) fun a h1 h2 => ?_⟩
    have ha : a < t.given.length := by simpa [kept] using h2
    rw [← getElem!_pos (owned gi.val) a h1, owned_get _ (by omega), i2 a ha, slen, lp, List.take_length]
    simp only [kept, List.getElem_map, List.getElem_range]

theorem kept_echo_spec (hu : IsDesk φ s F u t) (lg : t.given.length = s.ρ.T) :
    coordinator.Session.kept_echo u ⦃ r => r = true ↔ ∀ a < s.ρ.T, t.given[a]! = [] ∨ t.Echoes a t.given[a]! ⦄ := by
  have hg := hu.last.2.2.1
  have lu : u.given.val.length = s.ρ.T := by rw [← lg, ← hg, owned_length]
  have le : u.echoes.val.length = s.ρ.T := by rw [← hu.echoes.2, ← hu.echoes.1, List.length_map]
  unfold coordinator.Session.kept_echo coordinator.Session.kept_echo_loop
  refine spec_mono (all_loop _ (fun a => t.given[a]! = [] ∨ t.Echoes a t.given[a]!) 0#usize u.given.len true (by simp) ?_ ?_)
    fun r hr => by simpa [lu] using hr
  · intro l it it' a _ hl e
    have hl : l.val < s.ρ.T := by simpa [lu] using hl
    unfold coordinator.Session.kept_echo_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index u.given l (by omega)) fun c hc => ?_
    have ec : t.given[l.val]! = bytes c.val := by rw [← hg, owned_get _ (by omega), hc]
    have en : bytes c.val = [] ↔ c.val.isEmpty = true := by simp [bytes]
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ t.given[l.val]! = [] ∨ t.Echoes l.val t.given[l.val]!) ?_
      fun b hb => (spec_ok _).2 ⟨_, rfl, by rw [Bool.and_eq_true, hb]⟩
    rw [ec, en]
    split <;> rename_i d
    · exact (spec_ok _).2 (by simp [d])
    refine spec_bind (vec_index u.echoes l (by omega)) fun w hw => spec_bind (vec_index u.given l (by omega)) fun c' hc' => ?_
    obtain rfl : c' = c := hc'.trans hc.symm
    have ea : t.echoes[l.val]! = bytes w.val := by
      rw [← hu.echoes.1, getElem!_pos (List.map _ _) _ (by simp; omega), List.getElem_map, hw, getElem!_pos u.echoes.val _ (by omega)]
    refine spec_mono (echoed_spec w c'.deref) fun b ⟨b1, _⟩ => ?_
    rw [b1, deref_val, or_iff_right d, Desk.Echoes, ea]
  · intro it it' a e
    simp [coordinator.Session.kept_echo_loop.body, e]

theorem responded_spec (C : Laws φ) (h : IsCoordinator y s F) (hu : IsDesk φ s F u t) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.responded u y v
      ⦃ (Gives (fun r z => IsDesk φ s F r.1 z.1 ∧ answer r.2 = z.2) · (t.responded φ s (owned v.val))) ⦄ := by
  have ⟨_, _⟩ := h.row.sizes.T
  have ek : u.fd = y.file.fd := Std.Array.ext _ _ (bytes_injective (hu.fd.1.trans (hu.fd.2.trans h.file.1.names.2.symm)))
  unfold coordinator.Session.responded coordinator.Coordinator.group
  rw [responded_eq, owned_length]
  refine spec_bind (pending_spec hu.last.2.2.1) fun pl hpl => ?_
  have lp : pl.val.length = t.pending.length := by rw [← hpl, nats_length]
  simp only [stage_eq, array_ne, bind_tc_ok]
  rw [if_neg (by simp [ek])]
  by_cases st : t.stage = .respond ∨ t.stage = .again
  swap
  · rw [if_neg fun z => st (.inl (by rw [← hu.stage, of_decide_eq_true z]; rfl)),
      if_neg fun z => st (.inr (by rw [← hu.stage, of_decide_eq_true z]; rfl)), spec_ok, need_neg fun z => st z.1]
    rfl
  have r6 : t.stage.rank = 6 := by rcases st with e | e <;> rw [e] <;> rfl
  have ⟨l1, l2, l3⟩ := hu.last.2.2.2 (st.elim .inl fun z => .inr (.inr z))
  have rd := hu.rounds.2
  have lk : (kept t (owned v.val)).given.length = s.ρ.T := by simpa [kept] using l3
  have fs : u.stage = .Respond ∧ t.stage = .respond ∨ u.stage = .Again ∧ t.stage = .again :=
    st.imp (fun z => ⟨stage_inj (hu.stage.trans z), z⟩) fun z => ⟨stage_inj (hu.stage.trans z), z⟩
  rcases fs with ⟨e, st'⟩ | ⟨e, st'⟩
  on_goal 1 => rw [if_pos (by simp [e])]
  on_goal 2 => rw [if_neg (by simp [e]), if_pos (by simp [e])]
  all_goals
    split <;> rename_i c
    · rw [spec_ok, need_neg fun z => by have := z.2; scalar_tac]; rfl
    have lv : v.val.length = t.pending.length := by scalar_tac
    rw [need_pos ⟨st, lv⟩, ok_bind]
    refine spec_bind (present_spec v) fun r hr => try_bind hr (fun _ => passed_on _) fun _ _ _ _ => ?_
    refine spec_bind (keep_spec hu.last.2.1 hu.last.2.2.1 pl.deref (by rwa [deref_val]) v lv) ?_
    rintro _ ⟨gi, rfl, hg⟩
    have hw : IsDesk φ s F { u with given := gi } (kept t (owned v.val)) :=
      { hu with last := ⟨hu.last.1, hu.last.2.1, hg, fun _ => ⟨l1, l2, lk⟩⟩ }
    have e1 : (kept t (owned v.val)).stage.rank = 6 := r6
    have e2 : (kept t (owned v.val)).last.length = s.ρ.T ∧ (kept t (owned v.val)).waits.length = s.ρ.T := ⟨l1, l2⟩
    generalize kept t (owned v.val) = t' at hw lk e1 e2
    generalize ({ u with given := gi } : coordinator.Session) = w at hw
    have rd := hw.rounds.2
    refine spec_bind (kept_echo_spec hw lk) fun b hb => ?_
    split <;> rename_i d
    swap; · rw [spec_ok, need_neg (mt hb.2 d)]; rfl
    rw [need_pos (hb.1 d), ok_bind]
    refine spec_bind (pending_spec hw.last.2.2.1) fun wt hwt => ?_
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
    have en : t'.pending = [] ↔ wt.val.isEmpty = true := by simp [← hwt, nats]
    split <;> rename_i d'
    swap
    · rw [if_pos (mt en.1 d'), spec_ok]
      first
      | rw [need_pos st']
        exact ⟨next hw (by omega) (st := .waiting) ⟨rfl, by decide⟩ ⟨hw.rounds.1, by simp only [Stage.rank]; omega⟩ hw.asks hw.echoes hw.vw
          ⟨hw.high.1, fun _ => hw.high.2 (by omega)⟩ (hw.attempts (by omega)) hw.ctx hw.msg hw.asked
          ⟨hw.last.1, hw.last.2.1, hw.last.2.2.1, fun _ => ⟨e2.1, e2.2, lk⟩⟩, congrArg Answer.waiting hwt⟩
      | rw [need_neg (by simp [st'])]; rfl
    rw [if_neg (not_not.2 (en.2 d'))]
    have full (a) (ha : a < s.ρ.T) : t'.given[a]! ≠ [] := fun z => by
      simpa [en.2 d'] using mem_pending.2 ⟨lk ▸ ha, z⟩
    have lw : w.given.val.length = s.ρ.T := by rw [← lk, ← hw.last.2.2.1, owned_length]
    refine spec_bind (bodies_spec (s := s) (t := t') _ (by rw [deref_val]; exact hw.echoes) w.given.deref (by rwa [deref_val])) fun r hr => ?_
    rw [deref_val, hw.last.2.2.1, heard, need_pos fun z => all_of_places lk (P := (· ≠ [])) full _ z rfl,
      need_pos fun a ha => (hb.1 d a ha).resolve_left (full a ha)] at hr
    obtain ⟨o⟩ | _ := r
    swap; · exact hr.elim
    obtain ⟨eo, lo⟩ := hr
    rw [try_ok, bind_tc_ok, ← eo, closed]
    refine spec_bind (unframed_spec h.row o.deref (by simp; omega)) fun f hf => ?_
    rw [deref_val, lo] at hf
    refine fits_bind _ hw.party f hf (fun _ => passed_on _) fun _ fits => ?_
    replace fits := all_of_places ((owned_length _).trans lo) fits
    refine spec_bind (finish_spec C h.group hw (by omega) o.deref ⟨by simpa using lo, by rwa [deref_val]⟩) fun r hr => ?_
    rw [deref_val] at hr
    refine try_bind hr (fun _ => passed_on _) fun sig _ _ hs => ?_
    have py := hw.attempts (by omega)
    refine spec_bind (vec_index_mut w.attempts w.asked (by rw [py.1, hw.asked.1]; exact hw.asked.2)) ?_
    rintro ⟨_, back⟩ ⟨-, hb⟩
    have py' : Plays φ s.ρ (back none).val fun j => if j = t'.asked then none else t'.attempts j := by
      rw [hb, hw.asked.1]
      exact (py.set hw.asked.2 .none).congr fun j _ => Function.update_apply _ _ _ _
    have fin := next hw (by omega) (b := .Ask) (st := .ask) (wa := alloc.vec.Vec.new _) (Wa := []) ⟨rfl, by decide⟩
      ⟨hw.rounds.1, by simp only [Stage.rank]; omega⟩ hw.asks hw.echoes hw.vw ⟨hw.high.1, fun _ => hw.high.2 (by omega)⟩ py' hw.ctx hw.msg
      hw.asked ⟨hw.last.1, rfl, hw.last.2.2.1, by simp [Stage.Asking]⟩
    subst hs
    cases sig <;> exact (spec_ok _).2 ⟨fin, rfl⟩

theorem again_spec (h : IsCoordinator y s F) (hu : IsDesk φ s F u t) :
    coordinator.Session.again u y ⦃ (Gives (Asks (IsDesk φ s F)) · t.again) ⦄ := by
  unfold coordinator.Session.again Desk.again
  refine spec_bind (advance_at h hu .Waiting .Again _ (st := .waiting) rfl h.row.t) ?_
  rintro ⟨r, u'⟩ hr
  simp only [uncurry_apply_pair]
  simp only [and_true] at hr
  refine try_bind hr (fun _ => passed_on _) ?_
  rintro _ _ - ⟨st, rfl⟩
  have ⟨l0, l1, l2, l3⟩ := hu.last
  have ⟨m0, m1, m2⟩ := l3 (.inr (.inl st))
  refine spec_bind (pending_spec (t := t) (by exact l2)) fun pl hpl => ?_
  have lp : pl.val.length = t.pending.length := by rw [← hpl, nats_length]
  have := pl.property
  refine spec_bind (Pₘ := fun r : coordinator.Session × alloc.vec.Vec (alloc.vec.Vec U8) => r.1 = { u with stage := .Again } ∧
    owned r.2.val = t.pending.map (t.last[·]!)) ?_ ?_
  · unfold coordinator.Session.again_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec U8)) => owned r.val = (t.pending.take k).map (t.last[·]!)) _ _ _ _
      (by simp) rfl ?_ ?_
    · intro k it it' r hk e hr
      have hk : k.val < t.pending.length := by simpa [lp] using hk
      have lr : r.val.length = k.val := by have := congrArg List.length hr; simp [owned_length] at this; omega
      unfold coordinator.Session.again_loop.body
      simp only [e, bind_tc_ok, vec_clone]
      refine spec_bind (vec_index pl k (by omega)) fun a ha => ?_
      have ea : t.pending[k.val]! = a.val := by rw [ha, ← nats_get _ (by omega), hpl]
      have la : a.val < u.last.val.length := by
        rw [← owned_length, l0, m0, ← m2, ← ea]; exact (mem_pending.1 (Basics.get_mem hk)).1
      refine spec_bind (vec_index u.last a la) fun b hb => ?_
      refine spec_bind (alloc.vec.Vec.push_spec r b (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [map_take _ _ hk, ← hr, ea, ← l0, owned_get _ la, ← hb, hz]; simp [owned]
    · intro it it' r e hr
      unfold coordinator.Session.again_loop.body
      simp only [e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [lp])] at hr⟩
  rintro ⟨_, o⟩ ⟨rfl, ho⟩
  have rd := hu.rounds.2
  simp only [st, Stage.rank] at rd
  exact (spec_ok _).2 ⟨next hu (rank_ge st (by decide)) (st := .again) ⟨rfl, by decide⟩ ⟨hu.rounds.1, by simp only [Stage.rank]; omega⟩ hu.asks
    hu.echoes hu.vw ⟨hu.high.1, fun _ => hu.high.2 (rank_ge st (by decide))⟩ (hu.attempts (rank_ge st (by decide))) hu.ctx hu.msg hu.asked
    ⟨l0, l1, l2, fun _ => ⟨m0, m1, m2⟩⟩, ho⟩
end Refine.RimeEarned.Co
