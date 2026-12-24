import Refine.Seed.Proof.Batch.Stages

/-! # Posts that come late, beside the seeds -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}

open _root_.Seed.Phase (note late recorded under catchUp joinsIn)

variable [varve_keys.Ext]

theorem holds_spec {first tw x} (hn : st.n.val ≤ 128) (hf : ∀ s j y, first s j = some y → j ∈ committee st)
    (h : Rec st first tw x) (s : varve_keys.batch.Step) (hs : (toStep s).noted) (ps : Slice log.Post)
    (hp : ∀ p ∈ ps.val, p.sender.val < 3329) :
    varve_keys.blame.Record.holds x s ps ⦃ y => y = true ↔ ∀ p ∈ ps.val, (first (toStep s) (pt p.sender)).isSome ⦄ := by
  unfold varve_keys.blame.Record.holds varve_keys.blame.Record.holds_loop
  refine spec_mono (all_loop _ (fun i => ∀ p ∈ ps.val[i]?, (first (toStep s) (pt p.sender)).isSome) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e
    have hi : i.val < ps.val.length := by simpa using hi
    unfold varve_keys.blame.Record.holds_loop.body
    simp only [e, bind_tc_ok]
    cases y
    · exact ret ⟨_, rfl, by simp⟩
    · simp only [if_true]
      step as ⟨p, ep⟩
      (try dsimp only); refine spec_bind (find_spec hn hf h s hs p.sender (hp p (ep ▸ List.getElem_mem hi))) ?_; rintro o ho
      refine ret ⟨_, rfl, ?_⟩
      simp only [List.getElem?_eq_getElem hi, ← ep, Option.mem_def, Option.some.injEq, forall_eq', true_and]
      cases o with
      | none => rw [show first _ _ = none from ho]; simp
      | some a => obtain ⟨_, y, e', -⟩ := ho; rw [e']; simp
  · intro it it' y e
    unfold varve_keys.blame.Record.holds_loop.body
    simp only [e, bind_tc_ok]
    exact ret rfl
  · intro y hy
    rw [hy]
    refine ⟨fun a p hp => ?_, fun a => ⟨rfl, fun j _ _ p hp => a p (List.mem_of_getElem? hp)⟩⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact a.2 i (by simp) (by simpa using hi) _ (List.getElem?_eq_getElem hi)

variable (H γ π m c t r) in
/-- Within the late notes: the code has noted what the state n has, and the steps L are still to come. -/
structure Mid (b : List ℕ) (n : Member F (types st)) (L : List Step) (r' : varve_keys.batch.Member) : Prop where
  code : r' = { r with frame := r'.frame, record := r'.record }
  before : ∀ s ∈ L, Before H γ π m c t b n s
  record : ∃ tw ⊆ activeOf st m, Rec st (trailTo H st γ π m c t b n).first tw r'.record ∧
    (¬ Repeats H st γ π m c t b → tw = n.twice)

omit [varve_keys.Ext] in
theorem under_at {b k s} (hk : contexts H st γ π m c t b s = k) (j : F) :
    (under (inboxOf H st γ π m c t b) k).1 s j = (postOf H st π m c b k s j).map (bodyOf H st π m s j) := by
  simp only [under, inboxOf, inboxAt, hk]
  cases postOf H st π m c b k s j <;> simp

section
variable (w : World H st γ π c m t r) (hl : m.last = some .reveal) {b : Slice U8} (hb : Log.entriesFrom (nats b.val) 0 ≠ none)
include w hl hb

theorem note_step {n n' : Member F (types st)} {L r'} (s : varve_keys.batch.Step) (hs : (toStep s).noted)
    (h : Mid H γ π c m t r (nats b.val) n (toStep s :: L) r') (hL : toStep s ∉ L) (ctx : Std.Array U8 48#usize) {k}
    (hc : dig ctx = contextOf st k) (hk : contexts H st γ π m c t (nats b.val) (toStep s) = k)
    (hn : n' = if 21 ≤ number (toStep s) then note (planOf H st γ m) n (inboxOf H st γ π m c t (nats b.val)) k (toStep s)
      else late (planOf H st γ m) n (inboxOf H st γ π m c t (nats b.val)) k (toStep s)) :
    varve_keys.batch.Member.note r' st ctx s b ⦃ o => ∃ x, o = (.Ok (), { r' with record := x }) ∧
      Mid H γ π c m t r (nats b.val) n' L { r' with record := x } ⦄ := by
  obtain ⟨c1, c2, tw, c3, c4, c5⟩ := h
  have B := c2 _ List.mem_cons_self
  unfold varve_keys.batch.Member.note
  (try dsimp only); refine spec_bind (w.read r' (by rw [c1]) (by rw [c1]) (by rw [c1]) ctx hc s b) ?_; rintro o ho
  rw [if_neg hb] at ho
  obtain ⟨ps, rfl, hp, -⟩ := ho
  have doit : n' = note (planOf H st γ m) n (inboxOf H st γ π m c t (nats b.val)) k (toStep s) →
      (do let x ← varve_keys.blame.Record.note r'.record s ps.slice b
          ok ((.Ok () : core.result.Result Unit Abort), { r' with record := x })) ⦃ o => ∃ x, o = (.Ok (), { r' with record := x }) ∧
        Mid H γ π c m t r (nats b.val) n' L { r' with record := x } ⦄ := by
    rintro rfl
    (try dsimp only); refine spec_bind (note_model w.ok w.inv s hs B hk ps.slice hp c4 c3) ?_; rintro x ⟨d1, tw', d2, d3, d4⟩
    exact ret ⟨x, rfl, by rw [c1], fun u hu => d1 u (fun e => hL (e ▸ hu)) (c2 u (List.mem_cons_of_mem _ hu)), tw', d2, d3,
      fun g => d4 (c5 g) fun ⟨j, a⟩ => g ⟨_, j, .inr hl, a⟩⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  split
  swap
  · rename_i tm
    refine doit (hn.trans ?_)
    split
    · rfl
    · exact if_pos (.inl tm)
  rename_i tm
  (try dsimp only); refine spec_bind (step_add 4#isize (by simp)) ?_; rintro i hi
  have e21 : (IScalar.hcast .U8 i).val = 21 := by
    have : ((IScalar.hcast .U8 i).val : ℤ) = 21 := hi.trans (by simp)
    omega
  have e8 := bstep8 s
  split
  · rename_i d
    exact doit (hn.trans (if_pos (by rw [← e8, ← e21]; exact d)))
  rename_i d0
  rw [if_neg (by rw [← e8, ← e21]; exact d0)] at hn
  obtain ⟨H', run, step, keys, hr⟩ := hp.reads
  (try dsimp only); refine spec_bind (holds_spec w.ok.2.1 (fun s j y hy => active_sub m (trail_active w.inv hy)) c4 s hs ps.slice fun p a => by
    have := hr.range p a; have := w.ok.2.1; omega) ?_; rintro y hy
  have iff : y = true ↔ ∀ j ∈ active (planOf H st γ m) n,
      ((under (inboxOf H st γ π m c t (nats b.val)) k).1 (toStep s) j).isSome → (n.seen (toStep s) j).isSome := by
    simp only [hy, B.kept, under_at hk, Option.isSome_map, slice_val]
    refine ⟨fun a j _ d => ?_, fun a p d => a _ ?_ (by rw [hr.at w.ok.2.1 d]; rfl)⟩
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 d
      obtain ⟨p, e1, rfl, -⟩ := (hr.inbox j z).1 hz
      exact a p e1
    · rw [active_planOf, active_congr B.out]; exact hp.active p d
  split
  · exact doit (hn.trans (if_pos (.inr (iff.1 ‹_›))))
  · rename_i d
    rw [late, if_neg fun a => a.elim (· tm) fun a => d (iff.2 a)] at hn
    subst hn
    exact ret ⟨r'.record, rfl, c1, fun u hu => c2 u (List.mem_cons_of_mem _ hu), tw, c3, c4, c5⟩
end

/-! ## The frame of late joins -/

omit [varve_keys.Ext] in
theorem members_ne (a b : alloc.vec.Vec U16) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU16 a b ⦃ r => r = true ↔ nats a.val ≠ nats b.val ⦄ := by
  have key : ∀ u v : List U16, u.length = v.length → (u.zip v).anyM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqU16.ne x0 x1) = .ok (decide (u ≠ v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v =>
        have := ih v (by simpa using h)
        by_cases e : x = y
        · simpa [e] using this
        · have e' : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
          simp [e, e', pure]
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · exact (key _ _ ‹_›) ▸ (spec_ok _).2 (decide_eq_true_iff.trans
      (List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq).eq_iff.not.symm)
  · exact (spec_ok _).2 ⟨fun _ h => ‹¬ _› (by simpa using congrArg List.length h), fun _ => rfl⟩

/-- The frame that the joins x give: its members are the active parties exactly if all joined, and then it is the
machine's. -/
theorem frame_model (w : World H st γ π c m t r) {b : Slice U8} (ps : Slice log.Post) {x} (h : Sees st (activeOf st m) b ps.val x)
    {J : F → Option (List ℕ)}
    (hJ : ∀ j, J j = (x j).bind fun y => if y.body.length = 1568 ∧ H.S.kemValid y.body then some y.body else none) :
    count.frame st.n r.base 0#usize ps b ⦃ fr => (nats fr.members.val = nats r.active.val ↔ ∀ j ∈ activeOf st m, J j ≠ none) ∧
      ((∀ j ∈ activeOf st m, J j ≠ none) → varve_keys.batch.sharings st fr ⦃ fr1 => ∀ a d,
        Framed H st γ { m with joins := some J, seen := a, twice := d } fr1 ⦄) ⦄ := by
  have hn := w.ok.2.1
  obtain ⟨H', run0, step0, keys0, hR⟩ := h.reads
  obtain ⟨G, hG⟩ : ∃ G, G = ps.val.filter fun p => (spanOf b.val p.body).length = 1568 + 0 ∧
    H.S.kemValid ((spanOf b.val p.body).take 1568) := ⟨_, rfl⟩
  have PJ : present (parties st) J = G.map fun p => (pt p.sender, spanOf b.val p.body) := by
    rw [funext hJ, hR.present hn (parties_rises hn), hG, ← filterMap_if]
    refine List.filterMap_congr fun p hp => ?_
    rw [if_pos ((mem_parties hn).2 (hR.party hn hp))]
    have : (msgOf b.val p).body.length = 1568 ∧ H.S.kemValid (msgOf b.val p).body ↔
        decide ((spanOf b.val p.body).length = 1568 + 0 ∧ H.S.kemValid ((spanOf b.val p.body).take 1568)) = true := by
      simp only [msgOf, decide_eq_true_eq, Nat.add_zero]
      exact and_congr_right fun d => by rw [List.take_of_length_le d.le]
    by_cases d : (msgOf b.val p).body.length = 1568 ∧ H.S.kemValid (msgOf b.val p).body
    · rw [if_pos d, if_pos (this.1 d)]; rfl
    · rw [if_neg d, if_neg (mt this.2 d)]; rfl
  have Gs : ∀ p ∈ G, p ∈ ps.val := fun p hp => List.mem_of_mem_filter (hG ▸ hp)
  have JA : ∀ j, (J j).isSome → j ∈ activeOf st m := fun j a => by
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 a
    obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.1 (hJ j ▸ e)
    obtain ⟨p, hp, rfl, -⟩ := (hR.inbox j y).1 hy
    exact h.active p hp
  generalize hD : _root_.Seed.Session.dom (p := Session.model st) () J = D
  have nm : numbers D = nats (G.map (·.sender)) := by
    rw [numbers, ← hD, rising_dom hn, PJ, nats, List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left fun p hp => hR.pt_val hn (Gs p hp)
  have DA : D = activeOf st m ↔ ∀ j ∈ activeOf st m, J j ≠ none := by
    rw [← hD]
    constructor
    · rintro e j hj; rw [← e] at hj; exact Option.isSome_iff_ne_none.1 (mem_dom.1 hj).2
    · intro a; ext j; rw [mem_dom]
      exact ⟨fun d => JA j d.2, fun d => ⟨committee_eq hn ▸ active_sub m d, Option.isSome_iff_ne_none.2 (a j d)⟩⟩
  have lp := hR.length hn
  refine spec_mono (frame_spec w.S w.big st.n r.base 0#usize (by simp) (by omega) (fun p hp => (hR.within p hp).1)
    fun p hp => by have := hR.range p hp; omega) ?_
  rintro fr ⟨f1, f2, f3, f4, f5⟩
  simp only [show (0#usize : Usize).val = 0 from rfl, ← hG] at f3 f4 f5
  refine ⟨?_, fun all => ?_⟩
  · rw [f3, ← nm, show nats r.active.val = numbers (activeOf st m) from w.active, ← DA]
    exact ⟨fun e => by rw [← rising_toFinset D, ← numbers_cast, e, numbers_cast, rising_toFinset], fun e => by rw [e]⟩
  have lm : fr.members.val.length = #(activeOf st m) := by
    rw [← numbers_length, ← DA.2 all, nm, f3]; simp [nats]
  refine spec_mono (sharings_spec (hr := w.ready) fr w.many lm f2) ?_
  rintro fr1 ⟨g1, g2⟩ a d
  have jd : Joined H (activeOf st m) J := ⟨fun j => ⟨JA j, fun e => Option.isSome_iff_ne_none.2 (all j e)⟩, fun j y hy => by
    obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 (hJ j ▸ hy)
    split at e
    · rename_i d; obtain rfl := Option.some.inj e; exact d
    · cases e⟩
  have PA : present (rising (activeOf st m)) J = present (parties st) J :=
    present_congr (rising_rises _) (parties_rises hn) fun j a => by
      rw [mem_rising, mem_parties hn, ← committee_eq hn]
      exact ⟨fun d => ⟨active_sub m d.1, d.2⟩, fun d => ⟨JA j (by rw [d.2]; rfl), d.2⟩⟩
  have Gl : ∀ p ∈ G, (spanOf b.val p.body).length = 1568 := fun p hp => by
    have := (List.mem_filter.1 (hG ▸ hp)).2; simp only [decide_eq_true_eq] at this; exact this.1
  refine ⟨w.many, ⟨J, rfl, jd, ?_⟩, ?_, by rw [g1]; exact f1, ?_, g2⟩
  · rw [g1]
    refine f4.trans (Eq.trans ?_ (congrArg (List.map (·.2)) (PA.trans PJ)).symm)
    rw [List.map_map]
    exact List.map_congr_left fun p hp => List.take_of_length_le (Gl p hp).le
  · rw [g1]
    refine f5.trans ?_
    rw [w.base]
    refine congrArg (H.S.run _) (Eq.trans ?_ (congrArg (List.flatMap fun y => y.1.val :: y.2) PJ).symm)
    rw [List.flatMap_map]
    exact List.flatMap_congr fun p hp => by rw [hR.pt_val hn (Gs p hp)]
  · rw [g1]; show nats fr.members.val = _; rw [f3, ← nm, DA.2 all]; rfl

/-! ## All late notes -/

omit [varve_keys.Ext] in
theorem Mid.joins {b n L r'} (h : Mid H γ π c m t r b n L r') (J) (fr) :
    Mid H γ π c m t r b { n with joins := J } L { r' with frame := fr } :=
  ⟨by rw [h.code], fun s hs => ⟨(h.before s hs).out, (h.before s hs).seen, (h.before s hs).kept⟩, h.record⟩

theorem catch_up_spec (w : World H st γ π c m t r) (hl : m.last = some .reveal) (b : Slice U8) :
    varve_keys.batch.Member.catch_up r st b ⦃ o => if Log.entriesFrom (nats b.val) 0 = none then o = (.Err .Malformed, r) else
      let n := catchUp (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val))
      ∃ r', o = (.Ok (), r') ∧ Mid H γ π c m t r (nats b.val) n [] r' ∧ (n.joins = none → r'.frame = none) ∧
        (n.joins.isSome → ∃ fr, r'.frame = some fr ∧ Framed H st γ n fr) ⦄ := by
  unfold varve_keys.batch.Member.catch_up
  by_cases hb : Log.entriesFrom (nats b.val) 0 = none
  · simp only [if_pos hb]
    unfold varve_keys.batch.Member.note
    simp only [bind_assoc]
    (try dsimp only); refine spec_bind (w.read r rfl rfl rfl r.base (k := .name (nameOf (planOf H st γ m) m)) w.base .Join b) ?_; rintro o ho
    rw [if_pos hb] at ho
    subst ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret rfl
  simp only [if_neg hb]
  obtain ⟨k1, k2, -, k4, k5, k6, k7⟩ := contexts_reveal (H := H) (γ := γ) (π := π) (c := c) (t := t) hl (nats b.val)
  have hI := w.inv.catchUp hl (nats_lt b.val)
  have first := catchUp_first (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val))
  have rec4 := recorded_fourth (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val))
  obtain ⟨a, d, en, ea⟩ := catchUp_shape (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val))
  dsimp only at hI
  generalize catchUp (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) = n at *
  have pl : planOf H st γ n = planOf H st γ m := by rw [en]; rfl
  have hrun : ∀ fr, Framed H st γ n fr → dig fr.run =
      contextOf st (runAfter (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val))) := fun fr hf => by
    rw [hf.run, pl, en]; rfl
  have hcount : ∀ fr, Framed H st γ n fr → ¬ Unjoined (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) → ∀ u,
      (∃ tw ⊆ activeOf st m, Rec st (trailTo H st γ π m c t (nats b.val)
        (fourth (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)))).first tw u ∧ (¬ Repeats H st γ π m c t (nats b.val) →
        tw = (fourth (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val))).twice)) →
      varve_keys.blame.Record.counted u fr ⦃ z => dig z = contextOf st (.counted (recorded (planOf H st γ m) n)) ⦄ := by
    intro fr hf hu u M
    obtain ⟨tw, -, R, -⟩ := M
    refine pl ▸ counted_first w.ok hI w.calls hf R (fun s j y hy => active_sub m (trail_active w.inv hy)) (funext fun j => ?_)
    rw [if_neg hu] at ea
    simp only [trailTo, ← ea, en]
  have last : ¬ Unjoined (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) → n = note (planOf H st γ m)
      (late (planOf H st γ m) (fourth (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)))
        (inboxOf H st γ π m c t (nats b.val)) (.counted (recorded (planOf H st γ m) n)) .spread)
      (inboxOf H st γ π m c t (nats b.val)) (.counted (recorded (planOf H st γ m) n)) .gather := fun hu => by
    rw [rec4 hu]; exact first.trans (if_neg hu)
  have M0 : Mid H γ π c m t r (nats b.val) m [.join, .decide, .deal, .state, .spread, .gather] r :=
    ⟨rfl, fun s _ => (before_start w.inv _ s).1, m.twice, w.inv.twice,
      (before_start w.inv (nats b.val) .join).2 ▸ w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ => rfl⟩
  (try dsimp only); refine spec_bind (note_step w hl hb .Join rfl M0 (by simp [toStep]) r.base (k := .name (nameOf (planOf H st γ m) m)) w.base k1 (if_neg (by decide)).symm) ?_; rintro _ ⟨x1, rfl, M1⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (note_step w hl hb .Decide rfl M1 (by simp [toStep]) r.base (k := .name (nameOf (planOf H st γ m) m)) w.base k2 (if_pos (by decide)).symm) ?_; rintro _ ⟨x2, rfl, M2⟩
  replace M2 : Mid H γ π c m t r (nats b.val) (second (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)))
    [.deal, .state, .spread, .gather] { r with record := x2 } := M2
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  cases hm : m.joins with
  | some J =>
    obtain ⟨fr, ef, hf0⟩ := w.frame.2 (by rw [hm]; rfl)
    have hu : ¬ Unjoined (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) := fun a => by rw [a.1] at hm; cases hm
    have ej : joinsAfter (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) = m.joins := by
      rw [joinsAfter, if_neg hu, hm]; rfl
    have hf : Framed H st γ n fr := by
      rw [en, ej]; exact ⟨hf0.many, hf0.joined, hf0.run, hf0.n, hf0.members, hf0.sharings⟩
    have M := M2.joins (joinsAfter (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val))) r.frame
    simp only [ef, Option.isNone_some, Bool.false_eq_true, if_false, varve_keys.batch.need, wraps, bind_tc_ok] at M ⊢
    (try dsimp only); refine spec_bind (note_step w hl hb .Deal rfl M (by simp [toStep]) fr.run (hrun fr hf) k4 (if_neg (by decide)).symm) ?_; rintro _ ⟨x3, rfl, M3⟩
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (note_step w hl hb .State rfl M3 (by simp [toStep]) fr.run (hrun fr hf) k5 (if_neg (by decide)).symm) ?_; rintro _ ⟨x4, rfl, M4⟩
    simp only [wraps, bind_tc_ok, uncurry_apply_pair, varve_keys.batch.need]
    (try dsimp only); refine spec_bind (hcount fr hf hu x4 M4.record) ?_; rintro dg hd
    (try dsimp only); refine spec_bind (note_step w hl hb .Spread rfl M4 (by simp [toStep]) dg hd k6 (if_neg (by decide)).symm) ?_; rintro _ ⟨x5, rfl, M5⟩
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    refine spec_mono (note_step w hl hb .Gather rfl M5 (by simp) dg hd k7 ((last hu).trans (if_pos (by decide)).symm)) ?_
    rintro _ ⟨x6, rfl, M6⟩
    exact ⟨_, rfl, M6, fun a => absurd hf.joined (by simp [a]), fun _ => ⟨fr, rfl, hf⟩⟩
  | none =>
    have ef0 := w.frame.1 hm
    have stay : Unjoined (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) → ∃ r',
        ((.Ok (), { r with record := x2 }) : core.result.Result Unit Abort × varve_keys.batch.Member) = (.Ok (), r') ∧
        Mid H γ π c m t r (nats b.val) n [] r' ∧ (n.joins = none → r'.frame = none) ∧
        (n.joins.isSome → ∃ fr, r'.frame = some fr ∧ Framed H st γ n fr) := fun hu => by
      refine ⟨_, rfl, ?_, fun _ => ef0, fun a => ?_⟩
      · rw [first, if_pos hu]; exact ⟨M2.code, by simp, M2.record⟩
      · rw [en, joinsAfter, if_pos hu, hm] at a; cases a
    rw [if_pos (by rw [ef0]; rfl)]
    (try dsimp only); refine spec_bind (w.read { r with record := x2 } rfl rfl rfl r.base (k := .name (nameOf (planOf H st γ m) m)) w.base .Join b) ?_; rintro o ho
    rw [if_neg hb] at ho
    obtain ⟨ps, rfl, hp, -⟩ := ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (frame_model w ps.slice hp (J := joinsIn (planOf H st γ m) m
      (under (inboxOf H st γ π m c t (nats b.val)) (.name (nameOf (planOf H st γ m) m))).1) fun j => by
        unfold joinsIn
        rw [under_at k1, active_planOf]
        cases e : postOf H st π m c (nats b.val) (.name (nameOf (planOf H st γ m) m)) .join j with
        | none => rw [show postOf _ _ _ _ _ _ _ (toStep .Join) _ = none from e]; simp
        | some y =>
          rw [show postOf _ _ _ _ _ _ _ (toStep .Join) _ = some y from e, if_pos (postOf_active e)]
          simp only [Option.map_some, Option.bind_some, bodyOf]
          split_ifs <;> rfl) ?_; rintro fr0 ⟨f1, f2⟩
    split
    · exact ret (stay ⟨hm, .inl ‹_›⟩)
    rename_i tm
    (try dsimp only); refine spec_bind (members_ne fr0.members r.active) ?_; rintro y hy
    rw [ne_eq, f1] at hy
    split
    · refine ret (stay ⟨hm, .inr ?_⟩)
      have := hy.1 ‹_›
      rw [active_planOf]
      simpa using this
    have all := not_not.1 (mt hy.2 ‹_›)
    have hu : ¬ Unjoined (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) := fun a =>
      a.2.elim tm fun ⟨j, e1, e2⟩ => all j (active_planOf m m ▸ e1) e2
    (try dsimp only); refine spec_bind (f2 all) ?_; rintro fr hf0
    have hf : Framed H st γ n fr := by
      rw [en, joinsAfter, if_neg hu, hm]; exact hf0 a d
    have M := M2.joins (joinsAfter (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val))) (some fr)
    simp only [varve_keys.batch.need, wraps, bind_tc_ok]
    (try dsimp only); refine spec_bind (note_step w hl hb .Deal rfl M (by simp [toStep]) fr.run (hrun fr hf) k4 (if_neg (by decide)).symm) ?_; rintro _ ⟨x3, rfl, M3⟩
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (note_step w hl hb .State rfl M3 (by simp [toStep]) fr.run (hrun fr hf) k5 (if_neg (by decide)).symm) ?_; rintro _ ⟨x4, rfl, M4⟩
    simp only [wraps, bind_tc_ok, uncurry_apply_pair, varve_keys.batch.need]
    (try dsimp only); refine spec_bind (hcount fr hf hu x4 M4.record) ?_; rintro dg hd
    (try dsimp only); refine spec_bind (note_step w hl hb .Spread rfl M4 (by simp [toStep]) dg hd k6 (if_neg (by decide)).symm) ?_; rintro _ ⟨x5, rfl, M5⟩
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    refine spec_mono (note_step w hl hb .Gather rfl M5 (by simp) dg hd k7 ((last hu).trans (if_pos (by decide)).symm)) ?_
    rintro _ ⟨x6, rfl, M6⟩
    exact ⟨_, rfl, M6, fun a => absurd hf.joined (by simp [a]), fun _ => ⟨fr, rfl, hf⟩⟩

end Refine.Seed.Batch.Proof
