import Refine.Seed.Proof.Batch.Replay
import Refine.Seed.Proof.Batch.Catch

/-! # The end of a void batch -/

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

open _root_.Seed.Phase (note late recorded under catchUp joinsIn view seedsIn replay blame)

/-! ## Lists of parties -/

theorem open_spec [varve_keys.Ext] (f : varve_keys.blame.Found) :
    varve_keys.blame.Found.open f ⦃ y => y = true ↔ ∃ j ∈ f.absent.val, j.val ∉ nats f.named.val ⦄ := by
  unfold varve_keys.blame.Found.open varve_keys.blame.Found.open_loop
  refine index_loop _ (fun k (y : Bool) => y = true ↔ ∃ j ∈ f.absent.val.take k, j.val ∉ nats f.named.val) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e a
    have hi : i.val < f.absent.val.length := by simpa using hi
    unfold varve_keys.blame.Found.open_loop.body
    simp only [e, bind_tc_ok]
    rw [take_succ _ hi]
    cases y
    · simp only [Bool.false_eq_true, if_false]
      step as ⟨j, ej⟩
      (try dsimp only); refine spec_bind (place_spec _ j) ?_; rintro o ho
      refine ret ⟨_, rfl, ?_⟩
      rw [place_none ho, ← ej]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and] at a
      simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton, Rust.deref_val]
      exact ⟨fun d => ⟨j, .inr rfl, d⟩, fun ⟨x, d, g⟩ => d.elim (fun d => absurd g (a x d)) (· ▸ g)⟩
    · obtain ⟨j, d, g⟩ := a.1 rfl
      exact ret ⟨_, rfl, iff_of_true rfl ⟨j, List.mem_append_left _ d, g⟩⟩
  · rintro it it' y e a
    unfold varve_keys.blame.Found.open_loop.body
    simp only [e, bind_tc_ok]
    exact ret ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a⟩

theorem addNew_concat (l p : List ℕ) (x : ℕ) :
    addNew l (p ++ [x]) = if x ∈ addNew l p then addNew l p else addNew l p ++ [x] := by
  simp only [addNew, List.foldl_concat]
  congr

theorem mem_addNew {l p : List ℕ} {x : ℕ} : x ∈ addNew l p ↔ x ∈ l ∨ x ∈ p := by
  induction p using List.reverseRecOn with
  | nil => simp [addNew]
  | append_singleton p y ih =>
    rw [addNew_concat]
    split
    · rename_i a
      simp only [List.mem_append, List.mem_singleton, ← or_assoc, ← ih]
      exact ⟨.inl, fun d => d.elim id (· ▸ a)⟩
    · simp only [List.mem_append, List.mem_singleton, ← or_assoc, ← ih]

theorem add_new_spec [varve_keys.Ext] (l : alloc.vec.Vec U16) (p : Slice U16) (h : l.val.length + p.val.length ≤ Usize.max) :
    varve_keys.batch.add_new l p ⦃ v => words v = addNew (words l) (nats p.val) ∧ v.val.length ≤ l.val.length + p.val.length ⦄ := by
  unfold varve_keys.batch.add_new varve_keys.batch.add_new_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U16) => nats v.val = addNew (words l) (nats (p.val.take k)) ∧
    v.val.length ≤ l.val.length + k) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨a1, a2⟩
    have hi : i.val < p.val.length := by simpa using hi
    unfold varve_keys.batch.add_new_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, ej⟩
    (try dsimp only); refine spec_bind (place_spec _ j) ?_; rintro o ho
    have eo := place_none ho
    rw [take_succ _ hi, Rust.nats_append, ← ej, show nats [j] = [j.val] from rfl, addNew_concat, ← a1]
    rw [Rust.deref_val] at eo
    cases o with
    | none =>
      simp only [wraps, Option.isNone_none, if_true]
      step as ⟨j', ej'⟩
      step as ⟨v1, e1⟩
      exact ⟨_, rfl, by rw [if_neg (of_decide_eq_true eo.symm), e1, Rust.nats_append, ej', ← ej]; rfl, by simp [e1]; omega⟩
    | some _ =>
      simp only [wraps, Option.isNone_some, Bool.false_eq_true, if_false]
      exact ret ⟨_, rfl, by rw [if_pos (not_not.1 (of_decide_eq_false eo.symm))], by omega⟩
  · rintro it it' v e ⟨a1, a2⟩
    unfold varve_keys.batch.add_new_loop.body
    simp only [e, bind_tc_ok]
    exact ret ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a1, by simpa using a2⟩

theorem few_of {A : Finset F} {l : List U16} (h : l.Nodup ∧ ∀ j ∈ l, j.val ∈ numbers A) : l.length ≤ #A := by
  have := (List.subperm_of_subset (h.1.map fun _ _ => UScalar.eq_of_val_eq) (l₂ := numbers A) fun k hk => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk; exact h.2 j hj).length_le
  rwa [List.length_map, numbers_length] at this

theorem numbers_lt {A : Finset F} {k : ℕ} (h : k ∈ numbers A) : k < 3329 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 h; exact ZMod.val_lt j

theorem mem_pts {A : Finset F} {l : List U16} (h : ∀ j ∈ l, j.val ∈ numbers A) {k : ℕ} (hk : k < 3329) :
    (k : F) ∈ pts l ↔ k ∈ nats l := by
  rw [pts_mem]
  refine ⟨fun ⟨j, hj, e⟩ => List.mem_map.2 ⟨j, hj, ?_⟩, fun a => ?_⟩
  · rw [← val_cast hk, ← e]; exact (val_cast (numbers_lt (h j hj))).symm
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 a; exact ⟨j, hj, rfl⟩

theorem perm_pts {A : Finset F} {l : List U16} (h : l.Nodup ∧ ∀ j ∈ l, j.val ∈ numbers A) : (nats l).Perm (numbers (pts l)) :=
  (List.perm_ext_iff_of_nodup (h.1.map fun _ _ => UScalar.eq_of_val_eq) ((numbers_rise _).imp ne_of_lt)).2 fun k =>
    ⟨fun a => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 a
      exact (mem_numbers (numbers_lt (h.2 j hj))).2 (pts_mem.2 ⟨j, hj, rfl⟩),
    fun a => (mem_pts h.2 (numbers_lt a)).1 ((mem_numbers (numbers_lt a)).1 a)⟩

theorem pts_nats {l : List U16} {j : F} : j ∈ pts l ↔ ∃ k ∈ nats l, (k : F) = j := by
  rw [pts_mem]
  exact ⟨fun ⟨x, a, e⟩ => ⟨_, List.mem_map_of_mem a, e⟩, fun ⟨_, a, e⟩ => by
    obtain ⟨x, d, rfl⟩ := List.mem_map.1 a; exact ⟨x, d, e⟩⟩

/-! ## The state beside the seeds -/

/-- The member that has noted the late posts holds the caught-up state, with the marks that its record has. -/
theorem World.caught [varve_keys.Ext] (w : World H st γ π c m t r) (hl : m.last = some .reveal) {b : Slice U8} {n r'}
    (hn : n = catchUp (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)))
    (h1 : r' = { r with frame := r'.frame, record := r'.record }) {tw} (h2 : tw ⊆ activeOf st m)
    (h3 : Rec st (trailTo H st γ π m c t (nats b.val) n).first tw r'.record) (h4 : n.joins = none → r'.frame = none)
    (h5 : n.joins.isSome → ∃ fr, r'.frame = some fr ∧ Framed H st γ n fr) :
    World H st γ π c { n with twice := tw } (trailTo H st γ π m c t (nats b.val) n) r' := by
  have hI := w.inv.catchUp hl (nats_lt b.val)
  obtain ⟨-, e, hj, -⟩ := catchUp_grows (t := t) (π := π) w.inv.toCore hl (b := nats b.val)
    (K := contexts H st γ π m c t (nats b.val))
  dsimp only at hI
  change catchUp _ m (inboxOf H st γ π m c t (nats b.val)) = _ at e
  change _ → (catchUp _ m (inboxOf H st γ π m c t (nats b.val))).joins = _ at hj
  change _ = { m with
    joins := (catchUp _ m (inboxOf H st γ π m c t (nats b.val))).joins
    seen := (catchUp _ m (inboxOf H st γ π m c t (nats b.val))).seen
    twice := (catchUp _ m (inboxOf H st γ π m c t (nats b.val))).twice } at e
  rw [← hn] at hI e hj
  refine ⟨w.calls, w.ready, w.fits, w.admits, ⟨⟨hI.batch, hI.out, hI.joins, hI.posted, hI.early, hI.framed, hI.went,
    hI.unvalued, hI.valued, hI.values, hI.squares, hI.squared, hI.held⟩, fun s j x hx => ?_, hI.unseen,
    h2.trans (active_congr (w.inv.out.trans hI.out.symm)).subset⟩, ?_⟩
  · obtain ⟨a1, k, a2, a3, a4⟩ := hI.first s j x hx
    exact ⟨a1, k, by rw [bodyOf_congr (m := { n with twice := tw }) (m' := n) rfl a4.noted]; exact a2, a3, a4.keep rfl rfl fun _ => rfl⟩
  have ep : (trailTo H st γ π m c t (nats b.val) n).posted = t.posted := if_pos (by rw [e]; exact hl)
  have fr : r'.frame.map (fun x => (dig x.run, x.n, words x.members, x.keys.val.map octets,
      x.sharings.val.map fun s => (s.degree.val, s.len.val, s.zero))) =
      n.joins.map (fun J => ((runOf (planOf H st γ n) n).1, st.n, numbers (activeOf st n),
        (present (rising (activeOf st n)) J).map (·.2),
        [(st.f.val, len st false #(activeOf st n), false), (2 * st.f.val, len st true #(activeOf st n), true)])) := by
    cases d : n.joins with
    | none => rw [h4 d]; rfl
    | some J =>
      obtain ⟨x, e1, f⟩ := h5 (by rw [d]; rfl)
      obtain ⟨J', d', -, fk⟩ := f.joined
      obtain rfl : J' = J := Option.some.inj (d'.symm.trans d)
      rw [e1, Option.map_some, Option.map_some, f.run, f.n, f.members, fk, f.sharings]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    -, a26⟩ := holds_iff.1 w.holds
  generalize n.joins = J at *
  generalize n.seen = S at *
  generalize n.twice = T at *
  subst e
  rw [h1]
  refine holds_iff.2 ⟨a1, a2, ?_, a4, a5, a6, a7, a8, a9, fr, ?_, ?_, ?_, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    h3, a26⟩
  · rw [hl] at a3; exact a3.trans (by rw [show Member.last _ = _ from hl]; rfl)
  · rw [ep]
    by_cases d : t.posted = some .deal
    · obtain rfl := hj (w.inv.framed (.inl d)); exact a11
    · rw [if_neg d] at a11 ⊢; exact a11
  · rw [ep]
    by_cases d : t.posted = some .state
    · obtain rfl := hj (w.inv.framed (.inr (.inl d))); exact a12
    · rw [if_neg d] at a12 ⊢; exact a12
  · by_cases d : m.values.isSome
    · obtain rfl := hj (w.inv.framed (.inr (.inr d))); exact a13
    · exact a13.trans ((if_neg d).trans (if_neg d).symm)

variable (H γ π m c t) in
/-- The machine waits with the state n, or turns to the next batch on what the replay found. -/
def Ends (b : List ℕ) (n : Member F (types st)) (y : _root_.Seed.Phase.Found F) : Prop :=
  (¬ st.plan.timely ∧ ¬ y.2.2 ⊆ y.1 → next H st γ π m c t b = some (n, none)) ∧
  (¬ (¬ st.plan.timely ∧ ¬ y.2.2 ⊆ y.1) → ∃ X : Finset F, (∀ j, j ∈ X ↔ (j ∈ m.out ∨ j ∈ y.1) ∨ st.plan.timely ∧ j ∈ y.2.1) ∧
    next H st γ π m c t b = some ({ batch := m.batch + 1, out := X, found := some (y.1, y.2.1) }, none))

/-- The machine's end of a void batch, and its collisions, on the seeds that the posts show. -/
theorem next_blame (h : Inv H st γ π c m t) (hl : m.last = some .reveal) (b : List ℕ) :
    let q := planOf H st γ m
    let n := catchUp q m (inboxOf H st γ π m c t b)
    let x := postOf H st π m c b (.name (nameOf q m)) .reveal
    let y := replay q (tables H st) n (seedsOf x) {j ∈ activeOf st m | ∃ z ∈ x j, z.twice}
    Ends H γ π c m t b n y ∧ (planOf H st γ n = q) ∧ (MimicsAt H γ n (trailTo H st γ π m c t b n) (seedsOf x) → Mimics H st γ π m c t b) := by
  intro q n x y
  have k := (contexts_reveal (H := H) (γ := γ) (π := π) (c := c) (t := t) hl b).2.2.1
  have v1 : ∀ j, (view q m (inboxOf H st γ π m c t b)).1 .reveal j = (x j).map (bodyOf H st π m .reveal j) := under_at k
  have sd : seedsIn q m (view q m (inboxOf H st γ π m c t b)).1 = seedsOf x := funext fun j => by
    unfold seedsIn seedsOf
    rw [v1, active_planOf]
    cases e : x j with
    | none => simp
    | some z =>
      rw [if_pos (postOf_active e)]
      simp only [Option.map_some, bodyOf]
      by_cases d : z.body.length = 32
      · rw [if_pos d, if_pos d]
      · rw [if_neg d, if_neg d]; rfl
  have two : ∀ i, @filter F (fun j => ∃ a ∈ (view q m (inboxOf H st γ π m c t b)).1 .reveal j,
      ∃ a' ∈ (view q m (inboxOf H st γ π m c t b)).2 .reveal j, a.1 ≠ a') i (active q m) =
      {j ∈ activeOf st m | ∃ z ∈ x j, z.twice} := by
    intro i
    ext j
    simp only [mem_filter, v1, q, active_planOf]
    refine and_congr_right fun _ => ?_
    have f0 : t.first .reveal j = none := by
      by_contra d
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 d
      obtain ⟨-, _, -, -, u⟩ := h.first _ _ z hz
      exact u
    simp only [view, under, inboxOf, inboxAt, k, f0]
    change (∃ a ∈ (x j).map _, ∃ a' ∈ Option.map _ (Option.filter _ (Option.map _ (Option.filter _ (x j)))), _) ↔ _
    cases x j with
    | none => simp
    | some z =>
      cases d : z.twice
      · simp [d]
      · refine iff_of_true ⟨_, rfl, if (bodyOf H st π m .reveal j z).1 = .malformed .reveal 0 then .malformed .reveal 1
          else .malformed .reveal 0, by simp [d, context], ?_⟩ ⟨z, rfl, d⟩
        split
        · rename_i e; rw [e]; intro g; cases congrFun (Body.malformed.inj g).2 0
        · assumption
  have pl : planOf H st γ n = q := by
    obtain ⟨a, d, e, -⟩ := catchUp_shape q m (inboxOf H st γ π m c t b)
    rw [show n = _ from e]; rfl
  refine ⟨?_, pl, fun g => ?_⟩
  · rw [Ends, next, round_eq hl, stepOf, if_neg (by simp [Step.early])]
    simp only [noted, Step.noted, Bool.false_eq_true, if_false, blame]
    rw [sd, two]
    refine ⟨fun g => if_pos g, fun g => ⟨_, fun j => ?_, if_neg g⟩⟩
    simp only [mem_union]
    refine or_congr_right ?_
    split
    · exact ⟨fun a => ⟨‹_›, a⟩, (·.2)⟩
    · exact iff_of_false (notMem_empty _) fun a => ‹¬ _› a.1
  · unfold MimicsAt at g
    rw [pl] at g
    unfold Mimics
    dsimp only
    rw [sd]
    exact g

theorem spent_spec : session.Carry.spent ⦃ x => sourceOf x.seed = 0 ∧ x.tails.val.val = [] ∧ x.keys.parties.val = [] ∧
    x.keys.keys.val = [] ∧ (dig x.sid = 0 ∧ dig x.run = 0) ∧ x.batch.val = 0 ∧ x.faulty.val = [] ⦄ := by
  unfold session.Carry.spent setup.Keyring.new
  (try dsimp only); refine spec_bind spent_is ?_; rintro s hs
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  exact ret ⟨hs, rfl, rfl, rfl, ⟨dig_zero, dig_zero⟩, rfl, rfl⟩

/-- Void, on any state that keeps the invariant. -/
theorem void_of [varve_keys.Ext] (w : World H st γ π c m t r) (b : Slice U8) (hl : m.last = some .reveal) :
    varve_keys.batch.Member.blame r st b ⦃ o =>
      let b := Rust.nats b.val
      Repeats H st γ π m c t b ∨ Mimics H st γ π m c t b ∨
      if Log.entriesFrom b 0 = none then o = (.Err .Malformed, r) else
      ∃ m', next H st γ π m c t b = some (m', none) ∧
        if m'.last = some .reveal then o.1 = .Err .TooFew ∧ Holds H st γ π m' c (trailTo H st γ π m c t b m') o.2 else
        ∃ named silent c', o.1 = .Ok (.Void named silent c') ∧
          (∃ y ∈ m'.found, (words named).Perm (numbers y.1) ∧ (words silent).Perm (numbers y.2)) ∧
          start st c' = { m' with found := none } ∧
          c'.run = c.run ∧ c'.keys = c.keys ∧ c'.batch.val = c.batch.val + 1 ∧
          words c'.faulty = addNew (addNew (words c.faulty) (words named)) (if st.plan.timely then words silent else []) ∧
          Fits st π c' ∧ Spent o.2 ∧ o.2.me = r.me ∧ o.2.context = r.context ∧ o.2.active = r.active ⦄ := by
  have hH := w.calls; have hr := w.ready; have hf := w.fits; have ha := w.admits; have hh := w.holds
  have big := usize_big
  have rl : r.last = some .Reveal := by
    have := (last_of hh.2.1).trans hl
    rcases e : r.last with _ | s <;> rw [e] at this
    · cases this
    · cases s <;> first | rfl | cases this
  unfold varve_keys.batch.Member.blame
  (try dsimp only); refine spec_bind (catch_up_spec w hl b) ?_; rintro o ho
  by_cases hb : Log.entriesFrom (nats b.val) 0 = none
  · rw [if_pos hb] at ho
    subst ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret (.inr (.inr (by rw [if_pos hb])))
  rw [if_neg hb] at ho
  obtain ⟨r', rfl, M, f1, f2⟩ := ho
  obtain ⟨tw, t1, t2, t3⟩ := M.record
  have w' := w.caught hl rfl M.code t1 t2 f1 f2
  obtain ⟨n1, n2, n3⟩ := next_blame w.inv hl (nats b.val)
  obtain ⟨a, d, en, -⟩ := catchUp_shape (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val))
  generalize catchUp (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) = n at *
  have eA : activeOf st { n with twice := tw } = activeOf st m := by rw [en]; rfl
  have nl : n.last = some .reveal := by rw [en]; exact hl
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (w.read r' (by rw [M.code]) (by rw [M.code]) (by rw [M.code]) r'.base (k := .name (nameOf (planOf H st γ m) m))
    (by rw [M.code]; exact w.base) .Reveal b) ?_; rintro o ho
  rw [if_neg hb] at ho
  obtain ⟨ps, rfl, hp, -⟩ := ho
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (replay_model w' nl ps.slice (eA ▸ hp)) ?_; rintro f ⟨sm, fi⟩
  rw [eA] at sm fi
  have key : ¬ Repeats H st γ π m c t (nats b.val) → ¬ Mimics H st γ π m c t (nats b.val) →
      Holds H st γ π n c (trailTo H st γ π m c t (nats b.val) n) r' ∧ ∃ y, FoundIs f y ∧
        Ends H γ π c m t (nats b.val) n y := by
    intro g1 g2
    obtain rfl := t3 g1
    refine ⟨w'.holds, _, ?_, n1⟩
    have := fi fun g => g2 (n3 g)
    rwa [show planOf H st γ { n with twice := n.twice } = _ from n2] at this
  clear fi n1 n3
  obtain ⟨s1, s2, s3, -⟩ := w.many.sizes w.ok
  have l1 := few_of sm.named
  have l2 := few_of sm.silent
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c1, c2, c3, c4, c5, c6, -, -, c7⟩ := hh
  rw [last_some hl, if_pos (by decide)] at c5 c6
  rw [last_some hl, if_neg (by decide)] at c7
  have kn : r'.keys = none := by rw [M.code]; exact c7
  obtain ⟨b1, b2, -, b4, -⟩ := ha
  have ec : r'.carry = r.carry := by rw [M.code]
  have lb : r'.carry.batch.val = c.batch.val := by rw [ec, c2]
  have lf : r'.carry.faulty = c.faulty := by rw [ec, c3]
  have fn := (setup_sizes w.ok).2.2.1
  refine spec_mono (P₀ := fun o => (o = (.Err .TooFew, r') ∧ ¬ st.plan.timely ∧ ∃ j ∈ f.absent.val, j.val ∉ nats f.named.val) ∨
    ∃ c' r2, o = (.Ok (.Void f.named f.silent c'), r2) ∧ (st.plan.timely ∨ ∀ j ∈ f.absent.val, j.val ∈ nats f.named.val) ∧
      c' = { r.carry with batch := c'.batch, faulty := c'.faulty } ∧ c'.batch.val = c.batch.val + 1 ∧
      words c'.faulty = addNew (addNew (words c.faulty) (words f.named)) (if st.plan.timely then words f.silent else []) ∧
      Spent r2 ∧ r2.me = r'.me ∧ r2.context = r'.context ∧ r2.active = r'.active) ?_ ?_
  · split
    · rename_i tm
      (try dsimp only); refine spec_bind spent_spec ?_; rintro z ⟨z1, z2, z3, z4, z5, z6, z7⟩
      simp only [core.mem.replace, uncurry_apply_pair, session.Carry.impl.faulty, session.Carry.next, bind_tc_ok, bind_assoc]
      refine spec_bind (to_vec16 _) fun u0 hu0 => ?_
      obtain rfl : u0 = r'.carry.faulty := alloc.vec.Vec.ext _ _ (hu0.trans (Rust.deref_val _))
      (try dsimp only); refine spec_bind (add_new_spec _ _ (by rw [lf]; simp only [slice_val, alloc.vec.Vec.length] at *; omega)) ?_; rintro v ⟨v1, v2⟩
      (try dsimp only); refine spec_bind (add_new_spec v _ (by rw [lf] at v2; simp only [slice_val, alloc.vec.Vec.length] at *; omega)) ?_; rintro v' ⟨v3, -⟩
      step as ⟨i, hi⟩
      (try dsimp only); refine spec_bind spent_is ?_; rintro s hs
      exact ret (.inr ⟨_, _, rfl, .inl tm, by rw [ec], by rw [← lb]; exact hi, by rw [← lf]; exact v3.trans (by rw [v1]; rfl),
        ⟨rfl, hs, rfl, rfl, rfl, rfl, kn, z1, z2, z3, z4, z5, z6, z7⟩, rfl, rfl, rfl⟩)
    rename_i tm
    (try dsimp only); refine spec_bind (open_spec f) ?_; rintro y hy
    split
    · exact ret (.inl ⟨rfl, tm, hy.1 ‹_›⟩)
    · have u := mt hy.2 ‹_›
      (try dsimp only); refine spec_bind spent_spec ?_; rintro z ⟨z1, z2, z3, z4, z5, z6, z7⟩
      simp only [core.mem.replace, uncurry_apply_pair, session.Carry.impl.faulty, session.Carry.next, bind_tc_ok, bind_assoc]
      refine spec_bind (to_vec16 _) fun u0 hu0 => ?_
      obtain rfl : u0 = r'.carry.faulty := alloc.vec.Vec.ext _ _ (hu0.trans (Rust.deref_val _))
      (try dsimp only); refine spec_bind (add_new_spec _ _ (by rw [lf]; simp only [slice_val, alloc.vec.Vec.length] at *; omega)) ?_; rintro v ⟨v1, v2⟩
      step as ⟨i, hi⟩
      (try dsimp only); refine spec_bind spent_is ?_; rintro s hs
      exact ret (.inr ⟨_, _, rfl, .inr fun j hj => not_not.1 fun g => u ⟨j, hj, g⟩, by rw [ec], by rw [← lb]; exact hi,
        by rw [← lf]; exact v1, ⟨rfl, hs, rfl, rfl, rfl, rfl, kn, z1, z2, z3, z4, z5, z6, z7⟩, rfl, rfl, rfl⟩)
  intro o ho
  refine or_iff_not_imp_left.2 fun g1 => or_iff_not_imp_left.2 fun g2 => ?_
  obtain ⟨k, y, rfl, e1, e2⟩ := key g1 g2
  rw [if_neg hb]
  rcases ho with ⟨rfl, tm, j, j1, j2⟩ | ⟨c', r2, rfl, d1, d2, d3, d4, d5, d6, d7, d8⟩
  · exact ⟨n, e1 ⟨tm, fun g => j2 ((mem_pts sm.named.2 (numbers_lt (sm.absent.2 j j1))).1 (g (pts_mem.2 ⟨j, j1, rfl⟩)))⟩,
      by rw [if_pos nl]; exact ⟨rfl, k⟩⟩
  obtain ⟨X, eX, e⟩ := e2 fun g => d1.elim g.1 fun u => g.2 fun j hj => by
    obtain ⟨x, hx, rfl⟩ := pts_mem.1 hj
    exact (mem_pts sm.named.2 (numbers_lt (sm.absent.2 x hx))).2 (u x hx)
  refine ⟨_, e, ?_⟩
  rw [if_neg nofun]
  refine ⟨_, _, c', rfl, ⟨_, rfl, perm_pts sm.named, perm_pts sm.silent⟩, ?_, by rw [d2]; exact c1.2, by rw [d2]; exact c4, d3, d4,
    ⟨by rw [d2]; exact c5.trans hf.1, by rw [d2]; exact c6.trans hf.2.1, hf.2.2.1, by rw [d2]; exact c4 ▸ hf.2.2.2.1,
      by rw [d2]; exact c1.1.trans hf.2.2.2.2⟩, d5,
    d6.trans (by rw [M.code]), d7.trans (by rw [M.code]), d8.trans (by rw [M.code])⟩
  unfold start
  congr 1
  · rw [w.inv.batch, d3]
    refine Fin.ext ?_
    simp only [start, Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.add_sub_cancel]
    rw [Nat.mod_eq_of_lt (a := c.batch.val - 1) (by omega), Nat.mod_eq_of_lt (a := 1) (by omega), Nat.sub_add_cancel b1]
  · ext j
    rw [eX, w.inv.out, pts_nats, show nats c'.faulty.val = _ from d4]
    simp only [start, mem_addNew, or_and_right, exists_or]
    refine or_congr (or_congr pts_nats.symm pts_nats.symm) ?_
    split
    · exact pts_nats.symm.trans ⟨fun a => ⟨‹_›, a⟩, (·.2)⟩
    · exact iff_of_false (by simp) fun a => ‹¬ _› a.1

theorem shown_is [varve_keys.Ext] (w : World H st γ π c m t r) (b : Slice U8) : varve_keys.batch.Member.shown r st b ⦃ y =>
    y = false ↔ Log.entriesFrom (nats b.val) 0 = none ∨ postOf H st π m c (nats b.val) (.name (nameOf (planOf H st γ m) m)) .reveal π.me = none ⦄ := by
  have hn := w.ok.2.1
  unfold varve_keys.batch.Member.shown
  refine spec_bind (w.read r rfl rfl rfl r.base (k := .name (nameOf (planOf H st γ m) m)) w.base .Reveal b) fun o ho => ?_
  split_ifs at ho with e
  · subst ho
    exact ret (iff_of_true rfl (.inl e))
  obtain ⟨ps, rfl, q, -⟩ := ho
  obtain ⟨_, _, _, _, k⟩ := q.reads
  refine spec_bind (Log.Proof.by_spec ps.deref r.me) fun u hu => ret ?_
  rw [or_iff_right e, show (core.option.Option.is_some u = false) ↔ u = none by cases u <;> simp [core.option.Option.is_some],
    ← Option.map_eq_none_iff (f := (·.val)), hu, List.idxOf?_eq_none_iff, Rust.deref_val, Option.eq_none_iff_forall_ne_some]
  refine ⟨fun a y c => ?_, fun a c => ?_⟩
  · obtain ⟨p, hp, e1, -⟩ := (k.inbox _ _).1 c
    have := k.range p hp
    have := w.me
    have : p.sender.val = r.me.val := by have := congrArg ZMod.val e1; rw [w.me_val, pt, fv, val_cast (by omega)] at this; omega
    exact a (List.mem_map.2 ⟨p, hp, UScalar.eq_of_val_eq this⟩)
  · obtain ⟨p, hp, e1⟩ := List.mem_map.1 c
    exact a _ ((k.inbox _ _).2 ⟨p, hp, e1 ▸ w.pt_me, rfl⟩)

theorem void [varve_keys.Ext] : Void := fun H st γ π c m t r b hH hr hf ha hR hh hl => by
  have w : World H st γ π c m t r := ⟨hH, hr, hf, ha, Reached.inv hR, hh⟩
  refine ⟨void_of w b hl, ?_⟩
  have rl : r.last = some .Reveal := by
    have := (last_of hh.2.1).trans hl
    rcases e : r.last with _ | s <;> rw [e] at this
    · cases this
    · cases s <;> first | rfl | cases this
  obtain ⟨y, e, hy⟩ := spec_imp_exists (shown_is w b)
  unfold varve_keys.batch.Member.finish wire.wipe_stack Unshown
  rw [bind_tc_ok, session.Carry.impl.sid, bind_tc_ok, array_ne, bind_tc_ok, if_neg (by simp [w.own])]
  simp only [rl, core.option.Option.Insts.CoreCmpPartialEqOption.eq, bstep_eq, bind_tc_ok, decide_true, if_true, e, ← hy]
  cases st.plan.timely <;> cases y <;> simp

end Refine.Seed.Batch.Proof
