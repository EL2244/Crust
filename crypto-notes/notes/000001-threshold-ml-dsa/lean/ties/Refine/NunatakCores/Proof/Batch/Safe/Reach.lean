import Refine.NunatakCores.Proof.Batch.Safe.Watch
import Refine.NunatakCores.Proof.Batch.Safe.Joined
import Refine.NunatakCores.Proof.Batch.Safe.Sums
/-! # The invariant holds in all states that are reached -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
open Aeneas.Std.WP
variable {sh : key.Share} {y y' : State} {p : Profile}

/-- What holds after n rounds of work. -/
structure Phase (p : Profile) (y : State) (n : ℕ) : Prop where
  first : n = 0 → Carries p y ∧ (p.form = .Exact → y.mask = [] ∧ y.low = [])
  masked : p.form = .Coarse ∨ 0 < n → Masked y ∧ (n < sumsAt y.x.plan y.layout → Lowered y)
  before : n < sumsAt y.x.plan y.layout → y.joint = []
  after : sumsAt y.x.plan y.layout ≤ n → Jointed p y
  shared : p.form = .Exact → n = sumsAt y.x.plan y.layout → y.shared.length = y.core.length
  celled : knownAt y.x.plan y.layout < n → Celled y
theorem Phase.move {n x} (h : Phase p y n) (e : x.plan = y.x.plan) (m : ∀ u, (y.x.mem.publics u).There → (x.mem.publics u).There) :
    Phase p { y with x } n :=
  ⟨h.first, e ▸ h.masked, e ▸ h.before, e ▸ h.after, e ▸ h.shared, fun t => ⟨(h.celled (e ▸ t)).1, fun L a u b => m u ((h.celled (e ▸ t)).2 L a u b)⟩⟩
theorem Celled.then (h : Celled y) (t : Then sh y y') (e : y'.difference = y.difference) : Celled y' :=
  ⟨by rw [e, t.2.1.1]; exact h.1, fun L a u b => t.2.2.2.publics u (h.2 L (t.2.1.2.1 ▸ a) u b)⟩
theorem Masked.then (h : Masked y) (t : Then sh y y') (e : y'.mask = y.mask) : Masked y' := by
  unfold Masked; rw [e, t.2.1.1, t.2.2.1]; exact h
theorem Lowered.then (h : Lowered y) (t : Then sh y y') (e : y'.low = y.low) : Lowered y' := by
  unfold Lowered; rw [e, t.2.1.1, t.2.2.1]; exact h
theorem Jointed.then (h : Jointed p y) (t : Then sh y y') (e : y'.joint = y.joint) : Jointed p y' := by
  unfold Jointed; rw [e, t.2.1.1]; exact h
theorem Then.times (t : Then sh y y') : y'.x.done = y.x.done ∧ sumsAt y'.x.plan y'.layout = sumsAt y.x.plan y.layout ∧
    knownAt y'.x.plan y'.layout = knownAt y.x.plan y.layout ∧ tagsAt y'.x.plan y'.layout = tagsAt y.x.plan y.layout ∧
    y'.core.length = attempts y.order * 1536 := by
  rw [t.2.1.2.1, t.2.1.2.2.1, ← t.2.1.1]; exact ⟨t.2.1.2.2.2.2.2.1, rfl, rfl, rfl, t.1.1.lengths.2.1⟩

theorem work_sure (h : Mid sh y) (f : Phase sh.group.profile y y.x.done) :
    Sure (work sh sh.group.profile (matrix sh.group) y) fun y' => Then sh y y' ∧ Phase sh.group.profile y' (y.x.done + 1) := by
  have s1 := (sums_le h.1.lays h.2.plain).1
  have late := h.1.flow.late
  have c0 := h.1.lengths.2.1
  unfold work
  refine Sure.bind (Q := fun y1 => Then sh y y1 ∧ Masked y1 ∧ (y.x.done < sumsAt y.x.plan y.layout → Lowered y1) ∧ y1.joint = y.joint ∧
    y1.shared = y.shared ∧ y1.difference = y.difference) (Sure.lift ?_) fun y1 ⟨t1, m1, l1, j1, h1, d1⟩ => ?_
  · split
    · rename_i d
      exact (joined_sure h d (f.first d).1 (f.first d).2 fun c => ⟨(f.masked (.inl c)).1, (f.masked (.inl c)).2 (by omega)⟩).mono
        fun _ ⟨a, b, c, e⟩ => ⟨a, b, fun _ => c, e⟩
    · have := f.masked (.inr (by omega))
      exact .pure ⟨.refl h, this.1, this.2, rfl, rfl, rfl⟩
  obtain ⟨a1, b1, k1, g1, c1⟩ := t1.times
  refine (before_sure t1.1 fun e => ⟨j1.trans (f.before (by omega)), m1, l1 (by omega)⟩).bind fun y2 ⟨t2, m2, d2, n2, e2⟩ => ?_
  obtain ⟨a2, b2, k2, g2, c2⟩ := (t1.trans t2).times
  refine (Sure.lift (after_sure t2.1 fun e d => ?_)).bind fun y3 ⟨t3, m3, l3, j3, o3, h3, d3, e3⟩ => ?_
  · rw [n2 (by omega), h1, f.shared e (by omega), c0, c1]
  have t := (t1.trans t2).trans t3
  obtain ⟨a3, b3, k3, g3, c3⟩ := t.times
  have cel : knownAt y.x.plan y.layout < y.x.done + 1 → Celled y3 := fun c => by
    by_cases e : y.x.done = knownAt y.x.plan y.layout
    · exact e3 (by omega)
    · exact (f.celled (by omega)).then t ((d3 (by omega)).trans (d2.trans d1))
  refine Sure.lift ((lastly_sure t3.1 fun e => cel (by omega)).mono fun y4 ⟨t4, e4⟩ => ⟨t.trans t4, ?_⟩)
  rw [e4]
  refine Phase.move ⟨by omega, fun _ => ⟨(m1.then t2 m2).then t3 m3, fun c => ?_⟩, fun c => ?_, fun c => ?_, fun e c => ?_, fun c => cel (by omega)⟩
    t4.2.1.2.2.1 t4.2.2.2.publics
  · exact Lowered.then (n2 (by omega) ▸ l1 (by omega)) t3 l3
  · rw [j3, n2 (by omega), j1]; exact f.before (by omega)
  · by_cases e : y.x.done + 1 = sumsAt y.x.plan y.layout
    · exact (e2 (by omega)).1.then t3 j3
    · exact (f.after (by omega)).then t (by rw [j3, n2 (by omega), j1])
  · rw [h3 (by omega), o3]; exact (e2 (by omega)).2 e

/-- The invariant of a preparer. -/
structure Holds (sh : key.Share) (y : State) : Prop where
  code : ∃ b, Prepares sh b y
  flow : Flow y.layout y.x.plan
  good : Good y.x
  extra : Extra y.x
  phase : y.x.stage = .Joined ∧ Phase sh.group.profile y 0 ∨ y.x.stage ≠ .Joined ∧ Phase sh.group.profile y (y.x.done + 1)
theorem Holds.fixed (hs : FitShare sh) (h : Holds sh y) : Fixed sh y :=
  let ⟨_, b⟩ := h.code
  ⟨hs, b.layout.2, h.flow, b.run.2.2, fun _ e => b.rank_lt e, b.nonce.2, b.core.2, b.g.2.1, b.own.2⟩
theorem prepares_of {x : Party} {o A l} (G : Good x) (L : Lays p o A l x.plan) : x.Prepares := by
  have := G.1.2.2.1
  rw [allTargets, L.accepts.2.2.2, Batch.Proof.mem_listed] at this
  simpa [Party.Prepares] using this.2
variable [X : nunatak_cores.Ext] {aes : Cipher}
theorem step_sure (W : Words64) (A : Aes X.toExt aes) (L : Aligns X.toExt) (hs : FitShare sh) (h : Holds sh y) {k} (hk : Either k) (reply : Slice U8) :
    Sure (Prep.step sh sh.group.profile (matrix sh.group) y aes k (bytes reply.val)) fun a => Flow a.2.layout a.2.x.plan ∧ Good a.2.x ∧
      Extra a.2.x ∧ a.2.x.stage ≠ .Joined ∧ Phase sh.group.profile a.2 (a.2.x.done + 1) := by
  have F := h.fixed hs
  obtain ⟨b, hb⟩ := h.code
  unfold Prep.step
  refine Sure.bind (Q := fun a => Mid sh { y with x := a.2 } ∧ Phase sh.group.profile { y with x := a.2 } a.2.done)
    (turn_sure ⟨(take_fine W h.good _).1, fun ⟨c, x⟩ e u eu => ?_⟩) fun a ⟨M, f⟩ => ?_
  · dsimp only at eu ⊢
    subst eu
    have G : Good x := (take_fine W h.good _).2 _ e
    obtain ⟨E, e1, e2, e3, m, d⟩ := take_extra W h.good h.extra e
    obtain ⟨⟨_, r⟩, -, -, R⟩ := spec_imp_exists (takes W X.toExt aes A L b.run y.x k reply _ x hb.run.2.1 hb.run.1 hk e)
    have L' := e1 ▸ F.lays
    refine ⟨⟨⟨hs, L', e1 ▸ F.flow, e2.trans F.me, F.rank, F.lengths⟩, W, G, E, sized_of G.1.1.plain R, e3, prepares_of G L'⟩, ?_⟩
    rcases d with ⟨s, d⟩ | ⟨s, d⟩ <;> rcases h.phase with ⟨s', f⟩ | ⟨s', f⟩
    · exact d ▸ f.move e1 m
    · exact absurd s s'
    · cases s.symm.trans s'
    · exact d ▸ f.move e1 m
  refine (work_sure M f).bind fun z ⟨t, f'⟩ => ?_
  refine Sure.bind (Q := fun c => Good c.2 ∧ Extra c.2 ∧ c.2.plan = z.x.plan ∧ c.2.done = z.x.done ∧ c.2.stage ≠ .Joined ∧
    ∀ u, (z.x.mem.publics u).There → (c.2.mem.publics u).There) (turn_sure ⟨(send_fine W t.1.2.good).1, fun ⟨c, x⟩ e u eu => ?_⟩)
    fun c ⟨G, E, e1, e2, s, m⟩ => .pure ⟨e1 ▸ t.1.1.flow, G, E, s, ?_⟩
  · dsimp only at eu ⊢
    subst eu
    obtain ⟨E, e1, -, e3, s, m⟩ := send_extra t.1.2 e
    exact ⟨(send_fine W t.1.2.good).2 _ e, E, e1, e3, by rcases s with s | s <;> simp [s], m⟩
  · have := f'.move e1 m
    rwa [show a.2.done = c.2.done from (e2.trans t.times.1).symm] at this

/-- The list of the carried items as a slice of held items and a slice of places. -/
theorem slices (held : List items.Item) (h : held.length ≤ 448) : ∃ (a : Slice pool.Held) (b : Slice Usize),
    (∀ i ∈ b.val, i.val < a.val.length) ∧ (b.val.filterMap fun i => a.val[i.val]?.map (·.item)) = held := by
  let f : items.Item → pool.Held := fun x => ⟨⟨Array.repeat 64#usize 0#u8, 0#usize⟩, x, .Free⟩
  refine ⟨.from (held.map f) (by simp; scalar_tac), .from ((List.range held.length).map Build.word) (by simp; scalar_tac), fun i hi => ?_, ?_⟩
  · rw [Slice.from_val] at hi ⊢
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have := List.mem_range.1 hj
    rw [word_val' (by omega)]; simpa using this
  · rw [Slice.from_val, Slice.from_val, List.filterMap_map, List.filterMap_congr (g := fun i => held[i]?) fun i hi => by
      have := List.mem_range.1 hi
      simp [word_val' (show i < 2 ^ 32 by omega), f, Function.comp_def]]
    clear h
    induction held using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append,
        List.filterMap_congr (g := fun i => l[i]?) fun j hj => List.getElem?_append_left (List.mem_range.1 hj), ih]
      simp

section
variable (starts : Starts) (steps : Steps) (laid : Words64 → ∀ p terms A o l P, attempts o ≤ 64 →
  layout.Layout.new p terms A o = .ok (.Ok (l, P)) → Lays p o A l P ∧ Flow l P ∧ RunOk P ∧ FlowOk P)
include starts steps laid
theorem reaches_holds (W : Words64) (A : Aes X.toExt aes) (L : Aligns X.toExt) (hs : FitShare sh) (h : Reaches aes sh y) : Holds sh y := by
  induction h with
  | start k salt request o held fresh l y out hk hb ho hr el e =>
    obtain ⟨l, P⟩ | c := l
    swap
    · cases e
    obtain ⟨La, Fl, R, F⟩ := laid W _ _ _ _ l P ho el
    obtain ⟨e1, e2, -, len, ⟨_, es⟩, c, j, m, m'⟩ := start_facts La e
    obtain ⟨E, e3, -, s, d⟩ := start_extra R es
    obtain ⟨a, b, h1, rfl⟩ := slices held len
    obtain ⟨r, -, l', el', t⟩ := spec_imp_exists (starts W sh k salt request o a b fresh hk hb ho h1 hr)
    obtain rfl : l' = .Ok (l, P) := by simpa [el] using el'.symm
    rw [e] at t
    have s1 := (sums_le La R.plain).1
    refine ⟨?_, e2 ▸ e3 ▸ Fl, start_good R F es, E, .inl ⟨s, fun _ => ⟨c, m⟩, fun t => ?_, fun _ => j, fun t => ?_, fun _ t => ?_, fun t => by omega⟩⟩
    · cases r with
      | Ok z => exact ⟨z.1, t.1⟩
      | Err _ => exact t.elim
    · exact ⟨(m' (t.resolve_right (by omega))).1, fun _ => (m' (t.resolve_right (by omega))).2⟩
    all_goals rw [e2, e3] at t; omega
  | step y k reply out y' _ hk e ih =>
    obtain ⟨F, G, E, s, f⟩ := (step_sure W A L hs ih hk reply).2 _ e _ rfl
    obtain ⟨b, hb⟩ := ih.code
    obtain ⟨⟨r, b'⟩, -, t⟩ := spec_imp_exists ((steps W aes A L sh b y reply hs hb).2.1 k _ hk e)
    refine ⟨?_, F, G, E, .inr ⟨s, f⟩⟩
    cases r with
    | Ok z => exact ⟨b', t.2⟩
    | Err _ => exact t.elim
omit starts steps X in
theorem sees_hears (W : Words64) {group w} (h : Sees group w) : Hears group.profile w := by
  induction h with
  | start terms request o names g l w ho el e =>
    obtain ⟨l, P⟩ | c := l
    swap
    · cases e
    obtain ⟨La, -, R, -⟩ := laid W _ _ _ _ l P ho el
    simp only [watch] at e
    split at e <;> cases e
    exact ⟨⟨_, La⟩, R.plain, fun _ n hn q hq t => by cases hn; omega⟩
  | round w m _ ih => exact hears_round ih m
theorem safe_of : Safe := by
  refine fun W aes A L => ⟨fun sh y reply hs h => ?_, fun group w _ h => ?_⟩
  · have H := reaches_holds starts steps laid W A L hs h
    have F := H.fixed hs
    refine ⟨(finish_sure F H.good H.extra (prepares_of H.good F.lays) _ fun s => ?_).1, fun k hk => (step_sure W A L hs H hk reply).1⟩
    have f := (H.phase.resolve_left fun t => by cases s.symm.trans t.1).2
    have d := (H.extra.final (.inl s)).1
    have := sums_le F.lays H.good.1.1.plain
    have := tags_le F.lays H.good.1.1.plain
    have := F.flow.late
    exact ⟨(f.masked (.inr (by omega))).1, f.after (by omega), (f.celled (by omega)).1⟩
  · exact seen_ok (sees_hears laid W h)
end

end Refine.NunatakCores.Prep.Sound
