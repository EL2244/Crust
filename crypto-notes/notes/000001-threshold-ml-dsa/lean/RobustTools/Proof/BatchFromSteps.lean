import RobustTools.Proof.BatchFrom
/-! Each act of the layer against the act of the simulator of batches. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}

theorem par_keep {s : E.Sim} {a} (k : Marked a s) (i n) {y : G.Request} {o : G.Sent × G.Sim} (h : Stays s.base i n y o) :
    Par (fun p q => spoken o.1 (o.2.runs i n) = q.1 ∧ Pre p.1 p.2 q.2)
      ((keep hi i (down s) (spoken o.1 (o.2.runs i n)) y.prog).serve (lowerSim E X M) (o.2, a)) ((relays i n s o).via fun c => lo (.inr c)) := by
  obtain ⟨o, b⟩ := o
  have rest : Pre (down s) (b, a) { s with base := b } := .base k h.1
  rcases o with _ | m | m <;> rcases e : b.runs i n with _ | c | c | _ <;> simp only [spoken, relays, keep, e] <;>
    try exact .pure ⟨rfl, rest⟩
  obtain rfl : c.req = y := h.2 m c rfl e
  have said (z) : Pre { down s with said := (i, c.view, z, m) :: (down s).said } (b, a) { s with base := b, said := (i, c.view, z, m) :: s.said } :=
    ⟨by simp only [down, show b.known = _ from h.1], rfl, k⟩
  split_ifs
  · rw [grow_pure (fun z => hi (.hash z)), grow_pure (R := Adv.Ans G) (fun z => call (Adv.hash z))]
    simp only [serve_map, serve_passes serve_hash, Functor.map_map, via_bind, via_map, via_via, via_call, via_pure, bind_map_left]
    exact (Par.leaves (Ends.triv _)).bind fun z _ e => e.1 ▸ .pure ⟨rfl, said _⟩
  · exact .pure ⟨rfl, said _⟩

theorem par_redraws {s : E.Sim} {a} (k : Marked a s) (y : G.Request) (rid : G.Dg) (T : G.Track) (all : AllIn s.base.runs y.prog rid)
    (tr : s.base.tracks rid = some T) :
    Par (fun p q => p.1 = down q ∧ p.2.1 = q.base ∧ Marked p.2.2 q)
      ((spoilsL X M hi y rid (thin rid T.car T.vals) (down s)).serve (lowerSim E X M) (s.base, a)) ((redraws X M y rid T s).via fun c => lo (.inr c)) := by
  unfold spoilsL redraws
  simp only [ne_eq, world_down, serve_ite, via_ite]
  refine .ite (fun _ => .pure ⟨rfl, rfl, k⟩) fun w => ?_
  have free : ¬ a.spoiled rid := fun h => (k.1 _).1 h (not_not.1 w)
  rw [serve_seq]
  erw [serve_hi]
  simp only [plusFront, tr, if_pos (And.intro free all), via_map, acts_lo, via_bind, bind_map_left]
  refine .same _ fun T' => ?_
  rcases e : T'.spoil with _ | W
  · simp only [told, e, Option.map_none]
    exact .pure ⟨rfl, rfl, fun n => by simpa using k.1 n, k.2⟩
  · simp only [told, e, Option.map_some, serve_seq, serve_sample, via_bind, via_sample, bind_map_left, rebuilt_thin]
    refine .same _ fun u => .pure ⟨?_, rfl, fun n => ?_, k.2⟩
    · simp only [down]
      congr 1
      funext n
      by_cases e : n = rid
      · subst e; simp only [update_self, Option.map_some]; rfl
      · simp only [update_of_ne e]
    · by_cases e : n = rid
      · subst e; simp
      · simpa [e] using k.1 n

theorem track_eq (s : E.Sim) (P rid) : s.track P rid = if AllIn s.base.runs P rid then s.base.tracks rid else none := by
  unfold Extra.Sim.track AllIn; congr
theorem serve_track (s : E.Sim) (a P rid) : (hi (.track P rid)).serve (lowerSim E X M) (s.base, a) =
    pure ((s.track P rid).map fun T => thin rid T.car T.vals, s.base, a) := by
  refine (serve_hi ..).trans ?_
  simp only [plusFront, via_pure, track_eq]
  split_ifs <;> rfl
theorem of_track {s : E.Sim} {P rid T} (e : s.track P rid = some T) : AllIn s.base.runs P rid ∧ s.base.tracks rid = some T := by
  rw [track_eq] at e
  split_ifs at e with h
  exact ⟨h, e⟩

theorem par_closes (ok : G.Ok) {s : E.Sim} {a} (k : Marked a s) (i) (u : Course G) :
    Par (fun p q => p.1.1 = q.1 ∧ p.1.2 = down q.2 ∧ p.2.1 = q.2.base ∧ Marked p.2.2 q.2)
      ((closesL X M hi i u (down s)).serve (lowerSim E X M) (s.base, a)) ((closes X M i u s).via fun c => lo (.inr c)) := by
  have goal (s : E.Sim) : (fun c => ((down s).world u.view.rid).map fun w =>
      ((down s).shown u.view.rid).elim ((down s).offset X w.2.2 true u.req.prog u.view c,
        (Ideal.span (Set.range (testedOn (E := E) u.req.prog u.view (w.1, w.2.1) c))).toAddSubgroup) fun β =>
        ((down s).offset X w.2.2 true u.req.prog u.view c + (down s).blinded u.req.prog u.view (w.1, w.2.1) β c, ⊥) : E.commits.Goal) =
      fun c => (s.world u.view.rid).map fun w => (s.shown u.view.rid).elim (s.offset X w.2.2 true u.req.prog u.view c,
        (Ideal.span (Set.range (testedOn (E := E) u.req.prog u.view (w.1, w.2.1) c))).toAddSubgroup) fun β =>
        (s.offset X w.2.2 true u.req.prog u.view c + s.blinded u.req.prog u.view (w.1, w.2.1) β c, ⊥) := by
    funext c
    rw [show (down s).world u.view.rid = (s.world u.view.rid).map _ from rfl, Option.map_map]
    exact congrArg (Option.map · _) (funext fun w => by simp only [comp, offset_thin ok]; rfl)
  unfold closesL closes
  simp only [ne_eq, world_down, serve_ite, via_ite]
  refine .ite (fun _ => .pure ⟨goal s, rfl, rfl, k⟩) fun w => ?_
  rw [serve_seq]
  erw [serve_track]
  simp only [pure_bind]
  rcases e : s.track u.req.prog u.view.rid with _ | T
  · exact .pure ⟨rfl, rfl, rfl, k⟩
  obtain ⟨all, hT⟩ := of_track e
  have free : ¬ a.spoiled u.view.rid := fun h => (k.1 _).1 h (not_not.1 w)
  simp only [Option.map_some, Option.elim, serve_seq]
  erw [serve_hi]
  simp only [plusFront, via_pure, pure_bind, serve_ite, via_ite, free, all, hT,
    not_false_eq_true, true_and, Option.mem_def, Option.some.injEq, exists_eq_left']
  have k' {p : Prop} : Marked ⟨a.spoiled, fun v => a.good v ∨ (p ∧ v = u.view)⟩
      { s with verdict := update s.verdict u.view.rid (some (u.view, p)) } := ⟨k.1, fun n v h => by
    by_cases e : n = u.view.rid
    · subst e
      simp only [update_self, Option.some.injEq, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      exact .inr ⟨h.2, h.1.symm⟩
    · exact .inl (k.2 n v (by simpa only [update_of_ne e] using h))⟩
  refine .ite (fun _ => .pure ⟨funext fun c => congrArg (fun y : E.tallies.Entry => some (y c, ⊥))
    (offset_thin ok { s with verdict := _ } u.view.rid T true u.req.prog u.view), rfl, rfl, k'⟩) fun _ => ?_
  simp only [serve_map, via_map]
  exact (par_redraws k' u.req u.view.rid T all hT).map fun p q e => ⟨by rw [e.1]; exact goal q, e⟩

theorem alike (ok : G.Ok) : Alike₂ (E := E) (lowerSim E X M) Rel (layer X M hi) (Extra.simulator X M lo) where
  fix k k' := by
    rintro _ ⟨_, a⟩ s ⟨rfl, rfl, m⟩
    simp only [layer, Extra.simulator, serve_seq]
    erw [serve_hi]
    simp only [plusFront, Setting.front, Setting.simulator, acts, via_map, via_call, Functor.map_map, bind_map_left]
    rw [← bind_pure_comp]
    refine .same _ fun _ => ?_
    simp only [fresh, serve_seq, serve_hi, plusFront, via_pure, pure_bind, serve_pure]
    exact .pure ⟨Prod.ext rfl (or_self False), rfl, m⟩
  draw i := by
    rintro _ ⟨_, a⟩ s ⟨rfl, rfl, m⟩
    refine par_done ?_
    rw [serve_map]
    erw [serve_hi]
    simp only [Extra.simulator, plusFront, Setting.front, via_map, via_call, Functor.map_map]
    exact (Par.leaves (Ends.triv _)).map fun _ _ e => ⟨e.1, .still m⟩
  start i x y := by
    rintro _ ⟨_, a⟩ s ⟨rfl, rfl, m⟩
    refine par_done ?_
    rw [serve_map]
    erw [serve_hi]
    simp only [Extra.simulator, plusFront, via_bind, via_call, map_bind]
    refine .same _ fun o => ?_
    rcases o with _ | ⟨rid, n⟩
    · exact .pure ⟨rfl, .still m⟩
    rcases X.parse x with _ | z
    · exact .pure ⟨rfl, .still m⟩
    simp only [via_map, acts_lo, Functor.map_map]
    exact (Par.leaves (Ends.via (known_started s.base i n x rid) _)).map fun _ _ e => e.1 ▸ ⟨rfl, .base m e.2⟩
  go i n := by
    rintro _ ⟨_, a⟩ s ⟨rfl, rfl, m⟩
    refine par_done ?_
    simp only [Extra.simulator, show (down s).runs = s.runs from rfl, show (down s).base.runs = s.base.runs from rfl]
    rcases s.runs i n with _ | L
    · rcases e : s.base.runs i n with _ | c | c | _ <;> try exact .pure ⟨rfl, .still m⟩
      simp only [ne_eq, world_down]
      by_cases w : s.world c.view.rid = none
      · have free : ¬ a.spoiled c.view.rid := fun h => (m.1 _).1 h w
        rw [if_neg (not_not.2 w), serve_seq]
        erw [serve_hi]
        simp only [plusFront, e]
        by_cases t : s.track c.req.prog c.view.rid = none
        · rw [if_pos (Or.inr t), if_neg (fun h : ¬ a.spoiled c.view.rid ∧ _ => by rw [track_eq, if_pos h.2.1] at t; exact h.2.2 t)]
          exact .pure ⟨rfl, .still m⟩
        · obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.1 t
          rw [if_neg (not_or.2 ⟨not_not.2 w, t⟩), if_pos ⟨free, (of_track hT).1, by rw [(of_track hT).2]; nofun⟩]
          simp only [Setting.front, via_map, via_bind, via_call, acts_lo, map_bind, bind_assoc, bind_map_left, serve_map]
          refine .same _ fun _ => (Par.leaves (Ends.via (stays_join e _) _)).bind ?_
          rintro o _ ⟨rfl, h⟩
          exact (par_keep m i n h).map fun p q k => ⟨by rw [k.1], k.2⟩
      · rw [if_pos w, if_pos (Or.inl w)]
        exact .pure ⟨rfl, .still m⟩
    · simp only [serve_map, serve_passes serve_hash, Functor.map_map, table_down]
      exact (Par.leaves (Ends.triv _)).map fun _ _ e => e.1 ▸ ⟨rfl, rfl, rfl, m⟩
  reply i n y := by
    rintro _ ⟨_, a⟩ s ⟨rfl, rfl, m⟩
    refine par_done ?_
    simp only [Extra.simulator, show (down s).runs = s.runs from rfl, show (down s).base.runs = s.base.runs from rfl]
    rcases s.runs i n with _ | L
    · rcases e : s.base.runs i n with _ | c | c | _ <;> try exact .pure ⟨rfl, .still m⟩
      simp only [ne_eq, world_down, serve_ite]
      refine .ite (fun _ => .pure ⟨rfl, .still m⟩) fun w => ?_
      have free : ¬ a.spoiled c.view.rid := fun h => (m.1 _).1 h (not_not.1 w)
      rw [serve_seq]
      erw [serve_hi]
      simp only [plusFront, e, if_pos free, via_map, via_bind, via_call, acts_lo, bind_assoc, bind_map_left, serve_map]
      refine .same _ fun _ => (Par.leaves (Ends.via (stays_takes s.base i n c y) _)).bind ?_
      rintro o _ ⟨rfl, h⟩
      rw [← id_map ((relays i n s o).via _)]
      exact (par_keep m i n h).map fun p q k => ⟨k.1, k.2⟩
    · simp only [serve_map, serve_passes serve_hash, Functor.map_map, table_down]
      exact (Par.leaves (Ends.triv _)).map fun _ _ e => e.1 ▸ ⟨rfl, rfl, rfl, m⟩
  entry mem i n b u := by
    rintro _ ⟨_, a⟩ s ⟨rfl, rfl, m⟩
    have first : Both₂ (lowerSim E X M) (Rel (E := E)) (do
        let r ← (if b ∧ mem.tally.Others (tag b u.view) (frame (E := E) X b u.req.prog u.view).P i then closesL X M hi i u (down s)
          else pure (fun c => some ((down s).joined X u.req.prog u.view c, ⊥), down s))
        (r.1, ·) <$> fresh hi (r.2, False)) (s.base, a)
        (if b ∧ mem.tally.Others (tag b u.view) (frame (E := E) X b u.req.prog u.view).P i then (closes X M i u s).via fun c => lo (.inr c)
          else pure (fun c => some (s.joined X u.req.prog u.view c, ⊥), s)) := par_done (by
      rw [serve_ite]
      exact .ite (fun _ => (par_closes ok m i u).mono fun p q k => ⟨k.1, by rw [k.2.1]; rfl, k.2.2⟩) fun _ => .pure ⟨rfl, .still m⟩)
    have := first.bind (Rel' := fun p q => p.1.1 = q.1 ∧ Rel p.1.2 p.2 q.2) fun p q k => Par.same (sample (unif E.tallies.Entry))
      (f := fun d => pure (((p.1.1.entry (frame (E := E) X b u.req.prog u.view).rings
          (mem.tally.Others (tag b u.view) (frame (E := E) X b u.req.prog u.view).P i)
          (mem.tally.total (tag b u.view) (frame (E := E) X b u.req.prog u.view).P i) d,
        mem.tally.Others (tag b u.view) (frame (E := E) X b u.req.prog u.view).P i ∧ p.1.1.Tight (frame (E := E) X b u.req.prog u.view).rings),
        p.1.2), p.2))
      (g := fun d => pure ((q.1.entry (frame (E := E) X b u.req.prog u.view).rings
          (mem.tally.Others (tag b u.view) (frame (E := E) X b u.req.prog u.view).P i)
          (mem.tally.total (tag b u.view) (frame (E := E) X b u.req.prog u.view).P i) d,
        mem.tally.Others (tag b u.view) (frame (E := E) X b u.req.prog u.view).P i ∧ q.1.Tight (frame (E := E) X b u.req.prog u.view).rings),
        q.2)) fun d => .pure ⟨by rw [k.1], k.2⟩
    simp only [Both₂, layer, Extra.simulator]
    rw [serve_seq]
    convert this using 1 <;> split_ifs <;> rfl
  finish i n := by
    rintro _ ⟨_, a⟩ s ⟨rfl, rfl, m⟩
    simp only [layer, serve_map]
    rw [← id_map ((Extra.simulator X M lo).finish i n s), show (id : E.Sim → E.Sim) = Prod.snd ∘ ((), ·) from rfl, comp_map]
    refine Par.map (par_done ?_) fun p q k => k.2
    simp only [Extra.simulator, show (down s).verdict = s.verdict from rfl, show (down s).base.runs = s.base.runs from rfl]
    rcases e : s.base.runs i n with _ | c | c | _ <;> try exact .pure ⟨trivial, .still m⟩
    simp only [world_down]
    split_ifs with w
    · rw [serve_map]
      erw [serve_hi]
      simp only [plusFront, e, if_pos (show ¬ a.spoiled c.view.rid ∧ a.good c.view from ⟨fun h => (m.1 _).1 h w.1, m.2 _ _ w.2⟩),
        Setting.front, via_map, acts_lo, Functor.map_map]
      exact (Par.leaves (Ends.via (known_verdict s.base i n _) _)).map fun _ _ e => e.1 ▸ ⟨trivial, .base m e.2⟩
    · exact .pure ⟨trivial, .still m⟩
  result i n t x s := by
    refine (serve_hi (.result i n) x).trans ?_
    simp only [plusFront, via_map, via_call]; rfl
  shows mem i n u := by
    rintro _ ⟨_, a⟩ s ⟨rfl, rfl, m⟩
    refine par_done ?_
    rw [serve_seq]
    erw [serve_track]
    simp only [Extra.simulator, pure_bind, serve_seq]
    refine Par.bind (Rel := fun p q => p.1 = down q ∧ p.2.1 = q.base ∧ Marked p.2.2 q) ?_ ?_
    · rcases e : s.track u.req.prog u.view.rid with _ | T
      · exact .pure ⟨rfl, rfl, m⟩
      · exact par_redraws m u.req u.view.rid T (of_track e).1 (of_track e).2
    · rintro ⟨_, _, a⟩ q ⟨rfl, rfl, m⟩
      simp only [serve_sample, bind_map_left, serve_pure, unveils_down ok, table_down]
      exact .same _ fun _ => .pure ⟨rfl, rfl, rfl, m⟩
  pads i r g u := by
    rintro _ ⟨_, a⟩ s ⟨rfl, rfl, m⟩
    simp only [layer, Extra.simulator, table_down]

end RobustTools.Proof.Batch
