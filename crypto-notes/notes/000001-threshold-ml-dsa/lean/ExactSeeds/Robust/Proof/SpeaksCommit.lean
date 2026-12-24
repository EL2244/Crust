import ExactSeeds.Robust.Proof.SpeaksSound
import ExactSeeds.Robust.Proof.SpeaksTiedCore
/-! The two games commit to one entry, and the host of entries sees no foul. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}

/-- The call to the host of entries. -/
def entering' (μ : X.G.Streams) (m : X.Mem) (st : X.St) (i : X.G.H) (v : X.G.Sight) (q : X.G.Test) : X.Enter :=
  ⟨v.g, i, v.frame q, X.ownEntry μ m st v q i⟩
theorem act_span_zero {K I : Type} [CommRing K] : (Ideal.span (Set.range (0 : I → K))).toAddSubgroup = ⊥ := by
  rw [Ideal.span_eq_bot.2 (by rintro _ ⟨_, rfl⟩; rfl)]
  rfl
theorem act_unif {α : Type} (f f' : Fintype α) (b b' : Nonempty α) : @unif α f b = @unif α f' b' := by
  rw [Subsingleton.elim f f']
/-- The host of entries draws one uniform entry. -/
theorem act_entries (b : X.Enter) (E : X.entering.Log) : X.entries b E = (unif X.G.tallies.Entry).map fun e =>
    (((E.goal b.g b.a b.d).entry b.a.rings (E.Others b.g b.a.P b.j) (E.total b.g (·.2)) e,
      E.Others b.g b.a.P b.j ∧ (E.goal b.g b.a b.d).Tight b.a.rings),
      entriesAfter E b ((E.goal b.g b.a b.d).entry b.a.rings (E.Others b.g b.a.P b.j) (E.total b.g (·.2)) e)) := by
  refine (PMF.map_comp _ _ _).trans (congrArg₂ PMF.map (funext fun e => ?_) (act_unif _ _ _ _))
  simp only [comp_apply, entriesAfter]
  congr!
/-- So does the simulator. -/
theorem act_draw (s : X.G.tallies.State) (g : X.G.Dg) (j : X.G.H) (b : X.G.tallies.Frame) (w : X.G.tallies.Goal) :
    s.draw g j b w = sample (unif X.G.tallies.Entry) >>= fun e => RobustTools.Committing.State.commitTo
      { s with tight := update s.tight g (s.Others g b.P j ∧ w.Tight b.rings) } g j b
      (w.entry b.rings (s.Others g b.P j) (s.total g b.P j) e) :=
  congrArg (fun l => sample l >>= _) (act_unif _ _ _ _)
section Logs
variable (R : Ready μ p y L x W i n v)
include R
/-- An entry in the log has a seat with its frame and its value. -/
theorem Ready.made_seat {g w} (e : L.2.made g j = some w) : ∃ z, p.tally.seat g j = some z ∧ w.1 = z.frame ∧ w.2.2 = z.m := by
  have := R.entries.made g j
  rw [e] at this
  obtain ⟨z, a, b⟩ := Option.map_eq_some_iff.1 this.symm
  exact ⟨z, a, (congrArg Prod.fst b).symm, (congrArg Prod.snd b).symm⟩
theorem Ready.made_iff {g} : L.2.made g j ≠ none ↔ p.tally.seat g j ≠ none := by
  have := congrArg Option.isSome (R.entries.made g j)
  simp only [Option.isSome_map] at this
  simp only [← Option.isSome_iff_ne_none, this]
theorem Ready.others_iff : L.2.Others v.g v.O i ↔ x.tally.Others v.g v.O i :=
  forall₂_congr fun _ _ => R.tally ▸ R.made_iff
/-- A sum over the log under the digest of the view runs over the other honest senders. -/
theorem Ready.total {A : Type} [AddCommMonoid A] (φ : X.entering.Own × X.entering.Entry → A) :
    L.2.total v.g φ = ∑ l ∈ (v.O \ X.C).erase i, ((L.2.made v.g l).map fun w => φ w.2).getD 0 := by
  refine (sum_subset (subset_univ _) fun l _ hl => ?_).symm
  rcases e : L.2.made v.g l with _ | w
  · rfl
  · obtain ⟨z, a, -⟩ := R.made_seat e
    exact (hl (R.order.seat_at a).1).elim
theorem Ready.total_entries : L.2.total v.g (·.2) = x.tally.total v.g v.O i := by
  rw [R.total]
  refine sum_congr (by ext l; simp) fun l _ => ?_
  have := congrArg (Option.map Prod.snd) (R.tied.made v.g l)
  simp only [Option.map_map] at this
  exact congrArg (·.getD 0) this
end Logs

section Ready
variable (R : Ready μ p y L x W i n v) (h : TrueAt μ p x i v τ) (hq : v.check X.t = some q)
include R hq
theorem Ready.open : x.tally.Open v.g i (v.frame q) := by
  obtain ⟨⟨c, u⟩, -⟩ := R.order.grown.check hq
  exact ⟨by simpa [Sight.frame] using R.order.mem, R.tally ▸ R.order.unseated, c, by simpa [Sight.frame] using u⟩
theorem Ready.others_said : x.tally.Others v.g v.O i ↔ ∀ l ∈ (v.O \ X.C).erase i, p.said v.g l :=
  R.tally ▸ R.order.others (by simp [hq])
/-- At the last honest commit, the data of all honest senders add up. -/
theorem Ready.total_own (o : x.tally.Others v.g v.O i) {A : Type} [AddCommMonoid A] (φ : X.entering.Own → A) :
    φ (X.ownEntry μ p.m p.st v q i) + L.2.total v.g (fun w => φ w.1) = ∑ l ∈ v.O \ X.C, φ (X.ownEntry μ p.m p.st v q l) := by
  rw [R.total, ← add_sum_erase _ _ R.order.mem]
  refine congrArg _ (sum_congr rfl fun l hl => ?_)
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 (R.others_iff.2 o l (by simpa using hl))
  rw [e, ← R.tied.data v q l w R.order.leads hq e]
  rfl
/-- The host of entries sees no foul. -/
theorem Ready.fair_entries : ¬ L.2.Fouls v.g i (v.frame q) := by
  have o := R.order
  rintro (f | f | f | ⟨l, w, e, f⟩ | ⟨ho, -, g, c, l, w, e, b, -, all⟩)
  · exact f (by simpa [Sight.frame] using o.mem)
  · exact f.not_ge o.fits
  · exact R.made_iff.1 f o.unseated
  · obtain ⟨z, a, b, -⟩ := R.made_seat e
    obtain ⟨-, -, q', k', b'⟩ := o.seat_at a
    obtain rfl : q = q' := Option.some.inj (hq.symm.trans k')
    exact f (b.trans b')
  · obtain ⟨z, a, fr, -⟩ := R.made_seat e
    obtain ⟨u, q', lu, rfl, k', fr', sl, -⟩ := o.seats _ _ _ a
    have wu : p.Whole u := by
      refine ⟨lu, (o.of_said lu sl).2.1, fun j hj => ?_⟩
      by_cases e' : j = l
      · exact e' ▸ sl
      obtain ⟨z', a'⟩ := Option.ne_none_iff_exists'.1 (R.made_iff.1 (all j (by rw [fr, fr']; simpa [Sight.frame, e'] using hj)))
      obtain ⟨_, _, -, -, -, -, sj, -⟩ := o.seats _ _ _ a'
      exact sj
    have wv : (p.sent i n v).Whole v := R.whole.1 (R.last.2 ((R.others_said hq).1 (R.others_iff.1 ho)))
    obtain rfl := o.after'.tally_once wu.after wv k' hq (by rw [← fr', ← fr]; exact b)
    exact o.not_whole wu
include h
/-- At the last honest commit the log finds the replies true exactly if they are. -/
theorem Ready.sound (d : X.G.Packet) (o : x.tally.Others v.g v.O i) :
    ((x.forms X.A X.t p.m v i τ d).2.Sound q c ↔ (X.vals μ p.m p.st).True q c) ∧
    ((x.forms X.A X.t p.m v i τ d).2.Sound q c ↔ ∀ b, (X.vals μ p.m p.st).tested q v.last c b = 0) :=
  have w : (p.sent i n v).Whole v := R.whole.1 (R.last.2 ((R.others_said hq).1 o))
  ⟨sound_true (p := p.sent i n v) R.order.after' w hq (fun _ _ _ D => R.record_after h D) fun _ _ D => R.blank_after D,
    sound_iff (p := p.sent i n v) R.order.after' w hq (fun _ _ _ D => R.record_after h D) (fun _ _ D => R.blank_after D) R.tied.safe⟩
/-- Then both games aim at one sum. -/
theorem Ready.goal (d : X.G.Packet) (o : x.tally.Others v.g v.O i) :
    L.2.goal v.g (v.frame q) (X.ownEntry μ p.m p.st v q i) = goalOf p.m (x.forms X.A X.t p.m v i τ d).2 v q := by
  funext c
  have e : (X.ownEntry μ p.m p.st v q i).e c + L.2.total v.g (·.1.e c) = fun b => (X.vals μ p.m p.st).tested q v.last c b := by
    rw [R.total_own hq o (·.e c)]
    funext b
    rw [Finset.sum_apply]
    exact sum_factors R.order.grown R.order.fits hq b
  simp only [RobustTools.Tallying.Log.goal, R.tied.closed, goalOf, e]
  by_cases z : ∀ b, (X.vals μ p.m p.st).tested q v.last c b = 0
  · have e₀ : (fun b => (X.vals μ p.m p.st).tested q v.last c b) = 0 := funext z
    rw [if_pos ((R.sound h hq d o).2.2 z), if_neg fun t => t.2 e₀, e₀, R.total_own hq o (·.t c),
      sum_entries R.order.grown R.order.fits hq z, act_span_zero]
  · rw [if_neg fun t => z ((R.sound h hq d o).2.1 t), if_pos ⟨trivial, fun t => z (congrFun t)⟩]
/-- The answer of the host of entries is the entry that the simulator draws. -/
theorem Ready.entry (d : X.G.Packet) : X.entries (entering' μ p.m p.st i v q) L.2 = (unif X.G.tallies.Entry).map fun e =>
    let x' := (x.forms X.A X.t p.m v i τ d).2
    ((entryOf p.m x' v i q e, Fixes p.m x' v i q), entriesAfter L.2 (entering' μ p.m p.st i v q) (entryOf p.m x' v i q e)) := by
  have m (e : X.G.tallies.Entry) : (L.2.goal v.g (v.frame q) (X.ownEntry μ p.m p.st v q i)).entry (v.frame q).rings
      (L.2.Others v.g (v.frame q).P i) (L.2.total v.g (·.2)) e = entryOf p.m (x.forms X.A X.t p.m v i τ d).2 v i q e := by
    show _ = RobustTools.Committing.Goal.entry _ _ (x.tally.Others v.g v.O i) (x.tally.total v.g v.O i) e
    rw [R.total_entries, show L.2.Others v.g (v.frame q).P i = _ from propext R.others_iff]
    by_cases o : x.tally.Others v.g v.O i
    · rw [R.goal h hq d o]
    · funext c
      simp only [RobustTools.Committing.Goal.entry, if_neg o]
  have t : (L.2.Others v.g (v.frame q).P i ∧ (L.2.goal v.g (v.frame q) (X.ownEntry μ p.m p.st v q i)).Tight (v.frame q).rings) =
      Fixes p.m (x.forms X.A X.t p.m v i τ d).2 v i q :=
    propext (R.others_iff.and Iff.rfl |>.trans (and_congr_right fun o => by rw [R.goal h hq d o]))
  rw [act_entries]
  simp only [entering', m, t]
theorem Ready.committed (d : X.G.Packet) (e : X.G.tallies.Entry) (salt) : Entries μ p (entriesAfter L.2 (entering' μ p.m p.st i v q) e)
    (commitAt p.tally v i q e salt (Fixes p.m (x.forms X.A X.t p.m v i τ d).2 v i q)) := by
  have t := R.entries
  refine ⟨fun f => f.elim t.fair (R.fair_entries hq), fun g j => ?_, fun u q' j w l k' e' => ?_, t.closed, fun u q' c l k' f us => ?_⟩
  · simp only [entriesAfter, entering', commitAt, RobustTools.Committing.State.put]
    by_cases a : g = v.g
    · subst a
      by_cases b : j = i
      · subst b; simp
      · simpa [b] using t.made v.g j
    · simpa [a] using t.made g j
  · simp only [entriesAfter, entering'] at e'
    by_cases a : u.g = v.g
    · obtain rfl := Leads.unique R.order.tidy l R.order.leads a
      by_cases b : j = i
      · subst b
        obtain rfl : q = q' := Option.some.inj (hq.symm.trans k')
        simp only [update_self, Option.some.injEq] at e'
        subst e'
        rfl
      · exact t.data u q' j w l k' (by simpa [b] using e')
    · exact t.data u q' j w l k' (by simpa [a] using e')
  · by_cases a : u.g = v.g
    · obtain rfl := Leads.unique R.order.tidy l R.order.leads a
      obtain rfl : q = q' := Option.some.inj (hq.symm.trans k')
      have f : Fixes p.m (x.forms X.A X.t p.m u i τ d).2 u i q := by simpa [commitAt, RobustTools.Committing.State.put] using f
      obtain ⟨_, z⟩ := f.2 c (by simpa [Sight.frame] using us)
      refine (R.sound h hq d f.1).1.1 ?_
      by_contra ns
      simp [goalOf, ns] at z
    · exact t.sound u q' c l k' (by simpa [commitAt, RobustTools.Committing.State.put, a] using f) us
end Ready
end ExactSeeds.Robust.Proof.Setup
