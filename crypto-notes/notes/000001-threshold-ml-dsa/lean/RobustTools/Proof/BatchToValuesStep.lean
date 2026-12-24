import RobustTools.Proof.BatchToValuesClose
import RobustTools.Proof.BatchToValuesMute
/-! Each call gives one distribution under the log of entries and under goals on values, up to the mark. -/
noncomputable section
namespace RobustTools.Proof.Batch.Values
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra Engine
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {A B τ : Type}

variable (X M) in
/-- Equal answers and states, and the invariant `I`, up to the mark. -/
def Cmp (I : E.Mem → Hy E → τ → RS G × Tb₁ E → Prop) (p : Prog (Ask₁ E) (Ans₁ E) (A × E.Mem × Hy E × τ))
    (p' : Prog (Ask₁ E) (Ans₁ E) (A × E.Mem × Hy E)) (b : RS G × Tb₁ E) : Prop :=
  Upto (fun r => r.1.2.2.bad) (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2.1 = r'.1.2.1 ∧ r.1.2.2.1 = r'.1.2.2 ∧ r.2 = r'.2 ∧
    I r.1.2.1 r.1.2.2.1 r.1.2.2.2 r.2) (lawWith (below X M) p b) (lawWith (below X M) p' b)

section Cmp
variable {I : E.Mem → Hy E → τ → RS G × Tb₁ E → Prop} {b : RS G × Tb₁ E} {m : E.Mem} {y : Hy E} {L : τ}
theorem Cmp.pure {a : A} (h : y.bad ∨ I m y L b) : Cmp X M I (pure (a, m, y, L)) (pure (a, m, y)) b :=
  Coupled.pure (h.imp id fun k => ⟨rfl, rfl, rfl, rfl, k⟩)
theorem Cmp.seq (q : Prog (Ask₁ E) (Ans₁ E) B) {f : B → Prog (Ask₁ E) (Ans₁ E) (A × E.Mem × Hy E × τ)} {f'}
    (h : ∀ r ∈ (lawWith (below X M) q b).support, Cmp X M I (f r.1) (f' r.1) r.2) : Cmp X M I (q >>= f) (q >>= f') b := fun F F' h1 k => by
  rw [lawWith_seq, lawWith_seq, mean_bind, mean_bind, one_mul, add_zero]
  exact mean_mono _ fun r hr => by simpa only [one_mul, add_zero] using h r hr F F' h1 k
theorem Cmp.map (q : Prog (Ask₁ E) (Ans₁ E) B) {f : B → A × E.Mem × Hy E} {L : B → τ}
    (h : ∀ r ∈ (lawWith (below X M) q b).support, (f r.1).2.2.bad ∨ I (f r.1).2.1 (f r.1).2.2 (L r.1) r.2) :
    Cmp X M I ((fun z => ((f z).1, (f z).2.1, (f z).2.2, L z)) <$> q) (f <$> q) b := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact .seq q fun r hr => .pure (h r hr)
theorem Cmp.bad {p p'} (h : Leaves (Hy.bad ·.2.2) p') : Cmp (A := A) X M I p p' b := Upto.all (lawWith_leaves h b)
theorem Cmp.answer {p p'} (h : Cmp (A := A) X M I p p' b) (g : A → B) :
    Cmp X M I ((fun r => (g r.1, r.2)) <$> p) ((fun r => (g r.1, r.2)) <$> p') b := by
  unfold Cmp
  rw [lawWith_map, lawWith_map]
  exact Upto.map _ _ h (fun _ _ k => .inr ⟨congrArg g k.1, k.2⟩) fun _ => id
theorem Cmp.ite {c : Prop} [Decidable c] {p q p' q'} (h : c → Cmp (A := A) X M I p p' b) (k : ¬ c → Cmp X M I q q' b) :
    Cmp X M I (if c then p else q) (if c then p' else q') b := by
  split_ifs with e
  exacts [h e, k e]
end Cmp

variable (X M) in
def Good (m : E.Mem) (y : Hy E) (L : E.tallies.Log) (b : RS G × Tb₁ E) : Prop :=
  Base X M m.runs y.sim b.1.1.1 ∧ Kept X m.runs y.sim b.1.1.1 m.tally.seat L
variable (X M) in
abbrev left (src : (x : E.tallies.Ask) → τ → PMF (x.Ans × τ)) := mute (sourced X M (up₁ (E := E)) peek₁ src)
variable (E X M) in
abbrev right := mute ((hyb (E := E) X M (up₁ (E := E)) (truly peek₁)).core X)
/-- Frames and entries of seats. -/
def Seats (s s' : E.commits.State) : Prop := ∀ κ l, (s'.seat κ l).map (fun x => (x.frame, x.m)) = (s.seat κ l).map fun x => (x.frame, x.m)

variable {m m' : E.Mem} {y y' : Hy E} {L : E.tallies.Log} {b b' : RS G × Tb₁ E} {i : G.H} {n : ℕ} {u : Course G}
theorem Good.move (g : Good X M m y L b) (e : b'.1.1.1 = b.1.1.1) (mv : Moves m.runs m'.runs b.1.1.1) (s : Seats m.tally m'.tally) :
    Good X M m' y L b' := by
  unfold Good
  rw [e]
  exact ⟨g.1.step g.1.rest mv g.1.firm g.1.copies, g.2.step g.1 g.1.rest mv s⟩
theorem Good.after (g : Good X M m y L b) (a : After X M m'.runs y.sim b.1.1.1 y' b'.1.1.1) (mv : Moves m.runs m'.runs b'.1.1.1)
    (s : Seats m.tally m'.tally) : y'.bad ∨ Good X M m' y' L b' :=
  a.imp id fun a => ⟨g.1.step a.1 mv a.2.1 a.2.2, g.2.step g.1 a.1 mv s⟩
theorem Seats.put {s : E.commits.State} {κ j x x'} (e : s.seat κ j = some x) (f : x'.frame = x.frame) (q : x'.m = x.m) :
    Seats s (s.put κ j x') := fun κ' l => by
  rw [put_at]
  split_ifs with p
  · rw [p.1, p.2, e, Option.map_some, Option.map_some, f, q]
  · rfl
theorem phase_moves (e : m.runs i n = some u) {p : Phase} (h : Shut u.phase → Shut p) (R : G.Real) :
    Moves m.runs (put m.runs i n (some { u with phase := p })) R :=
  .put (u' := { u with phase := p }) e rfl rfl (fun s => ⟨rfl, h s⟩) R
theorem mem_commit {s : E.commits.State} {κ a x r}
    (hr : r ∈ (lawWith (below X M) ((s.commitTo κ i a x).via fun z => hash₁ (.inl z)) b).support) :
    r.2.1 = b.1 ∧ ∃ salt, r.1.2 = s.put κ i ⟨a, x, salt, none, False, False, False⟩ :=
  have k : Leaves (fun o => ∃ salt, o.2 = s.put κ i ⟨a, x, salt, none, False, False, False⟩) (s.commitTo κ i a x) :=
    fun salt _ => ⟨salt, rfl⟩
  ⟨Turns.mem_aside _ _ (fun z => Turns.mem_hash₁ _) hr, ToIdeal.leaves_via k _ _ _ r hr⟩
theorem mem_latches {a r} (hr : r ∈ (lawWith (below X M) (latches hash₁ False m a) b).support) :
    r.2.1 = b.1 ∧ r.1.2.runs = m.runs ∧ r.1.2.tally = m.tally := by
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
  exact ⟨Turns.mem_aside (r := w) _ _ (fun z => Turns.mem_hash₁ _) hw, rfl, rfl⟩

/-- The log after an opening. -/
def unveiled {H : Type} [Fintype H] {f : ℕ} {S : Tallying H f} (L : S.Log) (b : S.Blind) (β : S.Blinds) : S.Log :=
  { L with shown := update L.shown b (some β) }
theorem unveiled_at {H : Type} [Fintype H] {f : ℕ} {S : Tallying H f} (L : S.Log) (b β b') :
    (unveiled L b β).shown b' = if b' = b then some β else L.shown b' := by
  by_cases p : b' = b <;> simp [unveiled, p]

theorem ideal_open {H : Type} [Fintype H] {f : ℕ} {S : Tallying H f} {L : S.Log} {b} (sn : L.shown b = none) {test : S.Blinds → Prop}
    (h : ∀ β : S.Blinds, (∀ κ c, L.Done κ b c → ∑ i, β c i * L.total κ (·.1.e c i) = L.total κ fun y => y.2 c - y.1.t c) ↔ test β)
    (i : Fintype S.Blinds) (n : Nonempty S.Blinds) :
    Tallying.ideal (.open b) L = (given (@unif _ i n) test).map fun β => (β, unveiled L b β) := by
  simp only [Tallying.ideal, sn, h]
  exact congrArg (fun j => (given (@unif _ j n) test).map fun β => (β, unveiled L b β)) (Subsingleton.elim _ i)

theorem cmp_commits (f : Fine E X M) {check : Bool} (g : Good X M (m.put i n u) y L b) (shut : check = true → Shut u.phase) :
    Cmp X M (Good X M) (commits' X hash₁ (left X M Tallying.ideal) m i n check u (y, L)) (commits' X hash₁ (right E X M) m i n check u y) b := by
  obtain ⟨⟨⟨R, T⟩, a⟩, tb⟩ := b
  unfold commits'
  refine .ite (fun free => ?_) fun _ => .pure (.inr (g.move (m := m.put i n u) rfl ?_ fun _ _ => rfl))
  swap
  · have := phase_moves (m := m.put i n u) (p := .over) (Plain.put_self ..) (fun _ => ⟨nofun, nofun⟩) R
    simpa only [Mem.put, Plain.put_put] using this
  simp only [left, right, mute, sourced, GoalCore.core, bind_map_left, bind_assoc, pure_bind, map_bind, map_pure]
  refine .seq _ fun r hr => ?_
  rcases goal_step f g.1 g.2 (Plain.put_self ..) shut free (fun l hl => by simp only [Mem.put, put, update_of_ne hl]) hr with bad | ⟨e, b', k⟩
  · exact .bad (leaves_seq _ fun _ => leaves_seq _ fun _ => bad)
  unfold Cmp
  rw [lawWith_seq, law_peek, PMF.pure_bind, lawWith_sample_seq, lawWith_sample_seq, e]
  have law := k.law
  dsimp only at law ⊢
  have one : Tallying.ideal (.enter (tag check u.view) i (frame X check u.req.prog u.view) (ownOf X r.1.2.sim R i n check u)) L =
      _ := (PMF.map_comp _ _ fun x => (x, Entries.note L (tag check u.view) i (frame X check u.req.prog u.view)
        (ownOf X r.1.2.sim R i n check u) x)).symm
  rw [one, law, PMF.bind_map, PMF.bind_map]
  intro F F' h1 hF
  rw [mean_bind, mean_bind, one_mul, add_zero]
  refine mean_mono _ fun d _ => le_of_le_of_eq ((?_ : Cmp X M (Good X M) _ _ r.2) F F' h1 hF) (by rw [one_mul, add_zero])
  refine .seq _ fun z hz => .pure (.inr ?_)
  obtain ⟨still, salt, sx⟩ := mem_commit hz
  unfold Good
  dsimp only
  rw [still, e, sx]
  exact ⟨b', k.keeps ⟨_, _, salt, none, False, False, False⟩ rfl⟩

theorem cmp_open (f : Fine E X M) (g : Good X M m y L b) (e : m.runs i n = some u) {φ : Option E.Opened → A} {m' : E.Mem}
    (mv : Moves m.runs m'.runs b.1.1.1) (s : Seats m.tally m'.tally) :
    Cmp X M (Good X M) ((fun r => (φ r.1, m', r.2)) <$> (left X M Tallying.ideal).shows m i n u (y, L))
      ((fun r => (φ r.1, m', r.2)) <$> (right E X M).shows m i n u y) b := by
  obtain ⟨⟨⟨R, T⟩, a⟩, tb⟩ := b
  simp only [left, right, mute, sourced, GoalCore.core, hyb, doneH, bind_map_left, bind_assoc, pure_bind, map_bind, map_pure]
  refine .seq _ fun r hr => ?_
  by_cases odd : r.1.2 ∨ ¬ Behind r.1.1 i n u ∨ ¬ Lone m.runs u
  · exact .bad (leaves_seq _ fun _ => leaves_seq _ fun _ => .inr (.inr odd))
  obtain ⟨o₁, o₂, o₃⟩ : ¬ r.1.2 ∧ Behind r.1.1 i n u ∧ Lone m.runs u := by simpa only [not_or, not_not] using odd
  obtain ⟨q, b', k', w⟩ := (opens_step f g.1 g.2 hr).resolve_left o₁
  have law : ∃ ν : E.tallies.Blinds → E.tallies.Log, Tallying.ideal (.open (u.view.rid, true)) L =
      (unveilsH X (fun κ => m.tally.sum κ (u.view.rid, true)) u r.1.1).map (fun β => (β, ν β)) ∧
      ∀ β ∈ (unveilsH X (fun κ => m.tally.sum κ (u.view.rid, true)) u r.1.1).support, Kept X m.runs
        { r.1.1 with shown := update r.1.1.shown u.view.rid (some β) } R m.tally.seat (ν β) := by
    have sh := (k'.shown u.view.rid).1
    unfold unveilsH
    cases sn : r.1.1.shown u.view.rid with
    | some β =>
      refine ⟨fun _ => L, by simp only [Tallying.ideal, sh, sn, Option.elim, PMF.pure_map], fun β' q => ?_⟩
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 q
      rw [← sn, update_eq_self]
      exact k'
    | none =>
      refine ⟨unveiled L (u.view.rid, true), ?_, fun β _ => ?_⟩
      · exact ideal_open (sh.trans sn) (open_iff f b' k' o₂ o₃ w sn) _ _
      · refine { k' with shown := fun g => ?_, done := fun κ g r' dn q => k'.done κ g r' dn ?_ }
        · by_cases p : g = u.view.rid
          · simp [unveiled_at, p, (k'.shown _).2]
          · simp [unveiled_at, p, k'.shown g]
        · by_cases p : g = u.view.rid
          · simp [p] at q
          · simpa [p] using q
  obtain ⟨ν, law, kept⟩ := law
  unfold Cmp
  rw [lawWith_sample_seq, lawWith_sample_seq, law, PMF.bind_map]
  intro F F' h1 hF
  rw [mean_bind, mean_bind, one_mul, add_zero]
  refine mean_mono _ fun β hβ => le_of_le_of_eq ((?_ : Cmp X M (Good X M) _ _ r.2) F F' h1 hF) (by rw [one_mul, add_zero])
  refine .seq _ fun z hz => .pure (.inr ?_)
  have hz' : ((((), looked X M y (shownH m.runs i n u r.1 β).2.1 False r.2.1), r.2) : (Unit × Hy E) × _) =
      (((), ⟨z.1.1, z.1.2, y.odd ∨ False⟩), z.2) := by
    have := law_done (X := X) (M := M) (b := r.2) (s := y) (pure ((), (shownH m.runs i n u r.1 β).2.1, False))
    rw [lawWith_pure, PMF.pure_map] at this
    refine ((PMF.mem_support_pure_iff _ _).1 (this ▸ ?_)).symm
    exact mem_lawWith_seq.2 ⟨_, mem_lawWith_pure.2 rfl, mem_lawWith_seq.2 ⟨z, hz, mem_lawWith_pure.2 rfl⟩⟩
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj hz'
  have e₃ : z.1.1 = (looked X M y (shownH m.runs i n u r.1 β).2.1 False r.2.1).sim := (congrArg (·.2.sim) e₁).symm
  obtain ⟨o, ⟨⟨R', T'⟩, a'⟩, tb'⟩ := r
  cases q
  have g' : Good X M m ⟨z.1.1, z.1.2, y.odd ∨ (shownH m.runs i n u o β).2.2⟩ (ν β) z.2 := by
    unfold Good
    dsimp only
    rw [e₃, ← e₂]
    refine ⟨Base.look (h := (shownH m.runs i n u o β).2.1) { b' with
      world := fun g t car T e => (b'.world g t car T e).imp fun _ k => ⟨k.any, k.table, k.known, k.mem, k.vals, k.all⟩
      shown := fun g q => ?_ } _, (kept β hβ).look _⟩
    by_cases p : g = u.view.rid
    · exact p ▸ w
    · exact b'.shown g (by simpa [shownH, p] using q)
  exact g'.move rfl (e₂ ▸ mv) s

end RobustTools.Proof.Batch.Values
