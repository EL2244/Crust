import RobustTools.Proof.BatchToValuesGoal
/-! An entry from the log and an entry from a goal on values have one distribution, and the invariant stays. -/
noncomputable section
namespace RobustTools.Proof.Batch.Values
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {c : Courses G} {h : E.Sim}
  {R : G.Real} {i : G.H} {n : ℕ} {L : E.tallies.Log} {m : E.commits.State} {u : Course G} {check : Bool}

theorem note_at {H : Type} [Fintype H] {f : ℕ} {S : Tallying H f} (L : S.Log) (κ j a d y κ' l) :
    (Entries.note L κ j a d y).made κ' l = if κ' = κ ∧ l = j then some (a, d, y) else L.made κ' l := by
  by_cases p : κ' = κ <;> by_cases q : l = j <;> simp [Entries.note, p, q]
theorem put_at {H : Type} [Fintype H] {S : Committing H} (s : S.State) (κ j x κ' l) :
    (s.put κ j x).seat κ' l = if κ' = κ ∧ l = j then some x else s.seat κ' l := by
  by_cases p : κ' = κ <;> by_cases q : l = j <;> simp [Committing.State.put, p, q]

variable (X c R L m i n check u) in
/-- What holds when a party forms its entry. -/
structure Enters : Prop where
  course : c i n = some u
  shut : check = true → Shut u.phase
  free : m.Open (tag check u.view) i (frame X check u.req.prog u.view)
  one : ¬ m.Split (tag check u.view) (frame X check u.req.prog u.view)
  run : ∃ Lv, living (R.runs i n) = some Lv ∧ Lv.req = u.req ∧ Lv.view.rid = u.view.rid

theorem Enters.mem (e : Enters X c R i n m u check) : i ∈ u.req.prog.preparers \ G.corrupt := by
  have := e.free.1
  simpa only [mem_sdiff, frame] using this
theorem Enters.cur (e : Enters X c R i n m u check) (h : E.Sim) : ∃ Lc, cur h R i n = some Lc := by
  obtain ⟨Lv, a, -⟩ := e.run
  unfold Values.cur
  cases h.runs i n with
  | none => exact ⟨Lv, a⟩
  | some L => exact ⟨L, rfl⟩

variable (f : Fine E X M) (b : Base X M c h R) (k : Kept X c h R m.seat L) (e : Enters X c R i n m u check)
include f b k e

theorem Kept.note (once : check = true → L.Others (tag check u.view) u.req.prog.preparers i → h.shown u.view.rid = none →
      (∀ κ r, ¬ L.Done κ (u.view.rid, true) r) ∧ ∃ ok, h.verdict u.view.rid = some (u.view, ok))
    (x : E.commits.Seat) (hx : x.frame = frame X check u.req.prog u.view) :
    Kept X c h R (m.put (tag check u.view) i x).seat
      (Entries.note L (tag check u.view) i (frame X check u.req.prog u.view) (ownOf X h R i n check u) x.m) := by
  have new := k.none_iff.2 e.free.2.1
  have same := fun {l z} q => k.alike (l := l) (z := z) e.one q
  obtain ⟨Lv, lv, p, -⟩ := e.run
  obtain ⟨sh, -, kn⟩ := p ▸ b.shape f lv
  obtain ⟨Lc, lc⟩ := e.cur h
  refine ⟨?_, fun κ l => ?_, k.shown, fun κ l a d y q => ?_, fun κ rid r ⟨j, z, mz, bl, hr, oth⟩ sn => ?_⟩
  · rintro (q | q | q | q | ⟨l, y, q, ne⟩ | ⟨last, sn, κ, r, dn⟩)
    · exact k.fair q
    · exact q e.free.1
    · exact absurd sh.preparers.2 (not_le.2 q)
    · exact q new
    · exact ne (same q)
    · cases check with
      | true => exact (once rfl last ((k.shown _).1.symm.trans sn)).1 κ r dn
      | false =>
        obtain ⟨j, z, mz, bl, -, oth⟩ := dn
        rcases (k.own κ j z.1 z.2.1 z.2.2 mz).2.2.2 with ⟨P, v, W, rfl, fr, -⟩ | ⟨_, _, -, -, -, fr, -⟩
        · have r : v.rid = u.view.rid := by rw [fr] at bl; exact congrArg Prod.fst bl
          have t : tag false v = tag false u.view := by simp only [tag, r]; rfl
          rw [t] at mz oth
          rw [same mz] at oth
          exact others_iff.1 oth i (mem_erase.2 ⟨(by rintro rfl; rw [new] at mz; cases mz), e.mem⟩) new
        · rw [fr] at bl; cases congrArg Prod.snd bl
  · rw [note_at, put_at]
    split_ifs
    · simp only [Option.map_some, hx]
    · exact k.seats κ l
  · rcases (Entries.note_made new _).1 q with q | ⟨rfl, rfl, q⟩
    · obtain ⟨a₁, a₂, a₃, a₄⟩ := k.own κ l a d y q
      refine ⟨a₁, a₂, fun l' z q' => ?_, a₄⟩
      rcases (Entries.note_made new _).1 q' with q' | ⟨rfl, -, rfl⟩
      exacts [a₃ l' z q', (same q).symm]
    · cases q
      refine ⟨kn, e.mem, fun l' z q' => ?_, ?_⟩
      · rcases (Entries.note_made new _).1 q' with q' | ⟨-, -, rfl⟩
        exacts [same q', rfl]
      · cases check with
        | false => exact .inl ⟨_, _, _, rfl, rfl, ownOf_some lc⟩
        | true => exact .inr ⟨n, u, e.course, e.shut rfl, rfl, rfl, fun L' q => ownOf_some q⟩
  · by_cases a : κ = tag check u.view
    · subst a
      have fr : z.1 = frame X check u.req.prog u.view := by
        rcases (Entries.note_made new _).1 mz with q | ⟨-, -, rfl⟩
        exacts [same q, rfl]
      rw [fr] at bl oth
      obtain ⟨rfl, rfl⟩ : u.view.rid = rid ∧ check = true := Prod.mk.inj bl
      refine (once rfl (others_iff.2 fun l hl => ?_) sn).2.elim fun ok q => ⟨_, ok, q, rfl⟩
      have old : (Entries.note L (tag true u.view) i (frame X true u.req.prog u.view) (ownOf X h R i n true u) x.m).made (tag true u.view) l =
          L.made (tag true u.view) l := by rw [note_at, if_neg fun q => ne_of_mem_erase hl q.2]
      rw [← old]
      by_cases a : l = j
      · rw [a, mz]; nofun
      · exact others_iff.1 oth l (mem_erase.2 ⟨a, mem_of_mem_erase hl⟩)
    · rw [note_at, if_neg fun q => a q.1] at mz
      refine k.done κ rid r ⟨j, z, mz, bl, hr, fun l hl => ?_⟩ sn
      have := oth l hl
      rwa [note_at, if_neg fun q => a q.1] at this

omit f b e in
theorem join_goal (e : Enters X c R i n m u false) (last : L.Others (tag false u.view) u.req.prog.preparers i) (r : G.Rg) :
    L.goal (tag false u.view) (frame X false u.req.prog u.view) (ownOf X h R i n false u) r = some (h.joined X u.req.prog u.view r + 0, ⊥) := by
  have new := k.none_iff.2 e.free.2.1
  have same := fun {l z} q => k.alike (l := l) (z := z) e.one q
  obtain ⟨Lc, lc⟩ := e.cur h
  let d := ownOf X h R i n false u
  have each (l) (hl : l ∈ u.req.prog.preparers \ G.corrupt) : ∃ W, (if l = i then d else ((L.made (tag false u.view) l).map (·.2.1)).getD d) =
      ownWith X h.bare false u.req.prog u.view W l := by
    split_ifs with a
    · subst a; exact ⟨_, ownOf_some lc⟩
    obtain ⟨z, mz⟩ := Option.ne_none_iff_exists'.1 (others_iff.1 last l (mem_erase.2 ⟨a, hl⟩))
    rcases (k.own _ l z.1 z.2.1 z.2.2 mz).2.2.2 with ⟨P, v, W, t, fr, q⟩ | ⟨_, _, -, -, t, -⟩
    · have p : P.preparers = u.req.prog.preparers := congrArg (·.P) (fr.symm.trans (same mz))
      refine ⟨W, ?_⟩
      simp only [mz, Option.map_some, Option.getD_some, q, ownWith, Bool.false_eq_true, if_false, Tallying.Own.mk.injEq, and_true]
      funext r
      simp only [entryOf, frame, Bool.false_eq_true, if_false, p, ← t]
    · exact absurd t.symm tag_ne
  have : Nonempty G.World := ⟨Lc.world (R.table u.req.prog)⟩
  choose! W each using each
  have sum {A : Type} [AddCommMonoid A] (φ : E.tallies.Own → A) := ((k.sum_last (fun _ _ => same) new e.mem d φ).resolve_right
    (not_not.2 last)).trans (sum_congr rfl fun l hl => congrArg φ (each l hl))
  have zero : Entries.tested L (tag false u.view) d r = 0 := (sum fun d => d.e r).trans (sum_eq_zero fun _ _ => rfl)
  rw [Entries.goal_none (k.shown _).2, if_neg (fun q => q.1), Tallies.spanned_eq_bot.2 zero, sum fun d => d.t r, add_zero]
  simp only [Sim.joined, Pi.neg_apply, Finset.sum_apply]
  exact congrArg (fun x => some (x, ⊥)) (join_sum _ _ _ r)

omit e in
theorem last_sums (e : Enters X c R i n m u true) (last : L.Others (tag true u.view) u.req.prog.preparers i) (cl : Closed c i u) {t car T}
    (w : h.world u.view.rid = some (t, car, T)) (r : G.Rg) :
    Entries.tested L (tag true u.view) (ownOf X h R i n true u) r = testedOn (E := E) u.req.prog u.view (t, car) r ∧ (r ∈ X.rings u.req.prog →
      (ownOf X h R i n true u).t r + L.total (tag true u.view) (·.1.t r) =
        h.offset X T true u.req.prog u.view r + h.blinded u.req.prog u.view (t, car) 0 r) := by
  have new := k.none_iff.2 e.free.2.1
  have same := fun {l z} q => k.alike (l := l) (z := z) e.one q
  obtain ⟨Lv, lv, p, q⟩ := e.run
  obtain ⟨sh, rb, kn⟩ := p ▸ b.shape f lv
  obtain ⟨rfl, mem, vals, all⟩ := built_part f b w lv p q
  obtain ⟨T', sane⟩ := b.firm
  let d := ownOf X h R i n true u
  have sums := built_sums f sh rb (v := u.view) (T := T) b.known.1 kn mem vals
    (fun l => if l = i then d else ((L.made (tag true u.view) l).map (·.2.1)).getD d) (fun l hl => by
      obtain ⟨n₂, u₂, Lr, Lw, x, b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := all l hl
      refine ⟨Lw, x, b₅, b₆, ?_⟩
      split_ifs with a
      · subst a
        obtain rfl := (Sane.same_run (s := (R, T')) f.profile sane b₄ lv (b₆.trans q.symm)).1
        rw [← b₇]
        exact ownOf_some b₃
      obtain ⟨z, mz⟩ := Option.ne_none_iff_exists'.1 (others_iff.1 last l (mem_erase.2 ⟨a, hl⟩))
      obtain ⟨n₀, u₀, c₁, c₂, c₃, c₄⟩ := cl l (mem_erase.2 ⟨a, hl⟩)
      rcases (k.own _ l z.1 z.2.1 z.2.2 mz).2.2.2 with ⟨_, _, _, t, -⟩ | ⟨n₁, u₁, a₁, -, a₂, -, a₄⟩
      · exact absurd t tag_ne
      obtain rfl := c₄ _ _ a₁ (tag_rid a₂).symm
      obtain rfl := c₄ _ _ b₁ b₂
      obtain rfl := Option.some.inj (a₁.symm.trans c₁)
      simp only [mz, Option.map_some, Option.getD_some, a₄ _ b₃, b₇, c₂, c₃]) r
  have sum {A : Type} [AddCommMonoid A] (φ : E.tallies.Own → A) := (k.sum_last (fun _ _ => same) new e.mem d φ).resolve_right (not_not.2 last)
  exact ⟨(sum fun d => d.e r).trans sums.1, fun hr => (sum fun d => d.t r).trans (sums.2 hr)⟩

omit e in
/-- On a spoiled name the two goals differ by an element of their subgroup. -/
theorem spoiled_goal (e : Enters X c R i n m u true) (last : L.Others (tag true u.view) u.req.prog.preparers i) (cl : Closed c i u)
    (w : h.world u.view.rid ≠ none) (r : G.Rg) (hr : r ∈ X.rings u.req.prog) : ∃ t δ I, δ ∈ I ∧
      L.goal (tag true u.view) (frame X true u.req.prog u.view) (ownOf X h R i n true u) r = some (t + δ, I) ∧
      spoiledGoal X u.req.prog u.view h r = some (t, I) := by
  obtain ⟨⟨t, car, T⟩, w⟩ := Option.ne_none_iff_exists'.1 w
  obtain ⟨a₁, a₂⟩ := last_sums f b k e last cl w r
  cases sn : h.shown u.view.rid with
  | none =>
    refine ⟨h.offset X T true u.req.prog u.view r, _, _, blinded_mem (h := h) (P := u.req.prog) (v := u.view) (t, car) r, ?_,
      by simp only [spoiledGoal, w, sn, Option.map_some, Option.elim]⟩
    rw [Entries.goal_none ((k.shown _).1.trans sn), if_neg (fun q => q.1), a₂ hr, Entries.spanned, a₁]
  | some β =>
    refine ⟨h.offset X T true u.req.prog u.view r + h.blinded u.req.prog u.view (t, car) β r, 0, ⊥, zero_mem _, ?_,
      by simp only [spoiledGoal, w, sn, Option.map_some, Option.elim]⟩
    rw [Entries.goal_some ((k.shown _).1.trans sn), a₂ hr, a₁, blinded_add _ β, add_zero, add_assoc]

end RobustTools.Proof.Batch.Values
