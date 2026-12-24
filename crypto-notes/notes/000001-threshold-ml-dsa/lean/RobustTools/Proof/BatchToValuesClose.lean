import RobustTools.Proof.BatchToValuesEntry
/-! The act that names the goal of an entry, and the first part of an opening. -/
noncomputable section
namespace RobustTools.Proof.Batch.Values
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {c c₀ : Courses G} {h : E.Sim} {s : Hy E}
  {R : G.Real} {T : Tape G} {a : Aux G} {tb : Tb₁ E} {i : G.H} {n : ℕ} {L : E.tallies.Log} {m : E.commits.State} {u : Course G} {check : Bool}

variable (X c L m i n u check) in
/-- The entry from the log has the distribution of the entry from the goal `y`, and the log with this entry keeps the invariant. -/
structure Agrees (h : E.Sim) (R : G.Real) (y : E.commits.Goal) : Prop where
  law : let κ := tag check u.view
    let a := frame (E := E) X check u.req.prog u.view
    (unif E.tallies.Entry).map ((L.goal κ a (ownOf X h R i n check u)).entry a.rings (L.Others κ a.P i) (L.total κ (·.2))) =
      (unif E.tallies.Entry).map (y.entry a.rings (m.Others κ a.P i) (m.total κ a.P i))
  keeps : ∀ x : E.commits.Seat, x.frame = frame X check u.req.prog u.view →
    Kept X c h R (m.put (tag check u.view) i x).seat
      (Entries.note L (tag check u.view) i (frame X check u.req.prog u.view) (ownOf X h R i n check u) x.m)

theorem Base.look (b : Base X M c h R) (odd : Prop) : Base X M c (looked X M s h odd ((R, T), a)).sim R :=
  { b with copies := rfl, world := fun g t car T e => (b.world g t car T e).imp fun _ k => { k with } }
theorem Kept.look {seat} (k : Kept X c h R seat L) (odd : Prop) : Kept X c (looked X M s h odd ((R, T), a)).sim R seat L := { k with }
theorem Agrees.look {y} (k : Agrees X c i n L m u check h R y) (odd : Prop) :
    Agrees X c i n L m u check (looked X M s h odd ((R, T), a)).sim R y := ⟨k.law, fun x e => (k.keeps x e).look odd⟩

theorem agrees (f : Fine E X M) (b : Base X M c h R) (k : Kept X c h R m.seat L) (e : Enters X c R i n m u check) {y : E.commits.Goal}
    (once : check = true → L.Others (tag check u.view) u.req.prog.preparers i → h.shown u.view.rid = none →
      (∀ κ r, ¬ L.Done κ (u.view.rid, true) r) ∧ ∃ ok, h.verdict u.view.rid = some (u.view, ok))
    (near : L.Others (tag check u.view) u.req.prog.preparers i → ∀ r ∈ (frame (E := E) X check u.req.prog u.view).rings, ∃ t δ I, δ ∈ I ∧
      L.goal (tag check u.view) (frame X check u.req.prog u.view) (ownOf X h R i n check u) r = some (t + δ, I) ∧ y r = some (t, I)) :
    Agrees X c i n L m u check h R y := by
  refine ⟨?_, k.note f b e once⟩
  dsimp only
  rw [k.total (fun _ _ => k.alike e.one) (k.none_iff.2 e.free.2.1), ← propext k.others]
  by_cases last : L.Others (tag check u.view) (frame (E := E) X check u.req.prog u.view).P i
  · rw [eq_true last]
    exact entry_shift _ _ _ _ (near last)
  · rw [eq_false last]
    refine congrArg (PMF.map · _) (funext fun d => funext fun r => ?_)
    simp only [Committing.Goal.entry, if_false]

theorem cur_spoilt (f : Fine E X M) (b : Base X M c h R) {P rid} (all : AllIn (mirrors R) P rid) (j k) :
    cur (spoilt P rid h R) R j k = cur h R j k := by
  unfold cur
  cases e₀ : h.runs j k with
  | some L₀ => rw [spoilt_some e₀]
  | none =>
    cases e₁ : living (R.runs j k) with
    | none => rw [spoilt_none b e₀ e₁]
    | some L₁ => rw [spoilt_runs f b all e₀ e₁]; split_ifs <;> rfl

theorem law_track (P rid) : lawWith (below X M) (up₁ (.track P rid)) (((R, T), a), tb) =
    .pure (if AllIn (mirrors R) P rid then some (trackOf R P rid) else none, (((R, T), a), tb)) := (law_up _).trans (PMF.pure_map _ _)

theorem closes_step (f : Fine E X M) (b : Base X M c h R) (k : Kept X c h R m.seat L) (e : Enters X c R i n m u true)
    (last : L.Others (tag true u.view) u.req.prog.preparers i) (cl : Closed c i u) {r}
    (hr : r ∈ (lawWith (below X M) (closesH X M up₁ (truly peek₁) i u h) (((R, T), a), tb)).support) :
    r.1.2.2 ∨ (r.2.1.1 = (R, T) ∧ Base X M c r.1.2.1 R ∧ Kept X c r.1.2.1 R m.seat L ∧ Agrees X c i n L m u true r.1.2.1 R r.1.1) := by
  unfold closesH at hr
  dsimp only at hr
  split_ifs at hr with w
  · obtain rfl := mem_lawWith_pure.1 hr
    exact or_iff_not_imp_left.2 fun sn => ⟨rfl, b, k, agrees f b k e (fun _ _ q => absurd q sn) fun _ => spoiled_goal f b k e last cl w⟩
  rw [lawWith_seq, law_track, PMF.pure_bind] at hr
  by_cases all : AllIn (mirrors R) u.req.prog u.view.rid
  swap
  · rw [if_neg all] at hr
    obtain rfl := mem_lawWith_pure.1 hr
    exact .inl trivial
  rw [if_pos all] at hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  rw [law_up] at hx
  simp only [plusReal, PMF.pure_map, PMF.mem_support_pure_iff] at hx
  obtain ⟨ok, a', rfl, zero⟩ : ∃ (ok : Prop) (a' : Aux G), x = (ok, ((R, T), a'), tb) ∧ (ok → ∀ r ∈ X.rings u.req.prog,
      testedOn (E := E) u.req.prog u.view (R.table u.req.prog, carOf R u.req.prog u.view.rid) r = 0) :=
    ⟨_, _, hx, fun q r hr => funext fun t => q.2.2.2.2.2 r hr t⟩
  by_cases vd : h.verdict u.view.rid = none
  swap
  · left
    dsimp only at hr
    split_ifs at hr
    · obtain rfl := mem_lawWith_pure.1 hr
      exact .inl vd
    · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr
      exact .inl (.inl vd)
  have w := not_not.1 w
  have sn : h.shown u.view.rid = none := by_contra fun q => b.shown _ q w
  have undone (κ r) : ¬ L.Done κ (u.view.rid, true) r := fun dn => by
    obtain ⟨_, _, q, -⟩ := k.done κ _ r dn sn
    rw [vd] at q; cases q
  let h' : E.Sim := { h with verdict := update h.verdict u.view.rid (some (u.view, ok)) }
  have b' : Base X M c h' R := { b with
    world := fun g t car T e => (b.world g t car T e).imp fun _ k => { k with }
    verdict := fun g v o q => by
      by_cases p : g = u.view.rid
      · subst p
        simp only [h', update_self, Option.some.injEq, Prod.mk.injEq] at q
        refine ⟨by rw [← q.1], u.req, ⟨i, e.mem⟩, fun l hl => ?_⟩
        by_cases p : l = i
        · exact ⟨n, u, p ▸ e.course, q.1, rfl, e.shut rfl⟩
        obtain ⟨n₀, u₀, c₁, c₂, c₃, c₄⟩ := cl l (mem_erase.2 ⟨p, hl⟩)
        obtain ⟨z, mz⟩ := Option.ne_none_iff_exists'.1 (others_iff.1 last l (mem_erase.2 ⟨p, hl⟩))
        rcases (k.own _ l z.1 z.2.1 z.2.2 mz).2.2.2 with ⟨_, _, _, t, -⟩ | ⟨n₁, u₁, a₁, sh, a₂, -⟩
        · exact absurd t tag_ne
        obtain rfl := c₄ _ _ a₁ (tag_rid a₂).symm
        obtain rfl := Option.some.inj (a₁.symm.trans c₁)
        exact ⟨_, _, a₁, c₃.trans q.1, c₂, sh⟩
      · exact b.verdict g v o (by simpa only [h', update_of_ne p] using q) }
  have k' : Kept X c h' R m.seat L := { k with
    done := fun κ g r dn q => by
      have p : g ≠ u.view.rid := by rintro rfl; exact undone κ r dn
      simpa only [h', update_of_ne p] using k.done κ g r dn q }
  have b'' := b'.spoil f all w
  have k'' := k'.spoil f b' all
  have w'' : (spoilt u.req.prog u.view.rid h' R).world u.view.rid = some (R.table u.req.prog, carOf R u.req.prog u.view.rid,
      trackOf R u.req.prog u.view.rid) := by simp only [spoilt, update_self]
  dsimp only at hr
  split_ifs at hr with o
  · obtain rfl := mem_lawWith_pure.1 hr
    refine .inr ⟨rfl, b', k', agrees f b' k' e (fun _ _ _ => ⟨undone, ok, by simp only [h', update_self]⟩) fun _ r hr => ⟨_, 0, ⊥, zero_mem _, ?_, rfl⟩⟩
    have own : ownOf X (spoilt u.req.prog u.view.rid h' R) R i n true u = ownOf X h' R i n true u := by
      obtain ⟨Lc, lc⟩ := e.cur h'
      rw [ownOf_some lc, ownOf_some ((cur_spoilt f b' all i n).trans lc)]
      rfl
    obtain ⟨a₁, a₂⟩ := last_sums f b'' k'' e last cl w'' r
    rw [own, zero o r hr] at a₁
    rw [own] at a₂
    rw [Entries.goal_none ((k.shown _).1.trans sn), if_neg (fun q => q.1), Tallies.spanned_eq_bot.2 a₁, a₂ hr]
    simp only [Sim.blinded, zero o r hr, Pi.zero_apply, mul_zero, sum_const_zero]
    rfl
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    obtain q | ⟨q, q'⟩ := mem_spoils all hz
    · exact .inl (.inr q)
    rw [if_neg (not_not.2 w)] at q'
    simp only [q']
    exact .inr ⟨q, b'', k'', agrees f b'' k'' e (fun _ _ _ => ⟨undone, ok, by simp only [spoilt, h', update_self]⟩) fun _ =>
      spoiled_goal f b'' k'' e last cl (by rw [w'']; nofun)⟩

theorem goal_step (f : Fine E X M) (b : Base X M c s.sim R) (k : Kept X c s.sim R m.seat L) (course : c i n = some u)
    (shut : check = true → Shut u.phase) (free : m.Open (tag check u.view) i (frame X check u.req.prog u.view))
    (near : ∀ l, l ≠ i → c l = c₀ l) {r}
    (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ (truly peek₁)).goal c₀ (m.Others (tag check u.view) (frame (E := E) X check u.req.prog u.view).P i)
      (m.Split (tag check u.view) (frame X check u.req.prog u.view)) i n check u s) (((R, T), a), tb)).support) :
    r.1.2.bad ∨ (r.2.1.1.1 = R ∧ Base X M c r.1.2.sim R ∧ Agrees X c i n L m u check r.1.2.sim R r.1.1) := by
  obtain ⟨w, hw, rfl⟩ := mem_done hr
  obtain ⟨⟨⟨y, h', o⟩, ⟨⟨R', T'⟩, a'⟩, tb'⟩, hx, rfl⟩ := mem_lawWith_map.1 hw
  refine or_iff_not_imp_left.2 fun good => ?_
  have odd := fun q => good (.inr (.inr q))
  simp only [not_or, not_not, imp_false] at odd
  obtain ⟨o₁, o₂, o₃, o₄⟩ := odd
  have e : Enters X c R i n m u check := ⟨course, shut, free, o₂, b.behind o₃⟩
  split_ifs at hx with q
  · obtain ⟨rfl, last⟩ := q
    have cl : Closed c i u := fun l hl => by
      rw [near l (ne_of_mem_erase hl)]
      exact (not_not.1 fun q => o₄ ⟨rfl, last, q⟩) l hl
    obtain ⟨q, b', -, g⟩ := (closes_step f b k e (k.others.2 last) cl hx).resolve_left o₁
    cases q
    exact ⟨rfl, b'.look _, g.look _⟩
  · cases mem_lawWith_pure.1 hx
    refine ⟨rfl, b.look _, (agrees f b k e (fun p l => absurd ⟨p, k.others.1 l⟩ q) fun l r _ => ?_).look _⟩
    cases check with
    | true => exact absurd ⟨rfl, k.others.1 l⟩ q
    | false => exact ⟨_, 0, ⊥, zero_mem _, join_goal k e l r, rfl⟩

theorem opens_step (f : Fine E X M) (b : Base X M c h R) (k : Kept X c h R m.seat L) {r}
    (hr : r ∈ (lawWith (below X M) (opensH X M up₁ (truly peek₁) u h) (((R, T), a), tb)).support) :
    r.1.2 ∨ (r.2.1.1 = (R, T) ∧ Base X M c r.1.1 R ∧ Kept X c r.1.1 R m.seat L ∧ r.1.1.world u.view.rid ≠ none) := by
  rw [opensH, lawWith_seq, law_track, PMF.pure_bind] at hr
  split_ifs at hr with all
  · obtain q | ⟨q, q'⟩ := mem_spoils all hr
    · exact .inl q
    rw [q']
    split_ifs with w
    · exact .inr ⟨q, b, k, w⟩
    · exact .inr ⟨q, b.spoil f all (not_not.1 w), k.spoil f b all, by simp [spoilt]⟩
  · obtain rfl := mem_lawWith_pure.1 hr
    exact or_iff_not_imp_left.2 fun w => ⟨rfl, b, k, w⟩

end RobustTools.Proof.Batch.Values
