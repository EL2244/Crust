import RobustTools.Proof.BatchToValuesInv
/-! The acts of the layer keep the invariant: those that add nothing, and the spoil. -/
noncomputable section
namespace RobustTools.Proof.Batch.Values
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {c c' : Courses G} {s : Hy E} {h : E.Sim}
  {R : G.Real} {T : Tape G} {a : Aux G} {tb : Tb₁ E} {i : G.H} {n : ℕ} {redraw}

variable (X M) in
/-- The act came out of turn, met a clash, or added nothing. -/
def After (c' : Courses G) (h : E.Sim) (R : G.Real) (y : Hy E) (R' : G.Real) : Prop :=
  y.bad ∨ (Quiet c' h y.sim R R' ∧ (∃ T, Sane X M (R', T)) ∧ y.sim.base.runs = mirrors R')

theorem after_look {h' : E.Sim} {odd : Prop} {b : RS G} (q : ¬ odd → Quiet c' h h' R b.1.1) : After X M c' h R (looked X M s h' odd b) b.1.1 := by
  by_cases o : odd
  · exact .inl (.inr (.inr o))
  by_cases f : Sane X M b.1
  · exact .inr ⟨{ q o with }, ⟨_, f⟩, rfl⟩
  · exact .inl (.inl (.inr f))

theorem mem_done {α : Type} {p : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)} {b r} (hr : r ∈ (lawWith (below X M) (doneH up₁ s p) b).support) :
    ∃ w ∈ (lawWith (below X M) p b).support, r = ((w.1.1, looked X M s w.1.2.1 w.1.2.2 w.2.1), w.2) := by
  rw [law_done, PMF.mem_support_map_iff] at hr
  exact hr.imp fun _ k => ⟨k.1, k.2.symm⟩

theorem Base.rest (b : Base X M c h R) : Quiet c' h h R R :=
  .still b rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => id) (fun _ _ L e => ⟨L, e, .refl _⟩) rfl rfl rfl rfl

section Acts
variable (b : Base X M c s.sim R)
include b

theorem fix_after {k k' r} (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ redraw).fix k k' s) (((R, T), a), tb)).support) :
    After X M c' s.sim R r.1 r.2.1.1.1 := by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨w, hw, rfl⟩ := mem_done hz
  obtain rfl := mem_lawWith_pure.1 hw
  have e := (Turns.mem_fix (Turns.mem_up hx)).1
  refine after_look fun _ => ?_
  dsimp only at e ⊢
  rw [e]
  refine ⟨rfl, fun kn => ?_, ⟨by rw [b.known.1], fun _ => rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, fun _ _ => id, fun _ _ L e => ⟨L, e, .refl _⟩,
    fun _ _ => id, fun _ _ _ => rfl, fun _ _ L e => .inl ⟨L, e, .refl _⟩⟩
  obtain ⟨q, e₁⟩ := Option.isSome_iff_exists.1 kn
  obtain ⟨q', e₂⟩ := Option.isSome_iff_exists.1 (b.known.2 kn)
  simp only [e₁, e₂, Option.getD_some, and_self]

theorem draw_after {r} (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ redraw).draw i s) (((R, T), a), tb)).support) :
    After X M c' s.sim R r.1.2 r.2.1.1.1 := by
  obtain ⟨w, hw, rfl⟩ := mem_done hr
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hw
  have e := Turns.mem_draw (Turns.mem_up hx)
  exact after_look fun _ => .still b rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => id) (fun _ _ L e => ⟨L, e, .refl _⟩) e.2.1 e.2.2.1
    (draw_store (Turns.mem_up hx)) e.1

theorem start_after {x priv r} (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ redraw).start i x priv s) (((R, T), a), tb)).support) :
    match r.1.1 with
    | none => After X M c s.sim R r.1.2 r.2.1.1.1
    | some (n, _, rid) => c i n = none ∧ r.2.1.1.1.runs i n ≠ .unused ∧
        ∀ u : Course G, u.view.rid = rid → After X M (put c i n (some u)) s.sim R r.1.2 r.2.1.1.1 := by
  obtain ⟨w, hw, rfl⟩ := mem_done hr
  obtain ⟨⟨o, z⟩, hx, rfl⟩ := mem_lawWith_map.1 hw
  have e := (Turns.mem_start (Turns.mem_up hx)).2.2
  rcases o with _ | ⟨n, q, rid⟩
  · exact after_look fun _ => by rw [show z.1.1.1 = R from e]; exact b.rest
  obtain ⟨rfl, -, -, salt, L, -, v, las, e⟩ := e
  obtain ⟨T', f⟩ := b.firm
  have un : R.runs i (R.count i) = .unused := Turns.sane_unused f salt
  dsimp only at e ⊢
  refine ⟨by_contra fun k => b.used _ _ k un, by rw [e]; simp only [Plain.put_self]; nofun, fun u hu => after_look fun _ => ?_⟩
  rw [e]
  refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, b.known, rfl, ⟨rfl, rfl, rfl⟩, fun _ _ => id, fun _ _ L e => ⟨L, e, .refl _⟩, fun j k used => ?_,
    fun j k hn => Plain.put_ne _ _ ?_, fun j k L' e' => ?_⟩
  · show put R.runs i _ _ j k ≠ _
    rwa [Plain.put_ne _ _ (by rintro ⟨rfl, rfl⟩; exact used un)]
  · rintro ⟨rfl, rfl⟩
    obtain ⟨L', e'⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨u', a', -⟩ := b.runs _ _ _ e'
    exact b.used _ _ (by rw [a']; nofun) un
  · by_cases q : j = i ∧ k = R.count i
    · obtain ⟨rfl, rfl⟩ := q
      simp only [Plain.put_self, living, Option.some.injEq] at e'
      subst e'
      exact .inr ⟨un, by rw [las, b.store]; rfl, u, Plain.put_self .., by rw [hu, v]⟩
    · exact .inl ⟨L', (congrArg living (Plain.put_ne _ _ q)).symm.trans e', .refl _⟩

omit b in
theorem mirror_eq {r : G.Run} {k : G.Copy} : (mirror r = .joining k → ∃ L, r = .joining L ∧ k = copy L) ∧
    (mirror r = .live k → ∃ L, r = .live L ∧ k = copy L) := by
  cases r <;> simp [mirror, eq_comm]

theorem go_after {r} (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ redraw).go i n s) (((R, T), a), tb)).support) :
    After X M c' s.sim R r.1.2 r.2.1.1.1 := by
  obtain ⟨w, hw, rfl⟩ := mem_done hr
  refine after_look fun o => ?_
  split at hw
  · rename_i L _ e
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hw
    have k := put_runs e (ToIdeal.leaves_via (speaks_stays _) _ _ _ _ hx)
    rw [show x.2.1.1.1 = R from (Turns.mem_hashes _ hx).1]
    exact .still b rfl rfl ⟨rfl, rfl, rfl⟩ k.1 k.2 rfl rfl rfl rfl
  · rename_i k e₀ e
    split_ifs at hw
    · obtain rfl := mem_lawWith_pure.1 hw
      exact absurd trivial o
    obtain ⟨L, e₁, rfl⟩ := mirror_eq.1 (b.copies ▸ e :)
    obtain ⟨x, hx, hw⟩ := mem_lawWith_seq.1 hw
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hw
    obtain ⟨q, l, q'⟩ := mem_keep hz
    dsimp only
    rw [q, q']
    exact .edits b (congrArg living e₁) (enter_edits e₁ (Turns.mem_up hx)) e₀ rfl rfl ⟨rfl, rfl, rfl⟩ rfl
  · obtain rfl := mem_lawWith_pure.1 hw
    exact absurd trivial o

theorem reply_after {e r u} (hu : c i n = some u) (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ redraw).reply i n e s) (((R, T), a), tb)).support) :
    After X M c' s.sim R r.1.2 r.2.1.1.1 ∧ ∀ v q, r.1.1 = some (v, q) → v.rid = u.view.rid := by
  obtain ⟨w, hw, rfl⟩ := mem_done hr
  split at hw
  · rename_i L _ e
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hw
    have g := ToIdeal.leaves_via (hears_stays _ _) _ _ _ _ hx
    have k := put_runs e g.1
    obtain ⟨u', a', q, -⟩ := b.runs _ _ _ e
    obtain rfl := Option.some.inj (hu.symm.trans a')
    refine ⟨after_look fun _ => ?_, fun v o z => (g.2 v o z).trans q.symm⟩
    rw [show x.2.1.1.1 = R from (Turns.mem_hashes _ hx).1]
    exact .still b rfl rfl ⟨rfl, rfl, rfl⟩ k.1 k.2 rfl rfl rfl rfl
  · rename_i k e₀ e
    split_ifs at hw
    · obtain rfl := mem_lawWith_pure.1 hw
      exact ⟨after_look fun o => absurd trivial o, nofun⟩
    obtain ⟨L, e₁, rfl⟩ := mirror_eq.2 (b.copies ▸ e :)
    obtain ⟨x, hx, hw⟩ := mem_lawWith_seq.1 hw
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hw
    obtain ⟨q, l, q'⟩ := mem_keep hz
    have g := hear_edits e₁ (Turns.mem_up hx)
    obtain ⟨u', a', p⟩ := b.course _ _ _ (congrArg living e₁)
    obtain rfl := Option.some.inj (hu.symm.trans a')
    refine ⟨after_look fun _ => ?_, fun v o z => (g.2 v o z).trans p.symm⟩
    dsimp only
    rw [q, q']
    exact .edits b (congrArg living e₁) g.1 e₀ rfl rfl ⟨rfl, rfl, rfl⟩ rfl
  · obtain rfl := mem_lawWith_pure.1 hw
    exact ⟨after_look fun o => absurd trivial o, nofun⟩

theorem finish_after {r} (hr : r ∈ (lawWith (below X M) ((hyb X M up₁ redraw).finish i n s) (((R, T), a), tb)).support) :
    After X M c' s.sim R r.1 r.2.1.1.1 := by
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨w, hw, rfl⟩ := mem_done hz
  refine after_look fun o => ?_
  split at hw
  · rename_i k e
    split_ifs at hw with q
    · obtain ⟨L, e₁, rfl⟩ := mirror_eq.2 (b.copies ▸ e :)
      obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hw
      refine .edits b (congrArg living e₁) (finish_edits e₁ (Turns.mem_up hx)) (by_contra fun hn => ?_) rfl rfl ⟨rfl, rfl, rfl⟩ rfl
      obtain ⟨L', e'⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨u, a₁, p, k⟩ := b.runs _ _ _ e'
      obtain ⟨u', a₂, p'⟩ := b.course _ _ _ (congrArg living e₁)
      obtain rfl := Option.some.inj (a₁.symm.trans a₂)
      exact k (by rw [← p, p']; exact q.1)
    · obtain rfl := mem_lawWith_pure.1 hw
      exact absurd trivial o
  · obtain rfl := mem_lawWith_pure.1 hw
    exact absurd trivial o
end Acts

/-! ## The spoil -/

/-- The state after a spoil on the true streams. -/
def spoilt (P : G.Program) (rid : G.Dg) (h : E.Sim) (R : G.Real) : E.Sim := { h with
  world := update h.world rid (some (R.table P, carOf R P rid, trackOf R P rid))
  runs := fun j n => h.runs j n <|> (copied (h.base.runs j n)).bind fun k => if k.view.rid = rid then
    ((runOn R rid j).map (·.priv)).map (rebuilt (trackOf R P rid) (carOf R P rid) j k) else none }

theorem mem_spoils {y : G.Request} {rid r} (all : AllIn (mirrors R) y.prog rid)
    (hr : r ∈ (lawWith (below X M) (spoilsH X M up₁ (truly peek₁) y rid (trackOf R y.prog rid) h) (((R, T), a), tb)).support) :
    r.1.2 ∨ (r.2.1.1 = (R, T) ∧ r.1 = (if h.world rid ≠ none then h else spoilt y.prog rid h R, False)) := by
  unfold spoilsH at hr
  split_ifs at hr ⊢
  · obtain rfl := mem_lawWith_pure.1 hr
    exact .inr ⟨rfl, rfl⟩
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  rw [law_up] at hx
  by_cases free : ¬ a.spoiled rid
  swap
  · simp only [plusReal, if_neg (fun z : ¬ a.spoiled rid ∧ _ => free z.1), PMF.pure_map, PMF.mem_support_pure_iff] at hx
    subst hx
    obtain rfl := mem_lawWith_pure.1 hr
    exact .inl trivial
  simp only [plusReal, if_pos (And.intro free all), PMF.pure_map, PMF.mem_support_pure_iff] at hx
  subst hx
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hx
  rw [law_peek, PMF.mem_support_pure_iff] at hz
  subst hz
  obtain rfl := mem_lawWith_pure.1 hr
  exact .inr ⟨rfl, rfl⟩

section Spoil
variable (f : Fine E X M) (b : Base X M c h R) {P : G.Program} {rid : G.Dg} (all : AllIn (mirrors R) P rid)
include f b all
theorem spoilt_runs {j k L} (e₀ : h.runs j k = none) (e : living (R.runs j k) = some L) :
    (spoilt P rid h R).runs j k = if L.view.rid = rid then some L else none := by
  obtain ⟨T, sane⟩ := b.firm
  have : copied (h.base.runs j k) = some (copy L) := by rw [b.copies]; exact copied_mirror.2 ⟨L, e, rfl⟩
  show (h.runs j k <|> (copied (h.base.runs j k)).bind _) = _
  rw [e₀, this]
  show (if L.view.rid = rid then _ else none) = _
  split_ifs with q
  · have one : runOn R rid j = some L := q ▸ sane.runOn f.profile e
    have two := Sane.rebuilt (s := (R, T)) f.ok f.profile sane all e q (b.las _ _ _ e)
    dsimp only at two
    rw [one, Option.map_some, Option.map_some, two]
  · rfl
omit f all in
theorem spoilt_none {j k} (e₀ : h.runs j k = none) (e : living (R.runs j k) = none) : (spoilt P rid h R).runs j k = none := by
  have : copied (h.base.runs j k) = none := by
    rw [b.copies]
    refine Option.eq_none_iff_forall_ne_some.2 fun k q => ?_
    obtain ⟨L, q, -⟩ := copied_mirror.1 q
    rw [e] at q; cases q
  show (h.runs j k <|> (copied (h.base.runs j k)).bind _) = _
  rw [e₀, this]; rfl
omit f b all in
theorem spoilt_some {j k L} (e₀ : h.runs j k = some L) : (spoilt P rid h R).runs j k = some L := by
  show (h.runs j k <|> _) = _
  rw [e₀]; rfl

theorem Base.spoil (w : h.world rid = none) : Base X M c (spoilt P rid h R) R := by
  obtain ⟨T, sane⟩ := b.firm
  have up (g) (k : h.world g ≠ none) : (spoilt P rid h R).world g = h.world g := by
    simp only [spoilt]; exact update_of_ne (by rintro rfl; exact k w) _ _
  refine { b with runs := fun j k L e => ?_, world := fun g t car T' e => ?_, shown := fun g k => up g (b.shown g k) ▸ b.shown g k }
  · cases e₀ : h.runs j k with
    | some L₀ =>
      obtain rfl := Option.some.inj (e.symm.trans (spoilt_some e₀))
      obtain ⟨u, a, r, k⟩ := b.runs _ _ _ e₀
      exact ⟨u, a, r, up _ k ▸ k⟩
    | none =>
      cases e₁ : living (R.runs j k) with
      | none => rw [spoilt_none b e₀ e₁] at e; cases e
      | some L₁ =>
        rw [spoilt_runs f b all e₀ e₁] at e
        split_ifs at e with q
        cases e
        obtain ⟨u, a, r⟩ := b.course _ _ _ e₁
        exact ⟨u, a, r, by rw [q]; simp [spoilt]⟩
  · by_cases q : g = rid
    · subst q
      simp only [spoilt, update_self, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨j, hj⟩ := all.1
      obtain ⟨_, _, e, -⟩ := AllIn.run (s := (R, T)) all hj
      obtain ⟨_, -, -, -, -, -, kn⟩ := sane.run e
      refine ⟨P, all.1, rfl, kn, (sane.behind f.ok f.profile all).1, rfl, fun l hl => ?_⟩
      obtain ⟨n, L, e, p, q⟩ := AllIn.run (s := (R, T)) all hl
      obtain ⟨u, a, r⟩ := b.course _ _ _ e
      have e₀ : h.runs l n = none := by_contra fun hn => by
        obtain ⟨L', e'⟩ := Option.ne_none_iff_exists'.1 hn
        obtain ⟨u', a', r', k⟩ := b.runs _ _ _ e'
        obtain rfl := Option.some.inj (a.symm.trans a')
        exact k (by rw [← r', r, q]; exact w)
      refine ⟨n, u, L, L, L.priv, a, r.trans q, by rw [spoilt_runs f b all e₀ e, if_pos q], e, p, q, ?_⟩
      have two := Sane.rebuilt (s := (R, T)) f.ok f.profile sane all e q (b.las _ _ _ e)
      dsimp only at two
      rw [two]
      exact .refl _
    · obtain ⟨P', k⟩ := b.world g t car T' (by simpa only [spoilt, update_of_ne q] using e)
      refine ⟨P', { k with all := fun l hl => ?_ }⟩
      obtain ⟨n, u, Lr, Lv, x, a, r, e₁, k'⟩ := k.all l hl
      exact ⟨n, u, Lr, Lv, x, a, r, spoilt_some e₁, k'⟩

theorem Kept.spoil {seat L} (k : Kept X c h R seat L) : Kept X c (spoilt P rid h R) R seat L := by
  refine k.carry (.refl _ _) (fun kn => ⟨kn, rfl, fun _ => rfl⟩) (fun j n L' _ e => ⟨L', ?_, fun _ => rfl⟩) ⟨rfl, rfl⟩ fun _ _ => rfl
  unfold cur at e ⊢
  cases e₀ : h.runs j n with
  | some L₀ => rwa [spoilt_some e₀] at e
  | none =>
    cases e₁ : living (R.runs j n) with
    | none => rw [spoilt_none b e₀ e₁, e₁] at e; cases e
    | some L₁ =>
      rw [spoilt_runs f b all e₀ e₁, e₁] at e
      split_ifs at e <;> exact e
end Spoil

end RobustTools.Proof.Batch.Values
