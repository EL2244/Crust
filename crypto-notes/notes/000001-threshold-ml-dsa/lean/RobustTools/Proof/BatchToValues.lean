import RobustTools.Proof.BatchToValuesStep
import RobustTools.Proof.BatchToValuesSource
/-! From true entries to goals on values. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra Engine
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {τ : Type}

namespace Values
variable {m : E.Mem} {y : Hy E} {b : RS G × Tb₁ E}

theorem keeps_right : Engine.Keeps Hy.bad (right E X M) :=
  have k := keeps_hyb (E := E) (X := X) (M := M) (truly peek₁)
  ⟨k.fix, k.draw, k.start, k.go, k.reply, fun m i n c u x h => leaves_map (k.entry m i n c u x h) fun _ => id, k.finish, k.shows⟩

theorem seats_reveal (s : E.commits.State) (κ i ρ) : Seats s (s.reveal κ i ρ).2 := by
  unfold Committing.State.reveal
  split
  · rename_i x e
    split_ifs
    exacts [.put e rfl rfl, fun _ _ => rfl]
  · exact fun _ _ => rfl
theorem seats_give (s : E.commits.State) (κ i) : Seats s (s.give κ i).2 := by
  unfold Committing.State.give
  split
  · rename_i x e
    split_ifs
    exacts [.put e rfl rfl, fun _ _ => rfl]
  · exact fun _ _ => rfl
theorem seats_test (s : E.commits.State) (κ i l) : Leaves (fun o => Seats s o.2) (s.test κ False i l) := by
  unfold Committing.State.test
  split
  · rename_i x e
    split
    · exact leaves_ite (leaves_any _ fun _ => .put e rfl rfl) fun _ _ => rfl
    · exact fun _ _ => rfl
  · exact fun _ _ => rfl

theorem cmp_list {L : E.tallies.Log} (g : Good X M m y L b) (i n l) :
    Cmp X M (Good X M) (Extra.front X (fun z => up₁ (.hash z)) hash₁ (left X M Tallying.ideal) False (.inr (.list i n l)) (m, y, L))
      (Extra.front X (fun z => up₁ (.hash z)) hash₁ (right E X M) False (.inr (.list i n l)) (m, y)) b := by
  simp only [Extra.front]
  cases e : m.runs i n with
  | none => exact .pure (.inr g)
  | some u =>
    simp only [Option.elim]
    refine .ite (fun ph => .seq _ fun r hr => ?_) fun _ => .pure (.inr g)
    have still : r.2.1 = b.1 := Turns.mem_aside _ _ (fun z => Turns.mem_hash₁ _) hr
    have seats : Seats m.tally r.1.2 := ToIdeal.leaves_via (seats_test _ _ _ _) _ _ _ r hr
    have g₁ : Good X M { m with tally := r.1.2 } y L r.2 := g.move (by rw [still]) (.refl _ _) seats
    refine .ite (fun _ => .pure (.inr g₁)) fun _ => .ite (fun _ => .pure (.inr (g₁.move rfl (phase_moves e (fun _ => ?_) _) fun _ _ => rfl)))
      fun _ => .ite (fun _ => ?_) fun cl => .seq _ fun z hz => ?_
    · split_ifs <;> exact ⟨nofun, nofun⟩
    · rw [← bind_pure_comp, ← bind_pure_comp]
      refine .seq _ fun z hz => .pure (.inr ?_)
      obtain ⟨p₁, p₂, p₃⟩ := mem_latches hz
      exact g₁.move (by rw [p₁]) (by simp only [Mem.put, p₂]; exact phase_moves (p := .locked) e (fun _ => ⟨nofun, nofun⟩) _) fun _ _ => by
        simp only [Mem.put, p₃]
    · obtain ⟨p₁, p₂, p₃⟩ := mem_latches hz
      rw [show (left X M Tallying.ideal).go i n (y, L) = (fun r => (r.1, r.2, L)) <$> (right E X M).go i n y from rfl, bind_map_left]
      obtain ⟨o, ⟨⟨R', T'⟩, a'⟩, tb'⟩ := z
      have g₂ : Good X M o.2 y L (((R', T'), a'), tb') := g₁.move (congrArg (·.1.1) p₁) (p₂ ▸ .refl _ _) fun _ _ => by rw [p₃]
      refine .seq _ fun w hw => .pure (g₂.after (go_after (redraw := truly peek₁) g₂.1 hw) (.put (u := u) (u' := { u with phase := .live, rounds := 1 })
        (by rw [p₂]; exact e) rfl rfl (fun s => ?_) _) fun _ _ => rfl)
      exact absurd (ph.resolve_right cl) s.1

theorem cmp_front (f : Fine E X M) {L : E.tallies.Log} (g : Good X M m y L b) (c : E.Call) :
    Cmp X M (Good X M) (Extra.front X (fun z => up₁ (.hash z)) hash₁ (left X M Tallying.ideal) False c (m, y, L))
      (Extra.front X (fun z => up₁ (.hash z)) hash₁ (right E X M) False c (m, y)) b := by
  have no : Cmp X M (Good X M) (pure (Answer.refused (E := E), m, y, L)) (pure (.refused, m, y)) b := .pure (.inr g)
  have run (i n) {k : Course G → Prog (Ask₁ E) (Ans₁ E) (E.Answer × E.Mem × Hy E × E.tallies.Log)} {k'}
      (h : ∀ u, m.runs i n = some u → Cmp X M (Good X M) (k u) (k' u) b) :
      Cmp X M (Good X M) ((m.runs i n).elim (pure (.refused, m, y, L)) k) ((m.runs i n).elim (pure (.refused, m, y)) k') b := by
    cases e : m.runs i n with
    | none => exact no
    | some u => exact h u e
  have same : Seats m.tally m.tally := fun _ _ => rfl
  obtain ⟨⟨⟨R, T⟩, a⟩, tb⟩ := b
  rcases c with (z | z) | c
  · refine .map (f := fun r => (r, m, y)) (L := fun _ => L) _ fun r hr => .inr (g.move ?_ (.refl _ _) same)
    exact (Turns.mem_hashes (call z) (by rwa [via_call])).1
  · exact .map (f := fun r => (r, m, y)) (L := fun _ => L) _ fun r hr => .inr (g.move (by rw [Turns.mem_hash₁ _ _ r hr]) (.refl _ _) same)
  cases c with
  | fix k k' =>
    simp only [Extra.front, left, right, mute, sourced, GoalCore.core, Functor.map_map]
    exact .map (f := fun r : Hy E => (Answer.done, m, r)) (L := fun _ => L) ((hyb X M up₁ (truly peek₁)).fix k k' y) fun r hr => g.after (fix_after (redraw := truly peek₁) g.1 hr) (.refl _ _) same
  | draw i =>
    simp only [Extra.front, left, right, mute, sourced, GoalCore.core, Functor.map_map]
    exact .map (f := fun r : Option G.Dg × Hy E => (Answer.salt r.1, m, r.2)) (L := fun _ => L) ((hyb X M up₁ (truly peek₁)).draw i y) fun r hr => g.after (draw_after (redraw := truly peek₁) g.1 hr) (.refl _ _) same
  | result i n =>
    refine .map (f := fun r => (Answer.result r, m, y)) (L := fun _ => L) (up₁ (.result i n)) fun r hr => .inr (g.move ?_ (.refl _ _) same)
    rw [law_up] at hr
    simp only [plusReal, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    rw [hr]
  | start i x priv =>
    simp only [Extra.front]
    rw [show (left X M Tallying.ideal).start i x priv (y, L) = (fun r => (r.1, r.2, L)) <$> (right E X M).start i x priv y from rfl,
      bind_map_left]
    refine .seq _ ?_
    rintro ⟨⟨_ | ⟨n, q, rid⟩, y'⟩, b'⟩ hr
    · exact .pure (g.after (start_after (redraw := truly peek₁) g.1 hr) (.refl _ _) same)
    obtain ⟨new, used, af⟩ := start_after (redraw := truly peek₁) g.1 hr
    refine Cmp.answer ?_ _
    rcases g.after (m' := m.put i n _) (af ⟨q, ⟨rid, []⟩, .joining, 0, fun _ => rid⟩ rfl) (.fresh new used) same with bad | g'
    · exact .bad (keeps_commits keeps_right _ _ _ _ _ bad)
    · exact cmp_commits f g' nofun
  | root i n ρ => exact run i n fun u e => .ite (fun _ => .pure (.inr (g.move rfl (.refl _ _) (seats_reveal _ _ _ _)))) fun _ => no
  | entry i n => exact run i n fun u e => .ite (fun _ => .pure (.inr (g.move rfl (.refl _ _) (seats_give _ _ _)))) fun _ => no
  | pads i n r => exact run i n fun u e => .ite (fun _ => .pure (.inr g)) fun _ => no
  | list i n l => exact cmp_list g i n l
  | reply i n s =>
    refine run i n fun u e => .ite (fun ph => .ite (fun _ => .pure (.inr (g.move rfl (phase_moves (p := .failed) e (fun _ => ⟨nofun, nofun⟩) _) same)))
      fun _ => ?_) fun _ => no
    rw [show (left X M Tallying.ideal).reply i n s (y, L) = (fun r => (r.1, r.2, L)) <$> (right E X M).reply i n s y from rfl, bind_map_left]
    refine .seq _ ?_
    rintro ⟨⟨_ | ⟨v, _ | q⟩, y'⟩, b'⟩ hr
    · exact .pure (g.after (reply_after (redraw := truly peek₁) g.1 e hr).1 (phase_moves (p := .failed) e (fun _ => ⟨nofun, nofun⟩) _) same)
    · refine Cmp.answer ?_ _
      rcases g.after (m' := m.put i n _) (reply_after (redraw := truly peek₁) g.1 e hr).1 (.put e (u' := { u with view := v, phase := .closing, notes := _ }) rfl
        ((reply_after (redraw := truly peek₁) (c' := m.runs) g.1 e hr).2 v _ rfl) (fun s => absurd ph s.2) _) same with bad | g'
      · exact .bad (keeps_commits keeps_right _ _ _ _ _ bad)
      · exact cmp_commits f g' fun _ => ⟨nofun, nofun⟩
    · exact .pure (g.after (reply_after (redraw := truly peek₁) g.1 e hr).1 (.put (u' := { u with view := v, rounds := u.rounds + 1, notes := _ }) e rfl
        ((reply_after (redraw := truly peek₁) (c' := m.runs) g.1 e hr).2 v _ rfl) (fun s => absurd ph s.2) _) same)
  | ready i n pre =>
    refine run i n fun u e => .ite (fun _ => .seq _ fun z hz => ?_) fun _ => no
    obtain ⟨p₁, p₂, p₃⟩ := mem_latches hz
    obtain ⟨o, ⟨⟨R', T'⟩, a'⟩, tb'⟩ := z
    have g₂ : Good X M o.2 y L (((R', T'), a'), tb') := g.move (congrArg (·.1.1) p₁) (p₂ ▸ .refl _ _) fun _ _ => by rw [p₃]
    refine .ite (fun _ => ?_) fun _ => .pure (.inr g₂)
    rw [show (left X M Tallying.ideal).finish i n (y, L) = (·, L) <$> (right E X M).finish i n y from rfl, Functor.map_map]
    exact .map (f := fun w => (Answer.done, o.2.put i n { u with phase := .ready }, w)) (L := fun _ => L) _ fun w hw =>
      g₂.after (finish_after (redraw := truly peek₁) g₂.1 hw) (phase_moves (p := .ready) (p₂ ▸ e) (fun _ => ⟨nofun, nofun⟩) _) fun _ _ => rfl
  | «open» i n =>
    refine run i n fun u e => .ite (fun _ => ?_) fun _ => no
    exact cmp_open (φ := fun o => o.elim Answer.refused .opened) (m' := { m.put i n { u with phase := .dead } with
      tally := { m.tally with freed := update m.tally.freed (u.view.rid, true) True } }) f g e
      (phase_moves (p := .dead) e (fun _ => ⟨nofun, nofun⟩) _) fun _ _ => rfl

/-- If no input parses, no run starts, and no entry is formed. -/
theorem cmp_idle (none : ∀ x, X.parse x = none) (src : (x : E.tallies.Ask) → τ → PMF (x.Ans × τ)) {L : τ} (g : m.runs = fun _ _ => .none)
    (c : E.Call) : Cmp X M (fun m _ _ _ => m.runs = fun _ _ => .none) (Extra.front X (fun z => up₁ (.hash z)) hash₁ (left X M src) False c (m, y, L))
      (Extra.front X (fun z => up₁ (.hash z)) hash₁ (right E X M) False c (m, y)) b := by
  rcases c with (z | z) | c
  · exact .map (f := fun r => (r, m, y)) (L := fun _ => L) _ fun _ _ => .inr g
  · exact .map (f := fun r => (r, m, y)) (L := fun _ => L) _ fun _ _ => .inr g
  cases c with
  | fix k k' =>
    simp only [Extra.front, left, right, mute, sourced, GoalCore.core, Functor.map_map]
    exact .map (f := fun r : Hy E => (Answer.done, m, r)) (L := fun _ => L) ((hyb X M up₁ (truly peek₁)).fix k k' y) fun _ _ => .inr g
  | draw i =>
    simp only [Extra.front, left, right, mute, sourced, GoalCore.core, Functor.map_map]
    exact .map (f := fun r : Option G.Dg × Hy E => (Answer.salt r.1, m, r.2)) (L := fun _ => L) ((hyb X M up₁ (truly peek₁)).draw i y) fun _ _ => .inr g
  | result i n => exact .map (f := fun r => (Answer.result r, m, y)) (L := fun _ => L) (up₁ (.result i n)) fun _ _ => .inr g
  | start i x priv =>
    simp only [Extra.front]
    rw [show (left X M src).start i x priv (y, L) = (fun r => (r.1, r.2, L)) <$> (right E X M).start i x priv y from rfl, bind_map_left]
    refine .seq _ ?_
    rintro ⟨⟨_ | ⟨n, q, rid⟩, y'⟩, b'⟩ hr
    · exact .pure (.inr g)
    obtain ⟨w, hw, e⟩ := mem_done hr
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hw
    obtain ⟨⟨⟨R, T⟩, a⟩, tb⟩ := b
    have := (Turns.mem_start (Turns.mem_up hz)).2.2
    rw [show z.1 = some (n, q, rid) from (congrArg (·.1.1) e).symm] at this
    cases (none x).symm.trans this.2.1
  | _ => simp only [Extra.front, g, Option.elim]; exact .pure (.inr g)

theorem worth_le {I : E.Mem → Hy E → τ → RS G × Tb₁ E → Prop} (src : (x : E.tallies.Ask) → τ → PMF (x.Ans × τ)) (L : τ) (bad : Hy E × τ → Prop)
    (step : ∀ m y L b, I m y L b → ∀ c, Cmp X M I (Extra.front X (fun z => up₁ (.hash z)) hash₁ (left X M src) False c (m, y, L))
      (Extra.front X (fun z => up₁ (.hash z)) hash₁ (right E X M) False c (m, y)) b)
    (first : ∀ t, I .start (hyFirst E) L (((realFirst t, Tape.first), .start), fun _ => none))
    (last : ∀ m y L b, I m y L b → bad (y, L) → y.bad) {α : Type} (A : Prog E.Call (Call.Ans E) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    worth₁ X M (sourced X M up₁ peek₁ src) False (hyFirst E, L) bad A g ≤ world₃ X M False A g := by
  rw [world₃, worth_mute (fun _ => rfl) (fun _ => rfl), worth_mute (k := GoalCore.core X _) (fun _ => rfl) fun _ => rfl]
  refine mean_mono _ fun t _ => ?_
  have := Tallies.until_foul (h := hostOf X M (left X M src) False) (h' := hostOf X M (right E X M) False) (bad := fun s => s.1.2.bad)
    (Rel := fun s s' => s.1.1 = s'.1.1 ∧ s.1.2.1 = s'.1.2 ∧ s.2 = s'.2 ∧ I s.1.1 s.1.2.1 s.1.2.2 s.2) (fun c s hs r hr => by
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact lawWith_leaves (keeps_front keeps_right False c s.1.1 hs) _ w hw)
    (by
      rintro c ⟨⟨m, y, L⟩, b⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl, rfl, k⟩
      exact Coupled.map (step m y L b k c)) A (s := ((.start, hyFirst E, L), ((realFirst t, Tape.first), .start), fun _ => none))
    (t := ((.start, hyFirst E), ((realFirst t, Tape.first), .start), fun _ => none)) ⟨rfl, rfl, rfl, first t⟩
  refine le_of_le_of_eq (this _ _ (fun r => by split_ifs; exacts [le_rfl, hg _]) fun r r' k => ?_) (by rw [one_mul, add_zero])
  rcases k with k | ⟨e, -, e', -, k⟩
  · rw [if_pos k]; split_ifs; exacts [le_rfl, hg _]
  · split_ifs with p q q
    · exact le_rfl
    · exact absurd (e' ▸ last _ _ _ _ k p) q
    · exact hg _
    · rw [e]

theorem good_first (t : G.Table) : Good X M .start (hyFirst E) .start (((realFirst t, Tape.first), .start), fun _ => none) :=
  ⟨⟨⟨_, Turns.sane_first t⟩, rfl, ⟨rfl, nofun⟩, rfl, nofun, fun _ _ h => absurd rfl h, nofun, nofun, nofun, nofun, fun _ h => absurd rfl h⟩,
    ⟨id, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun, fun _ _ _ ⟨_, _, h, _⟩ => nomatch h⟩⟩
end Values
open Values

theorem hopValues : HopValues := fun G _ E X M f α A g hg => by
  by_cases few : G.f < Fintype.card G.H
  · exact (world₁_le X M (tallies_ok X M f few) A hg).trans (worth_le _ _ _ (fun _ _ _ _ k => cmp_front f k) good_first
      (fun _ _ _ _ k h => h.resolve_left k.2.fair) A hg)
  · refine mean_le _ fun w _ => worth_le _ _ _ (fun _ _ _ _ k => cmp_idle (fun x => ?_) _ k) (fun _ => rfl) (fun _ _ _ _ _ => id) A hg
    cases e : X.parse x with
    | none => rfl
    | some y =>
      have a := (f.profile.good x y e).1.shape.preparers.2
      have b := card_le_univ y.prog.preparers
      omega

end RobustTools.Proof.Batch
