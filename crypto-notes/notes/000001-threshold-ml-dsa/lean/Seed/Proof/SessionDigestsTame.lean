import Seed.Proof.SessionDigestsHost
/-! # What the simulator has hashed covers all that the processes hold -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type} [Fintype Pr]

section Shape
variable {τ : Types} {q : Plan p τ} {e : Env p τ} {m m' : Member p τ} {x : Inbox p τ} {y : Post p τ}
/-- What one round changes, and what its post shows of it. -/
structure Moves (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) (m' : Member p τ) (y : Post p τ) :
    Prop where
  ctx : y.1 = context q e m'
  deal : m.rank < 2 → 2 ≤ m'.rank → m'.last = some .deal ∧ y.2.2.1 = parts q e m'
  held : m'.held = m.held ∨ m'.last = some .state ∧ ∀ i d o, m'.held i = some (d, o) →
    i ∈ p.committee e.s ∧ ∃ a, x i = some (.deal d, a)
  counted : m.rank < 5 → 5 ≤ m'.rank → m'.last = some .file ∨ m'.last = some .echo
  echoed : m.rank < 6 → 6 ≤ m'.rank → m'.last = some .echo
  coin : m.rank < 8 → 8 ≤ m'.rank → ∀ g ∈ m'.coin, Whole e m' → y.2.2.2 = slices q e m' g
  table : m'.table = m.table ∨ ∃ t, m'.table = some t ∧ y.2.1 = .show (q.root t)
  tally : (∀ i, (m.tally i).2 ⊆ p.committee e.s) → ∀ i, (m'.tally i).2 ⊆ p.committee e.s
theorem low_rank {l : Step} {n : ℕ} {b : Prop} (hl : m.last = some l) (h : l.rank < n) (a : n ≤ m.rank) : b := by
  rw [Member.rank, hl] at a
  exact absurd a (not_le.2 h)
theorem settle_moves {m₀ : Member p τ} (h : settle q e m = some (m', y)) (h1 : 3 ≤ m₀.rank) (h2 : m.held = m₀.held)
    (h3 : m.table = m₀.table) (h4 : (∀ i, (m₀.tally i).2 ⊆ p.committee e.s) → ∀ i, (m.tally i).2 ⊆ p.committee e.s) :
    Moves q e m₀ x m' y := by
  rw [settle_fixM] at h
  split_ifs at h <;> cases h
  · exact ⟨rfl, by omega, .inl h2, fun _ _ => .inr rfl, fun _ _ => rfl, fun _ a => low_rank rfl (by decide) a, .inl
        h3, h4⟩
  · exact ⟨rfl, by omega, .inl h2, fun _ _ => .inl rfl, fun _ a => low_rank rfl (by decide) a, fun _ a => low_rank rfl
        (by decide) a,
      .inl h3, h4⟩
theorem round_moves (h : round q e m x = some (m', y)) : Moves q e m x m' y := by
  have rk : ∀ l, m.last = some l → m.rank = l.rank := fun l hl => by rw [Member.rank, hl]; rfl
  unfold round at h
  split at h <;> rename_i hl
  · cases h
    exact ⟨rfl, fun _ a => low_rank rfl (by decide) a, .inl rfl, fun _ a => low_rank rfl (by decide) a, fun _ a =>
          low_rank rfl (by decide) a,
      fun _ a => low_rank rfl (by decide) a, .inl rfl, id⟩
  · rw [deal_dealM] at h
    split_ifs at h
    cases h
    exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, .inl rfl, fun _ a => low_rank rfl (by decide) a, fun _ a => low_rank rfl (by
          decide) a,
      fun _ a => low_rank rfl (by decide) a, .inl rfl, id⟩
  · cases h
    refine ⟨rfl, fun a => absurd (rk _ hl ▸ a) (by decide), .inr ⟨rfl, fun i d o a => ?_⟩,
      fun _ a => low_rank rfl (by decide) a, fun _ a => low_rank rfl (by decide) a, fun _ a => low_rank rfl (by
            decide) a, .inl rfl, id⟩
    obtain ⟨b, hb, e'⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨h1, u, h2⟩ := receive_deal hb
    exact ⟨(mem_filter.1 h1).1, u, by rw [h2, e']⟩
  · have ht : ∀ i, ((tallyM q e m x).tally i).2 ⊆ p.committee e.s := fun i => by
      unfold tallyM
      dsimp only
      split
      · exact (erase_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
      · exact empty_subset _
    rw [answer_tallyM] at h
    split_ifs at h
    · exact settle_moves h (rk _ hl).ge rfl rfl fun _ => ht
    · cases h
      exact ⟨rfl, fun a => absurd (rk _ hl ▸ a) (by decide), .inl rfl, fun _ a => low_rank rfl (by decide) a,
        fun _ a => low_rank rfl (by decide) a, fun _ a => low_rank rfl (by decide) a, .inl rfl, fun _ => ht⟩
  · exact settle_moves h (by rw [rk _ hl]; decide) rfl rfl fun a i => (filter_subset _ _).trans (a i)
  · rw [echo_echoM] at h
    split_ifs at h
    cases h
    exact ⟨rfl, fun a => absurd (rk _ hl ▸ a) (by decide), .inl rfl, fun a => absurd (rk _ hl ▸ a) (by decide),
      fun _ _ => rfl, fun _ a => low_rank rfl (by decide) a, .inl rfl, id⟩
  · obtain ⟨-, h⟩ := Option.ite_none_left_eq_some.1 h
    cases h
    exact ⟨rfl, fun a => absurd (rk _ hl ▸ a) (by decide), .inl rfl, fun a => absurd (rk _ hl ▸ a) (by decide),
      fun a => absurd (rk _ hl ▸ a) (by decide), fun _ a => low_rank rfl (by decide) a, .inl rfl, id⟩
  · rw [spread_eq] at h
    obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact ⟨rfl, fun a => absurd (rk _ hl ▸ a) (by decide), .inl rfl, fun a => absurd (rk _ hl ▸ a) (by decide),
      fun a => absurd (rk _ hl ▸ a) (by decide), fun _ _ g hg a => by cases hg; exact if_pos a, .inl rfl, id⟩
  · rw [gather_eq] at h
    obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨rfl, fun a => absurd (rk _ hl ▸ a) (by decide), .inl rfl, fun a => absurd (rk _ hl ▸ a) (by decide),
      fun a => absurd (rk _ hl ▸ a) (by decide), fun a => absurd (rk _ hl ▸ a) (by decide), .inl rfl, id⟩
  · rw [show_eq] at h
    obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨rfl, fun a => absurd (rk _ hl ▸ a) (by decide), .inl rfl, fun a => absurd (rk _ hl ▸ a) (by decide),
      fun a => absurd (rk _ hl ▸ a) (by decide), fun a => absurd (rk _ hl ▸ a) (by decide), .inr ⟨_, rfl, rfl⟩, id⟩
  · cases h
theorem context_run {r} (h : context q e m = .run r) : r = runOf q e m ∧ 2 ≤ m.rank := by
  unfold context Member.rank at *
  revert h
  rcases m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> intro h <;> cases h <;> exact ⟨rfl, by simp
        [Step.rank]⟩
end Shape

variable (c : Code w Dg) (h : In w Dg → Dg) (z : w.Draws Y) (L : Finset (In w Dg)) (J : Finset Dg)
/-- The inputs of the digests that the member m of process π has used are in L. -/
structure Covers (π : Pr) (m : Member p w.τ) : Prop where
  run : 2 ≤ m.rank → .run (w.attempt π, m.joins) ∈ L ∧
    ∀ j ∈ p.committee (w.attempt π), .part (hparts z (w.attempt π, m.joins) (w.point π) j) ∈ L
  held : ∀ i d o, m.held i = some (d, o) →
    Shaped c h L J (w.attempt π) d.1 ∧ inId c h (w.attempt π, m.joins) i d ∈ L
  counted : 5 ≤ m.rank → inCounted c h (countedCtx w.plan (w.env z π) m) ∈ L
  echoed : 6 ≤ m.rank → inEchoed c h (echoCtx w.plan (w.env z π) m) ∈ L ∧
    ∀ j y, m.files j = some y → inFile c h (countedCtx w.plan (w.env z π) m) j y ∈ L
  slices : 8 ≤ m.rank → ∀ g ∈ m.coin, Whole (w.env z π) m →
    ∀ j ∈ p.committee (w.attempt π), .slice (slices w.plan (w.env z π) m g j) ∈ L
  table : ∀ t ∈ m.table, .root (dgT h t) ∈ L
  tally : ∀ i, (m.tally i).2 ⊆ p.committee (w.attempt π)
structure Tame (a : w.State × Dict w Dg) : Prop where
  base : .part none ∈ a.2.L ∧ .slice none ∈ a.2.L
  run : ∀ π, a.2.R π = if 2 ≤ (a.1.mem π).rank then some (a.1.run π) else none
  mem : ∀ π, Covers c h z a.2.L a.2.J π (a.1.mem π)

variable {c h z L J} {L' : Finset (In w Dg)} {J' : Finset Dg} {π : Pr} {m : Member p w.τ}
  {rule : w.Rule} {st : Dict w Dg} {σ : w.State} {N B : ℕ} {ε η : ℝ}
theorem Covers.mono (hL : L ⊆ L') (hJ : J ⊆ J') (a : Covers c h z L J π m) : Covers c h z L' J' π m :=
  ⟨fun b => ⟨hL (a.run b).1, fun j hj => hL ((a.run b).2 j hj)⟩,
    fun i d o b => ⟨(a.held i d o b).1.mono hL hJ, hL (a.held i d o b).2⟩, fun b => hL (a.counted b),
    fun b => ⟨hL (a.echoed b).1, fun j y e => hL ((a.echoed b).2 j y e)⟩,
    fun b g hg e j hj => hL (a.slices b g hg e j hj), fun t ht => hL (a.table t ht), a.tally⟩
theorem upX_deal {s : S} {x : Inbox p (τ w Dg)} {i d a} (e : upX c h L s x i = some (.deal d, a)) :
    ∃ d', x i = some (.deal d', a) ∧ d = (upHdr c h L s d'.1, d'.2) := by
  obtain ⟨⟨b, u⟩, h1, h2⟩ := Option.map_eq_some_iff.1 e
  cases b <;> cases h2
  exact ⟨_, (Option.filter_eq_some_iff.1 h1).1, rfl⟩
theorem mem_step {y : w.Call} (hy : ∀ π x, y ≠ .round π x) : (Frame.step z σ rule y).mem = σ.mem := by
  cases y with
  | round π x => exact absurd rfl (hy π x)
  | fix t => simp only [Frame.step]; split_ifs <;> rfl
  | _ => rfl
theorem out_round {x m' y} (e : Frame.out z σ π x = some (m', y)) :
    round w.plan (w.env z π) (σ.mem π) (fun j => (x j).filter fun y => Frame.Counts z σ π j y.1) = some (m', y) :=
  (Option.ite_none_right_eq_some.1 e).2
theorem runAfter_eq {x m' y} (ht : st.R π = if 2 ≤ m.rank then some (w.attempt π, m.joins) else none)
    (e : round w.plan (w.env z π) m x = some (m', y)) :
    runAfter (st.R π) (some y) = if 2 ≤ m'.rank then some (w.attempt π, m'.joins) else none := by
  obtain ⟨ext, lt⟩ := round_ext e
  have mv := round_moves e
  obtain ⟨u, y⟩ := y
  have keep : (∀ r, u ≠ .run r) → st.R π = if 2 ≤ m'.rank then some (w.attempt π, m'.joins) else none := fun hu => by
    by_cases h2 : 2 ≤ m.rank
    · rw [ht, if_pos h2, if_pos (by omega), ext.joins h2]
    · rw [ht, if_neg h2, if_neg fun a => hu _ (mv.ctx.trans (by rw [context, (mv.deal (by omega) a).1]))]
  cases u with
  | run r =>
    obtain ⟨rfl, h2⟩ := context_run mv.ctx.symm
    exact (if_pos h2).symm
  | _ => exact keep fun _ a => by cases a

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] {e : Spare w Dg Y} {ω : w.Draws Y × Spare w Dg Y} {xs : List (Call w Dg)}
theorem covers_round (hi : Good z σ π) (ht : Tame c h z (σ, st)) {x m' y}
    (ho : Frame.out z σ π (upX c h st.L (w.attempt π) x) = some (m', y))
    (hf : ∀ j a, m'.files j = some a → j ∈ p.committee (w.attempt π)) :
    Covers c h z (note c h st (.round π x) (some y)).L (note c h st (.round π x) (some y)).J π m' := by
  have hr := out_round ho
  obtain ⟨ext, lt⟩ := round_ext hr
  have mv := round_moves hr
  have old := (ht.mem π).mono (L' := (note c h st (.round π x) (some y)).L)
    (J' := (note c h st (.round π x) (some y)).J) le_below subset_union_left
  have hR := runAfter_eq (ht.run π) hr
  have lay := fun n hn => layer_sub (c := c) (h := h) (st := st) (x := .round π x) (o := some y) (n := n) hn
  have cc : 5 ≤ (σ.mem π).rank → countedCtx w.plan (w.env z π) m' = countedCtx w.plan (w.env z π) (σ.mem π) :=
    fun a => by simp only [countedCtx, runOf, ext.joins (by omega), ext.counted a]
  obtain ⟨u, b, ps, sl⟩ := y
  refine ⟨fun a => ⟨lay 0 (by omega) ?_, fun j hj => ?_⟩, fun i d o a => ?_, fun a => ?_, fun a => ?_,
    fun a g hg hw j hj => ?_, fun t a => ?_, mv.tally (ht.mem π).tally⟩
  · simp only [layer, low, hR, if_pos a]
    exact mem_union_right _ (mem_insert_self _ _)
  · by_cases h2 : 2 ≤ (σ.mem π).rank
    · rw [ext.joins h2]; exact (old.run h2).2 j hj
    · have : ps = _ := (mv.deal (by omega) a).2
      refine lay 0 (by omega) (mem_union_left _ (mem_biUnion.2 ⟨j, hj, mem_union_right _ ?_⟩))
      rw [← parts_eq, ← this]
      exact mem_insert_self _ _
  · rcases mv.held with e' | ⟨h1, h2⟩
    · rw [e'] at a
      have h3 : 3 ≤ (σ.mem π).rank := by_contra fun hn => by rw [hi.held0 (by omega)] at a; cases a
      rw [ext.joins (by omega)]
      exact old.held i d o a
    · obtain ⟨h3, v, h4⟩ := h2 i d o a
      have h5 := (Option.filter_eq_some_iff.1 h4).1
      obtain ⟨d', h6, rfl⟩ := upX_deal h5
      refine ⟨(shaped_up fun j hj => known_named (x := .round π x) (o := some (u, b, ps, sl)) (mem_biUnion.2 ⟨i, h3,
            ?_⟩)).mono
        le_below (Subset.refl _), lay 1 (by omega) ?_⟩
      · rw [h6]; exact mem_image_of_mem _ hj
      · simp only [layer, posts, hR, if_pos (show 2 ≤ m'.rank by rw [Member.rank, h1]; decide)]
        exact mem_union_left _ (mem_biUnion.2 ⟨i, h3, by rw [h5]; exact mem_singleton_self _⟩)
  · by_cases h5 : 5 ≤ (σ.mem π).rank
    · rw [cc h5]; exact old.counted h5
    · have hu : u = _ := mv.ctx
      refine lay 2 (by omega) ?_
      rcases mv.counted (by omega) a with e' | e' <;> simp only [context, e'] at hu <;> subst hu <;>
        exact mem_singleton_self _
  · by_cases h6 : 6 ≤ (σ.mem π).rank
    · rw [echoCtx, cc (by omega), ext.files h6]; exact old.echoed h6
    · have hu : u = _ := mv.ctx
      simp only [context, mv.echoed (by omega) a] at hu
      subst hu
      refine ⟨lay 4 (by omega) (mem_singleton_self _), fun j v hv => lay 3 (by omega) (mem_biUnion.2 ⟨j, hf j v hv,
            ?_⟩)⟩
      change _ ∈ (((m'.files j).map _).map _).toFinset
      rw [hv]
      exact mem_singleton_self _
  · by_cases h8 : 8 ≤ (σ.mem π).rank
    · have e1 : slices w.plan (w.env z π) m' = slices w.plan (w.env z π) (σ.mem π) := by
        unfold slices entries Session.column share dealers members
        rw [ext.joins (by omega), ext.held (by omega), ext.counted (by omega)]
      rw [e1]
      refine old.slices h8 g (ext.coin h8 ▸ hg) ?_ j hj
      simpa only [Whole, share, dealers, ext.held (by omega), ext.counted (by omega)] using hw
    · have : sl = _ := mv.coin (by omega) a g hg hw
      refine lay 0 (by omega) (mem_union_left _ (mem_biUnion.2 ⟨j, hj, mem_union_right _ ?_⟩))
      rw [← this]
      exact mem_insert_of_mem (mem_singleton_self _)
  · rcases mv.table with e' | ⟨t', h1, h2⟩
    · exact old.table t (e' ▸ a)
    · obtain rfl : t' = t := Option.some.inj (h1.symm.trans a)
      obtain rfl : b = _ := h2
      exact lay 1 (by omega) (mem_union_right _ (mem_singleton_self _))
theorem inv_hafter (hw : w.Ok N B ε η) : Inv ω.1 (hafter c rule ω xs).1 := by
  obtain ⟨zs, e⟩ := hafter_reach (c := c) (rule := rule) (ω := ω) (xs := xs)
  rw [e]
  exact inv_after hw
theorem lift_round {x y} (e : lift c h st x = some y) (hx : ∀ π u, x ≠ .round π u) : ∀ π u, y ≠ .round π u := by
  rintro π u rfl
  cases x <;> simp [lift] at e hx
theorem hstep_mem {x : Call w Dg} (hx : ∀ π u, x ≠ .round π u) : (hstep c rule z e x (σ, st)).1.mem = σ.mem := by
  unfold hstep
  cases e' : lift c e.hash st x with
  | none => rfl
  | some y => exact mem_step (lift_round e' hx)
theorem tame_after (hw : w.Ok N B ε η) : Tame c ω.2.hash ω.1 (hafter c rule ω xs) := by
  induction xs with
  | nil =>
    have no : ∀ {n : ℕ} {b : Prop}, n + 1 ≤ 0 → b := fun a => absurd a (by omega)
    exact ⟨⟨by simp [hafter], by simp [hafter]⟩, fun _ => rfl, fun _ => ⟨no, nofun, no, no, no, nofun,
      fun _ => empty_subset _⟩⟩
  | cons x xs ih =>
    have hi := inv_hafter (c := c) (rule := rule) (ω := ω) (xs := xs) hw
    have hi' := inv_hafter (c := c) (rule := rule) (ω := ω) (xs := x :: xs) hw
    rw [hafter_cons] at hi' ⊢
    generalize hafter c rule ω xs = a at ih hi hi'
    obtain ⟨σ, st⟩ := a
    suffices t : _ ∧ _ from ⟨⟨le_below ih.base.1, le_below ih.base.2⟩, t.1, t.2⟩
    by_cases hx : ∃ π u, x = .round π u
    · obtain ⟨π, u, rfl⟩ := hx
      cases ho : Frame.out ω.1 σ π (upX c ω.2.hash st.L (w.attempt π) u) with
      | none =>
        simp only [hstep, lift, postOf, Option.map_some, Option.getD_some, Frame.step, ho]
        refine ⟨fun ρ => ?_, fun ρ => (ih.mem ρ).mono le_below subset_union_left⟩
        simp only [note, runAfter, Option.map_none, Function.update_eq_self]
        exact ih.run ρ
      | some a =>
        obtain ⟨m', y⟩ := a
        simp only [hstep, lift, postOf, Option.map_some, Option.getD_some, Frame.step, ho] at hi' ⊢
        refine ⟨fun ρ => ?_, fun ρ => ?_⟩ <;> by_cases e' : ρ = π
        · subst e'
          simp only [note, Function.update_self, State.run]
          exact runAfter_eq (ih.run ρ) (out_round ho)
        · simp only [note, Function.update_of_ne e', State.run]
          exact ih.run ρ
        · subst e'
          simp only [Function.update_self]
          exact covers_round (hi.good ρ) ih ho fun j a hj =>
            (mem_filter.1 ((hi'.good ρ).files j a (by simpa using hj)).1).1
        · simp only [Function.update_of_ne e']
          exact (ih.mem ρ).mono le_below subset_union_left
    · have hx : ∀ π u, x ≠ .round π u := fun π u e => hx ⟨π, u, e⟩
      refine ⟨fun ρ => ?_, fun ρ => ?_⟩
      · rw [State.run, hstep_mem hx]
        refine Eq.trans ?_ (ih.run ρ)
        cases x <;> first | rfl | exact absurd rfl (hx _ _)
      · rw [hstep_mem hx]
        exact (ih.mem ρ).mono le_below subset_union_left
theorem idIn_layer {x : Call w Dg} {o n a} (ha : idIn a ∈ layer c h st x o n) : x = .hash (idIn a) ∨
    ∃ π y r d u, x = .round π y ∧ runAfter (st.R π) o = some r ∧ a.2.1 ∈ p.committee r.1 ∧
      upX c h st.L (w.attempt π) y a.2.1 = some (.deal d, u) ∧ idIn a = inId c h r a.2.1 d := by
  unfold layer at ha
  split at ha
  · exfalso
    simp only [low, opens, mem_union, mem_biUnion] at ha
    rcases ha with ⟨j, -, ha | ha⟩ | ha
    · revert ha; rename_i _ y; cases y j <;> simp [idIn]
    · revert ha; cases o <;> simp [idIn]
    · revert ha
      rename_i π y
      cases runAfter (st.R π) o with
      | none => simp
      | some r =>
        simp only [Option.map_some, Option.getD_some, mem_insert, mem_biUnion, idIn]
        rintro (ha | ⟨i, -, ha⟩)
        · cases ha
        · split at ha
          · simp [Option.bind_eq_some_iff] at ha
          · simp at ha
  · rename_i π y
    rcases mem_union.1 ha with ha | ha
    · cases hr : runAfter (st.R π) o with
      | none => simp [hr] at ha
      | some r =>
        rw [hr] at ha
        obtain ⟨i, hi, ha⟩ := mem_biUnion.1 ha
        split at ha
        · rename_i d u e
          have := mem_singleton.1 ha
          obtain rfl : a.2.1 = i := by injection this
          exact .inr ⟨π, y, r, d, u, rfl, hr, hi, e, this⟩
        · cases ha
    · split at ha <;> simp [idIn] at ha
  · unfold ctxIn at ha
    split at ha <;> simp [idIn, inCounted, inEchoed, inFile] at ha
  · rename_i hn
    cases x with
    | round π y => exact absurd rfl (hn π y)
    | hash b => exact .inl (by rw [mem_singleton.1 ha])
    | _ => simp [low, idIn] at ha
  · cases ha
theorem ids_after (hw : w.Ok N B ε η) (hc : Clear ω.2.hash L' J') (hL : (hafter c rule ω xs).2.L ⊆ L')
    (hJ : (hafter c rule ω xs).2.J ⊆ J') :
    IdsKnown ω.2.hash (hafter c rule ω xs).2.L (hafter c rule ω xs).2.J L' := by
  induction xs with
  | nil => intro a ha; simp [hafter, idIn] at ha
  | cons x xs ih =>
    have m1 := dict_mono (c := c) (rule := rule) (ω := ω) (List.suffix_cons x xs)
    have ih := ih (m1.1.trans hL) (m1.2.trans hJ)
    have ht := tame_after (c := c) (rule := rule) (ω := ω) (xs := x :: xs) hw
    intro a ha
    rcases mem_union.1 ha with ha | ha
    · exact ⟨(ih a ha).1.mono m1.1 m1.2, fun r h1 h2 j hj => ((ih a ha).2 r h1 h2 j hj).mono m1.1 m1.2⟩
    obtain ⟨n, -, ha⟩ := mem_biUnion.1 ha
    rcases idIn_layer ha with rfl | ⟨π, y, r, d, u, rfl, h1, h2, h3, h4⟩
    · have k1 := known_named (c := c) (h := ω.2.hash) (st := (hafter c rule ω xs).2) (x := .hash (idIn a))
        (o := none) (δ := a.1) (mem_insert_self _ _)
      refine ⟨k1.mono m1.1 (Subset.refl _), fun r h1 h2 j hj => (known_named (c := c) (x := .hash (idIn a)) (o := none)
        (mem_insert_of_mem ?_)).mono m1.1 (Subset.refl _)⟩
      rw [upRun, pick_stable hc (m1.1.trans hL) hJ k1, ← h2, pick_eq hc.1 (fun _ _ => In.run.inj) h1]
      exact mem_image_of_mem _ hj
    · have hR := ht.run π
      rw [show (hafter c rule ω (.round π y :: xs)).2.R π = some r from
        (Function.update_self π _ (hafter c rule ω xs).2.R).trans h1] at hR
      split_ifs at hR with h5
      have hr : r = (hafter c rule ω (.round π y :: xs)).1.run π := Option.some.inj hR
      have hin : .run r ∈ (hafter c rule ω (.round π y :: xs)).2.L := hr ▸ ((ht.mem π).run h5).1
      obtain ⟨a1, a2, a3⟩ := a
      injection h4 with e1 _ e3
      subst e1 e3
      refine ⟨.inr ⟨_, hin, rfl⟩, fun r' k1 k2 j hj => ?_⟩
      obtain rfl : r' = r := In.run.inj (hc.1 k1 (hL hin) k2)
      obtain ⟨d', k3, rfl⟩ := upX_deal h3
      have e : r'.1 = w.attempt π := by rw [hr]; rfl
      rw [e] at hj h2
      change Known _ _ _ (dgHdr _ _ r'.1 _ j)
      rw [e, dg_upHdr hj]
      exact (known_named (x := .round π y) (mem_biUnion.2 ⟨a2, h2, by rw [k3]; exact mem_image_of_mem _ hj⟩)).mono m1.1
        (Subset.refl _)
end Seed.Session.Real
