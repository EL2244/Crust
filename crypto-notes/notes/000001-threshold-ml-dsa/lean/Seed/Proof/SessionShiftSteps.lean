import Seed.Proof.SessionShiftDraws
/-! # Each step of the machine moves with the shift -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session
section
open Classical Finset
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {τ : Types} (q : Plan p τ) (e : Env p τ) (m : Member p τ)
/-- The tally of the statements, and the rest of the step that answers. -/
def tallyOf (x : Inbox p τ) (i : F) : ℕ × Finset F := match m.held i with
  | some d => (#(said q e m x i d.1 true), (said q e m x i d.1 false).erase i) | none => (0, ∅)
def answerTail : Out p τ := if ∀ i, (m.tally i).2 = ∅ then settle q e m else
  plain { m with last := some .answer } (.run (runOf q e m)) (.answer fun j =>
    if j ∈ (m.tally e.me).2 ∧ #(m.tally e.me).2 ≤ p.f e.s then
      (parts q e m j).map fun y => (e.dealCoins (runOf q e m) j, y.2) else none)
theorem answer_eq (x : Inbox p τ) : answer q e m x = answerTail q e { m with tally := tallyOf q e m x } := rfl
/-- The part that came, if it has the signed digest. -/
def partOf (me : F) (d : Dealing (F := F) τ) (y : Option (Part p τ)) : Option (Part p τ) :=
  y.filter fun y => q.part (some y) = d.1 me
theorem partOf_eq {me : F} {d : Dealing (F := F) τ} {y : Option (Part p τ)} {y' : Part p τ}
    (h : partOf q me d y = some y') : q.part (some y') = d.1 me := by
  simpa using (Option.filter_eq_some_iff.1 h).2
theorem receive_deal {x : Inbox p τ} {i : F} {d : Dealing (F := F) τ} {y s} (h : x i = some (.deal d, y, s)) :
    receive q e m x i = if i ∉ members e m then none else
      if i = e.me then some ((d, some (sharing q e m e.me).1), some true) else
      some ((partOf q e.me d y).elim ((d, none), none) fun y =>
        let r := checked q e m i e.me d (q.kem.decaps (q.kem.keygen e.seed).2 y.1) y.2
        ((d, r), some r.isSome)) := by
  unfold receive partOf
  rw [h]
  dsimp only
  generalize Option.filter _ y = o
  cases o <;> rfl
end
namespace Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

variable {δ : w.Shift} {π : Pr} {m : Member p w.τ} {x : Inbox p w.τ}

/-- The shift of process π's points in the run of the state m. -/
abbrev own (δ : w.Shift) (π : Pr) (m : Member p w.τ) : F → p.Row := fun i => δ (w.attempt π, m.joins) i (w.point π)
/-- The shifted outcome of a step. -/
def lift (δ : w.Shift) (π : Pr) (o : Out p w.τ) : Out p w.τ := o.map fun y => (shiftM (own δ π y.1) y.1, y.2)

theorem ite_lift {c : Prop} {_ : Decidable c} {a b a' b' : Out p w.τ} (h : c → a = lift δ π a')
    (h' : ¬ c → b = lift δ π b') : ite c a b = lift δ π (ite c a' b') := by
  split_ifs with hc
  exacts [h hc, h' hc]
theorem env_me : (w.env z π).me = w.point π := rfl

theorem shiftM_none (hh : m.held = fun _ => none) {d : F → p.Row} : shiftM d m = m := by
  cases m
  simp only [shiftM] at hh ⊢
  subst hh
  rfl
theorem share_shift (d : F → p.Row) (i : F) : share (shiftM d m) i = (share m i).map (· + d i) := by
  simp only [share, shiftM]
  rcases m.held i with _ | ⟨_, _⟩ <;> rfl
theorem whole_shift (d : F → p.Row) : Whole (w.env (shiftZ z δ) π) (shiftM d m) ↔ Whole (w.env z π) m := by
  simp only [Whole, share_shift, Option.isSome_map]
  rfl
theorem getD_shift (d : F → p.Row) (hW : Whole (w.env z π) m) {i : F} (hi : i ∈ dealers (w.env z π) m) :
    (share (shiftM d m) i).getD 0 = (share m i).getD 0 + d i := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hW i hi)
  rw [share_shift, hy]
  rfl

theorem column_own (hw : w.Ok N B ε η) (hδ : Shape δ) (hW : Whole (w.env z π) m)
    (hT : p.T (w.attempt π) ≤ #(dealers (w.env z π) m)) (j : F) :
    Session.column w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) j =
      Session.column w.plan (w.env z π) m j + (own δ π m j).1 := by
  obtain ⟨h1, h2⟩ := hw.low _ _ hT
  rw [← through_poly (hδ.lin (w.attempt π, m.joins) (w.point π)) h2.ge j]
  refine Eq.trans ?_ (through_add _ _ _ j)
  exact through_congr (fun i hi => congrArg Prod.fst (getD_shift _ hW (h1 hi))) j

theorem fileOf_shift (hw : w.Ok N B ε η) (hδ : Shape δ) (hT : p.T (w.attempt π) ≤ #(dealers (w.env z π) m)) :
    fileOf w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) = fileOf w.plan (w.env z π) m := by
  funext j
  unfold fileOf
  rw [whole_shift]
  refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
  · have h0 : w.point π ≠ 0 := fun e => (hw.setup.2.1 _).1 (e ▸ hw.point π)
    have e : ∀ z : w.Draws Y, ∀ m' : Member p w.τ, m'.joins = m.joins → pairs w.plan (w.env z π) m' j (w.point π)
        (w.filed (w.attempt π, m.joins) (w.point π) j).2 = truePairs z (w.attempt π, m.joins) j (w.point π) :=
      fun z m' hm => by
        funext v
        simp only [pairs, truePairs, trueKey, secret, if_neg h0, runOf, hm]
        rfl
    refine congrArg some (Prod.ext rfl ?_)
    show _ - pairs w.plan (w.env (shiftZ z δ) π) _ j (w.point π) (w.filed (w.attempt π, m.joins) (w.point π) j).2 =
      _ - pairs w.plan (w.env z π) m j (w.point π) (w.filed (w.attempt π, m.joins) (w.point π) j).2
    rw [e (shiftZ z δ) (shiftM (own δ π m) m) rfl, e z m rfl, column_own hw hδ h.2 hT, truePairs_shift,
      if_pos (show j ∈ p.committee (w.attempt π, m.joins).1 from (mem_sdiff.1 h.1).1), add_sub_add_right_eq_sub]

theorem settle_shift (hw : w.Ok N B ε η) (hδ : Shape δ) :
    settle w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) = lift δ π (settle w.plan (w.env z π) m) := by
  have key : ∀ c c' : F → Option (Dealing (F := F) w.τ), c' = c →
      (let m' : Member p w.τ := { shiftM (own δ π m) m with counted := c' }
      if #(dealers (w.env z π) m') < p.T (w.attempt π) then none
      else if missing (w.env z π) m' = ∅ then
        plain { m' with last := some .echo } (.echoed (echoCtx w.plan (w.env z π) m')) .echo
      else plain { m' with last := some .file } (.counted (countedCtx w.plan (w.env z π) m'))
        (.file (fileOf w.plan (w.env (shiftZ z δ) π) m'))) =
      lift δ π (let m' : Member p w.τ := { m with counted := c }
      if #(dealers (w.env z π) m') < p.T (w.attempt π) then none
      else if missing (w.env z π) m' = ∅ then
        plain { m' with last := some .echo } (.echoed (echoCtx w.plan (w.env z π) m')) .echo
      else plain { m' with last := some .file } (.counted (countedCtx w.plan (w.env z π) m'))
        (.file (fileOf w.plan (w.env z π) m'))) := by
    rintro _ c rfl
    refine ite_lift (fun _ => rfl) fun h1 => ite_lift (fun _ => rfl) fun _ => ?_
    have := fileOf_shift (z := z) (m := { m with counted := c }) hw hδ (not_lt.1 h1)
    exact congrArg (fun y => some (_, _, Body.file y, _)) this
  refine key _ _ (funext fun i => ?_)
  simp only [shiftM, Option.map_map]
  rfl

theorem join_shift :
    join w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) = lift δ π (join w.plan (w.env z π) m) := rfl

theorem deal_shift (hw : w.Ok N B ε η) (hδ : Shape δ) (hh : m.held = fun _ => none) :
    deal w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) x = lift δ π (deal w.plan (w.env z π) m x) := by
  rw [shiftM_none hh]
  have key : ∀ M : Member p w.τ, p.T (w.attempt π) ≤ #(members (w.env z π) M) ∧ M.joins (w.point π) = some (w.keys π) →
      (M.held = fun _ => none) → some (M, Ctx.run (runOf w.plan (w.env z π) M),
        Body.deal (dealing w.plan (w.env (shiftZ z δ) π) M), parts w.plan (w.env (shiftZ z δ) π) M, fun _ => none) =
      lift δ π (some (M, .run (runOf w.plan (w.env z π) M), .deal (dealing w.plan (w.env z π) M),
        parts w.plan (w.env z π) M, fun _ => none)) := fun M h hM => by
    have hl : w.Live (w.attempt π, M.joins) (w.point π) :=
      ⟨mem_filter.2 ⟨hw.point π, Option.isSome_iff_exists.2 ⟨_, h.2⟩⟩, h.1⟩
    have e : parts w.plan (w.env (shiftZ z δ) π) M = parts w.plan (w.env z π) M := funext fun j => by
      rw [parts_eq, parts_eq, hparts_shift hw hδ hl]
    rw [e, dealing_eq, dealing_eq, hdealing_shift hw hδ hl, lift, Option.map_some, shiftM_none hM]
  exact ite_lift (fun h => key _ h hh) fun _ => rfl

theorem receive_shift (hw : w.Ok N B ε η) (hδ : Shape δ) (hl : w.Live (w.attempt π, m.joins) (w.point π))
    (hk : m.joins (w.point π) = some (w.keys π)) (i : F)
    (h : ∀ d o, (receive w.plan (w.env z π) m x i).map (·.1) = some (d, o) →
      (∀ y, δ (w.attempt π, m.joins) i y = 0) ∨ d = hdealing z (w.attempt π, m.joins) i) (d : F → p.Row) :
    receive w.plan (w.env (shiftZ z δ) π) (shiftM d m) x i = (receive w.plan (w.env z π) m x i).map fun y =>
      ((y.1.1, y.1.2.map (· + own δ π m i)), y.2) := by
  rcases hx : x i with _ | ⟨b, part, sl⟩
  · simp only [receive, hx, Option.map_none]
  cases b <;> try (simp only [receive, hx, Option.map_none]; done)
  rename_i dd
  rw [receive_deal _ _ _ hx] at h ⊢
  rw [receive_deal _ _ _ hx]
  show (if i ∉ members (w.env z π) m then _ else if i = (w.env z π).me then _ else _) = _
  by_cases h1 : i ∉ members (w.env z π) m
  · rw [if_pos h1, if_pos h1, Option.map_none]
  rw [if_neg h1] at h
  rw [if_neg h1, if_neg h1]
  by_cases h2 : i = (w.env z π).me
  · rw [if_pos h2, if_pos h2, sharing_eq, sharing_eq]
    show some ((dd, some (hshare (shiftZ z δ) (w.attempt π, m.joins) (w.point π) (w.point π)).1), some true) = _
    rw [hshare_shift hw hδ hl, h2]
    rfl
  · rw [if_neg h2] at h
    rw [if_neg h2, if_neg h2]
    simp only [env_me] at h ⊢
    rcases hp : partOf w.plan (w.point π) dd part with _ | y
    · rfl
    · rw [hp] at h
      have := hchecked_shift (z := z) (δ := δ) (r := (w.attempt π, m.joins)) (j := w.point π) (y := y)
        (κ := w.decaps (.inl π) y.1) ⟨not_not.1 h1, hl.2⟩ ((h _ _ rfl).imp_right fun e => ⟨e, by
          have e' : hparts z (w.attempt π, m.joins) i (w.point π) = some y := by
            exact ((partOf_eq _ hp).trans (by rw [e]; rfl)).symm
          unfold hparts at e'
          split_ifs at e' <;> obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e' <;>
            exact ⟨c.1, by rw [(hw.exact (w.attempt π, m.joins) i _).1 π rfl rfl hk c hc]; exact hc⟩⟩)
      simp only [Option.elim_some, checked_eq]
      show some ((dd, hchecked (shiftZ z δ) (w.attempt π, m.joins) i (w.point π) dd (w.decaps (.inl π) y.1) y.2),
        some (hchecked (shiftZ z δ) (w.attempt π, m.joins) i (w.point π) dd (w.decaps (.inl π) y.1) y.2).isSome) = _
      rw [this, Option.isSome_map]
      rfl

theorem state_shift (hw : w.Ok N B ε η) (hδ : Shape δ) (hl : w.Live (w.attempt π, m.joins) (w.point π))
    (hk : m.joins (w.point π) = some (w.keys π))
    (h : ∀ i d o, (receive w.plan (w.env z π) m x i).map (·.1) = some (d, o) →
      (∀ y, δ (w.attempt π, m.joins) i y = 0) ∨ d = hdealing z (w.attempt π, m.joins) i) :
    state w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) x = lift δ π (state w.plan (w.env z π) m x) := by
  simp only [state, plain, lift, Option.map_some, receive_shift hw hδ hl hk _ (h _)]
  refine congrArg some (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
  · simp only [shiftM, Option.map_map]
    rfl
  · refine congrArg Body.state (funext fun i => ?_)
    rcases receive w.plan (w.env z π) m x i with _ | _ <;> rfl

theorem answer_shift (hw : w.Ok N B ε η) (hδ : Shape δ) (hl : w.Live (w.attempt π, m.joins) (w.point π)) :
    answer w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) x = lift δ π (answer w.plan (w.env z π) m x) := by
  have e : tallyOf w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) x = tallyOf w.plan (w.env z π) m x := by
    funext i
    simp only [tallyOf, shiftM]
    rcases m.held i with _ | _ <;> rfl
  rw [answer_eq, answer_eq, e]
  generalize tallyOf w.plan (w.env z π) m x = t
  refine ite_lift (fun _ => settle_shift (m := { m with tally := t }) hw hδ) fun _ => ?_
  refine congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg Body.answer (funext fun j => ?_)) rfl)))
  rw [parts_eq, parts_eq]
  show (if _ then Option.map _ (hparts (shiftZ z δ) (w.attempt π, m.joins) (w.point π) j) else none) = _
  rw [hparts_shift hw hδ hl]
  rfl

theorem file_shift (hw : w.Ok N B ε η) (hδ : Shape δ) (h : ∀ i d o, m.held i = some (d, o) →
      w.Live (w.attempt π, m.joins) i ∧
        ((∀ y, δ (w.attempt π, m.joins) i y = 0) ∨ d = hdealing z (w.attempt π, m.joins) i ∧ ∀ y a j s,
          x i = some (.answer y, a) → y j = some s → s.1 = w.coins (w.attempt π, m.joins) i j false)) :
    file w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) x = lift δ π (file w.plan (w.env z π) m x) := by
  have e : ∀ i j, (∃ d ∈ (shiftM (own δ π m) m).held i,
      reopens w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) x i j d.1) ↔
      ∃ d ∈ m.held i, reopens w.plan (w.env z π) m x i j d.1 := fun i j => by
    simp only [shiftM]
    rcases hh : m.held i with _ | ⟨d, o⟩
    · simp only [Option.map_none, Option.mem_def, reduceCtorEq, false_and, exists_false]
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
      unfold reopens
      refine exists₅_congr fun y a c s k' => and_congr_right fun hx => and_congr_right fun hy =>
        and_congr_right fun hk => and_congr Iff.rfl ?_
      rw [checked_eq, checked_eq]
      have := hchecked_shift (z := z) (δ := δ) (j := j) (y := ((w.base.kem.encaps k'.1 s.1).1, s.2))
        (κ := (w.base.kem.encaps k'.1 s.1).2) (h i d o hh).1 ((h i d o hh).2.imp_right fun e => ⟨e.1, _, by
          rw [dealt, show (w.attempt π, m.joins).2 j = some k' from hk, e.2 y _ j s hx hy]; rfl⟩)
      show (hchecked (shiftZ z δ) (w.attempt π, m.joins) i j d (w.base.kem.encaps k'.1 s.1).2 s.2).isSome = true ↔
        (hchecked z (w.attempt π, m.joins) i j d (w.base.kem.encaps k'.1 s.1).2 s.2).isSome = true
      rw [this, Option.isSome_map]
  unfold file
  simp only [e]
  exact settle_shift (m := { m with tally := fun i =>
    ((m.tally i).1, {j ∈ (m.tally i).2 | ¬ ∃ d ∈ m.held i, reopens w.plan (w.env z π) m x i j d.1}) }) hw hδ

theorem echo_shift :
    echo w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) x = lift δ π (echo w.plan (w.env z π) m x) := by
  unfold echo lift
  dsimp only
  rw [apply_ite (Option.map _)]
  rfl

theorem coin_step_shift (hq : ∀ m' y, coin w.plan (w.env z π) m x = some (m', y) →
      ∑ i ∈ dealers (w.env z π) m, (own δ π m i).2 = 0) :
    coin w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) x = lift δ π (coin w.plan (w.env z π) m x) := by
  unfold coin at hq ⊢
  show (if #{j ∈ members (w.env z π) m | ∃ a, x j = some (.echo, a)} < p.T (w.attempt π) then _ else _) =
    lift δ π (if #{j ∈ members (w.env z π) m | ∃ a, x j = some (.echo, a)} < p.T (w.attempt π) then _ else _)
  change ∀ m' y, (if #{j ∈ members (w.env z π) m | ∃ a, x j = some (.echo, a)} < p.T (w.attempt π) then _ else _) =
    _ → _ at hq
  by_cases h : #{j ∈ members (w.env z π) m | ∃ a, x j = some (.echo, a)} < p.T (w.attempt π)
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h] at hq
    rw [if_neg h, if_neg h]
    refine congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg Body.coin ?_) rfl)))
    simp only [whole_shift]
    split_ifs with hW
    · refine congrArg some ?_
      show ∑ i ∈ dealers (w.env z π) m, _ = _
      rw [sum_congr rfl fun i hi => congrArg Prod.snd (getD_shift (own δ π m) hW hi)]
      simp only [Prod.snd_add, sum_add_distrib, hq _ _ rfl, add_zero]
    · rfl

theorem spread_shift (hw : w.Ok N B ε η) (hδ : Shape δ) (hT : p.T (w.attempt π) ≤ #(dealers (w.env z π) m))
    (hq : ∀ m' y, spread w.plan (w.env z π) m x = some (m', y) → ∀ g ∈ m'.coin, ∀ j v, tag g ((own δ π m j).1 v) = 0) :
    spread w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) x = lift δ π (spread w.plan (w.env z π) m x) := by
  unfold spread lift at *
  rw [Option.map_map]
  show Option.map _ (w.plan.decCoin (w.env z π).s _) = _
  generalize w.plan.decCoin (w.env z π).s _ = o at hq ⊢
  rcases o with _ | W
  · rfl
  have hq := hq _ _ rfl (W 0) rfl
  simp only [Option.map_some, Function.comp, whole_shift]
  by_cases hW : Whole (w.env z π) m
  · have e1 : entries w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) (W 0) =
        entries w.plan (w.env z π) m (W 0) := by
      funext v j
      unfold entries
      show (if j ∈ dealers (w.env z π) m then _ else _) = _
      split_ifs with hj
      · rw [column_own hw hδ hW hT, getD_shift _ hW hj]
        simp only [Prod.fst_add, Pi.add_apply, tag_add, hq, add_zero, add_sub_add_right_eq_sub]
      · rfl
    have e2 : slices w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) (W 0) =
        slices w.plan (w.env z π) m (W 0) := by
      funext j
      unfold slices
      rw [e1]
      rfl
    have e3 : shownOf w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) (W 0) =
        shownOf w.plan (w.env z π) m (W 0) := by
      funext y
      unfold shownOf
      rw [column_own hw hδ hW hT, Pi.add_apply, tag_add, hq, add_zero]
      rfl
    simp only [hW, if_true, e2, e3]
    rfl
  · simp only [hW, if_false]
    rfl

theorem gather_shift :
    gather w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) x = lift δ π (gather w.plan (w.env z π) m x) := by
  unfold gather lift
  rw [Option.map_bind]
  rfl

theorem show_shift :
    «show» w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π m) m) x = lift δ π («show» w.plan (w.env z π) m x) := by
  unfold «show» lift
  simp only [Option.map_bind, Function.comp_def]
  rfl
end Frame
end Seed.Session
