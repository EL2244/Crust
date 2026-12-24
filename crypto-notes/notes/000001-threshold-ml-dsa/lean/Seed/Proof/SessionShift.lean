import Seed.Proof.SessionShiftSteps
/-! # The shift through all dealings -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

variable {δ δ' : w.Shift} {π : Pr}

theorem step_round {x : Inbox p w.τ} {m y} (h : out z σ π x = some (m, y)) : step z σ rule (.round π x) =
    { σ with
      mem := Function.update σ.mem π m, log := (π, y.1, y.2.1) :: σ.log
      record := fun r => if m.passed ∧ r = (w.attempt π, m.joins) ∧ σ.record r = none then
        some (m.counted, m.files) else σ.record r } := by
  simp only [step, h]

/-- A round on the shifted draws and state gives the shifted member and the same post. -/
theorem out_shift (hw : w.Ok N B ε η) (hδ : Shape δ) {x : Inbox p w.τ} (hi : Inv z σ)
    (hi' : Inv z (step z σ rule (.round π x))) (hs : ∀ r, ∀ i ∈ σ.C r, ∀ y, δ r i y = 0)
    (hq : Quiet z σ δ (.round π x)) : out (shiftZ z δ) (shiftS σ δ) π x = lift δ π (out z σ π x) := by
  have g := hi.good π
  refine ite_lift (fun hc => ?_) fun _ => rfl
  have ho : out z σ π x = round w.plan (w.env z π) (σ.mem π) fun j => (x j).filter fun y => Counts z σ π j y.1 :=
    if_pos hc
  show round w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π (σ.mem π)) (σ.mem π))
    (fun j => (x j).filter fun y => Counts z σ π j y.1) = lift δ π (round w.plan (w.env z π) (σ.mem π)
      fun j => (x j).filter fun y => Counts z σ π j y.1)
  have hX : ∀ j a, (fun j => (x j).filter fun y => Counts z σ π j y.1 : Inbox p w.τ) j = some a →
      Counts z σ π j a.1 := fun j a h => by simpa using (Option.filter_eq_some_iff.1 h).2
  generalize (fun j => (x j).filter fun y => Counts z σ π j y.1 : Inbox p w.τ) = X at ho hX
  have hl : (shiftM (own δ π (σ.mem π)) (σ.mem π)).last = (σ.mem π).last := rfl
  unfold round at ho ⊢
  rw [hl]
  have hr : ∀ l, (σ.mem π).last = some l → (σ.mem π).rank = l.rank := fun l e => by simp [Member.rank, e]
  rcases e : (σ.mem π).last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [e] at ho <;> dsimp only at ho ⊢
  · exact join_shift
  · exact deal_shift hw hδ (g.held0 (by rw [hr _ e]; decide))
  · refine state_shift hw hδ (g.joins (by rw [hr _ e]; decide)).2.1 (g.joins (by rw [hr _ e]; decide)).1
      fun i d o h => ?_
    rw [step_round ho] at hi'
    have := ((hi'.good π).held i d o (by simpa only [Function.update_self] using h)).2.1
    simp only [State.run, Function.update_self] at this
    exact this.imp (hs _ i) id
  · exact answer_shift hw hδ (g.joins (by rw [hr _ e]; decide)).2.1
  · refine file_shift hw hδ fun i d o h => ⟨⟨(g.held i d o h).1, (g.joins (by rw [hr _ e]; decide)).2.1.2⟩, ?_⟩
    by_cases hC : i ∈ σ.C (σ.run π)
    · exact .inl (hs _ i hC)
    refine .inr ⟨(g.held i d o h).2.1.resolve_left hC, fun y a j s hx hy => ?_⟩
    obtain ⟨ρ, rfl, h1⟩ := (counts_cases hi (by rw [hr _ e]; decide) (hX _ _ hx)).2.resolve_left hC
    obtain ⟨-, h2, h3⟩ := hi.log _ _ _ h1
    have h4 : (w.attempt π, (σ.mem π).joins) = σ.run ρ := by
      simp only [context, e] at h2
      exact Ctx.run.inj h2
    rw [h4]
    exact (h3 j s.1 s.2 hy).1
  · exact echo_shift
  · refine coin_step_shift fun m' y h => ?_
    have hm : m' = { σ.mem π with last := some .coin, passed := true } := by
      unfold coin at h
      split_ifs at h
      all_goals exact (congrArg Prod.fst (Option.some.inj h)).symm
    subst hm
    exact (hq _ y (ho.trans h)).1 rfl
  · refine spread_shift hw hδ (g.dealers (by rw [hr _ e]; decide)) fun m' y h => (hq _ y (ho.trans h)).2 ?_
    unfold spread at h
    obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    exact (congrArg (·.1.last) h).symm
  · exact gather_shift
  · exact show_shift
  · rfl

theorem step_shift (hw : w.Ok N B ε η) (hδ : Shape δ) {x : w.Call} (hi : Inv z σ) (hi' : Inv z (step z σ rule x))
    (hs : ∀ r, ∀ i ∈ σ.C r, ∀ y, δ r i y = 0) (hq : Quiet z σ δ x) :
    step (shiftZ z δ) (shiftS σ δ) rule x = shiftS (step z σ rule x) δ := by
  cases x with
  | round π x =>
    have h := out_shift hw hδ hi hi' hs hq
    rcases e : out z σ π x with _ | ⟨m, y⟩
    · rw [e] at h
      simp only [step, e, show out (shiftZ z δ) (shiftS σ δ) π x = none from h]
    · rw [e] at h
      rw [step_round e, step_round (show out (shiftZ z δ) (shiftS σ δ) π x = some (shiftM (own δ π m) m, y) from h)]
      have : Function.update (shiftS σ δ).mem π (shiftM (own δ π m) m) = fun ρ =>
          shiftM (own δ ρ (Function.update σ.mem π m ρ)) (Function.update σ.mem π m ρ) := by
        funext ρ
        by_cases hρ : ρ = π
        · subst hρ
          simp only [Function.update_self]
        · simp only [Function.update_of_ne hρ]
          rfl
      rw [this]
      rfl
  | fix t =>
    simp only [step]
    rw [apply_ite (shiftS · δ)]
    rfl
  | _ => rfl

theorem spares_at (hs : Spares δ (bookAfter rule xs)) (h : ys <:+ xs) :
    Spares δ (after rule z ys).book := by
  have l := le_after (rule := rule) (z := z) h
  rw [← book_after (z := z)] at hs
  exact ⟨fun r i hi => hs.dealer r i (exposedIn_mono l.exposed hi),
    fun r i hi => hs.holder r i (exposedIn_mono l.exposed hi),
    fun r i hi => hs.tail r i (exposedIn_mono l.exposedTail hi)⟩

/-- The states move with the shift. -/
theorem after_shift (hw : w.Ok N B ε η) (hδ : Shape δ) (hs : Spares δ (bookAfter rule xs))
    (hq : ∀ x ys, x :: ys <:+ xs → Quiet z (after rule z ys) δ x) :
    after rule (shiftZ z δ) xs = shiftS (after rule z xs) δ := by
  suffices h : ∀ ys, ys <:+ xs → after rule (shiftZ z δ) ys = shiftS (after rule z ys) δ from h xs List.suffix_rfl
  intro ys
  induction ys with
  | nil => exact fun _ => rfl
  | cons x ys ih =>
    intro h
    have h' := (List.suffix_cons x ys).trans h
    rw [after_cons, after_cons, ih h']
    exact step_shift hw hδ (inv_after hw) (inv_after (xs := x :: ys) hw) (spares_at hs h').dealer (hq x ys h)

/-- The shift spares the point under an open ciphertext of a dealing. -/
theorem spared_of_open (hi : Inv z σ) (hs : Spares δ σ.book) {i j : F} {κ : K} (hl : w.Live r i)
    (hc : ∃ c, w.dealt r i j = some (c, κ)) (h : ¬ HidesStream σ r i j κ) : δ r i j = 0 := by
  by_contra hn
  refine h ⟨(mem_filter.1 hl.1).2, hc, fun a => hn (hs.dealer r i a j), fun a => hn (hs.holder r j a i), ?_⟩
  rintro ⟨π, y, -, h1, h2⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h2
  obtain ⟨-, e, h3⟩ := hi.log π _ _ h1
  cases Ctx.run.inj e
  exact hn (hs.holder _ _ (h3 j a.1 a.2 ha).2 i)

/-- The answers stay, but those that read a moved pad or P_v(0). -/
theorem rep_shift (hw : w.Ok N B ε η) (hδ : Shape δ) (hs : Spares δ (bookAfter rule xs))
    (hq : ∀ x ys, x :: ys <:+ xs → Quiet z (after rule z ys) δ x) (real : Bool) {x : w.Call} (hx : x :: ys <:+ xs)
    (hpad : ∀ r v j h κ, x = .hashPad r v j h κ → j ∈ p.committee r.1 → κ = trueKey z r v j h → (δ r j h).1 v = 0)
    (hval : ¬ (x matches .tail .. | .testSeed .. | .testTail .. | .tailPoint ..)) :
    rep rule real (shiftZ z δ) ys x = rep rule real z ys x := by
  have h' := (List.suffix_cons x ys).trans hx
  have sh : ∀ zs, zs <:+ xs → after rule (shiftZ z δ) zs = shiftS (after rule z zs) δ := fun zs h =>
    after_shift hw hδ (book_after (z := z) ▸ spares_at hs h) fun x ys h2 => hq x ys (h2.trans h)
  have hi : Inv z (after rule z ys) := inv_after hw
  have hi' : Inv z (after rule z (x :: ys)) := inv_after hw
  have sp := spares_at (z := z) hs h'
  have qx := hq x ys hx
  unfold rep
  rw [sh _ h', sh _ hx]
  rw [after_cons] at hi'
  generalize after rule z (x :: ys) = σ'
  generalize after rule z ys = σ at *
  cases x with
  | hashPad r v j h κ =>
    show z.pad r v j h κ + (if j ∈ p.committee r.1 ∧ κ = trueKey z r v j h then (δ r j h).1 v else 0) = z.pad r v j h κ
    split_ifs with hc
    · rw [hpad r v j h κ rfl hc.1 hc.2, add_zero]
    · rw [add_zero]
  | hashStream r i j κ =>
    refine if_ctx_congr Iff.rfl (fun _ => rfl) fun ho => congrArg some ?_
    rw [stream_shift]
    split_ifs with hc
    · simp only [moved, spared_of_open hi sp hc.1 hc.2 ho, map_zero, neg_zero, Prod.mk_zero_zero, add_zero]
    · rw [add_zero]
  | coins r i =>
    refine if_ctx_congr Iff.rfl (fun ho => congrArg some ?_) fun _ => rfl
    show (z.part r i + if w.Live r i then (δ r i 0).2 else 0,
      z.blind r i - if w.Live r i then w.base.check _ (δ r i 0) else 0) = _
    simp only [sp.dealer r i ho 0, Prod.snd_zero, map_zero, ite_self, add_zero, sub_zero]
  | memory π =>
    refine if_ctx_congr Iff.rfl (fun ho => congrArg some ?_) fun _ => rfl
    by_cases hr : (σ.mem π).rank < 3
    · exact shiftM_none ((hi.good π).held0 hr)
    · have hC := (At.mem_C hw hi (ρ := π) ⟨rfl, rfl, by omega⟩).2 ho
      show shiftM _ (σ.mem π) = _
      simp only [shiftM, sp.holder _ _ hC, add_zero, Option.map_id']
  | carry π =>
    refine if_ctx_congr Iff.rfl (fun ho => ?_) fun _ => rfl
    show carry w.plan (w.env (shiftZ z δ) π) (shiftM (own δ π (σ.mem π)) (σ.mem π)) = _
    unfold carry
    rw [whole_shift]
    refine if_ctx_congr Iff.rfl (fun hc => congrArg some (funext fun v => ?_)) fun _ => rfl
    have hr := (hi.good π).passed.1 hc.1
    have hC := (At.mem_tail hw hi (ρ := π) ⟨rfl, rfl, by omega⟩).2 ho
    rw [column_own hw hδ hc.2 ((hi.good π).dealers (by omega))]
    exact (congrArg (_ + ·) (sp.tail _ _ hC v)).trans (add_zero _)
  | standing r j =>
    have : (kept (shiftZ z δ) (shiftS σ δ) r j).isSome = (kept z σ r j).isSome := by
      unfold kept
      rcases (r.2 j).bind (·.2.getLeft?) with _ | π
      · rfl
      show (if (w.attempt π, (σ.mem π).joins) = r ∧ w.point π = j then carry w.plan (w.env (shiftZ z δ) π)
        (shiftM (own δ π (σ.mem π)) (σ.mem π)) else none).isSome = (ite _ _ _ : Option _).isSome
      split_ifs
      · unfold carry
        rw [whole_shift]
        show (if (σ.mem π).passed ∧ _ then _ else _ : Option _).isSome = _
        by_cases a : (σ.mem π).passed ∧ Whole (w.env z π) (σ.mem π) <;> simp [a]
      · rfl
    simp only [reply, this]
    rfl
  | round π x =>
    show (out (shiftZ z δ) (shiftS σ δ) π x).map (·.2) = (out z σ π x).map (·.2)
    rw [out_shift hw hδ hi hi' sp.dealer qx, lift, Option.map_map]
    rfl
  | tail => exact absurd rfl hval
  | testSeed => exact absurd rfl hval
  | testTail => exact absurd rfl hval
  | tailPoint => exact absurd rfl hval
  | _ => rfl

theorem held_shift {i : F} {d : Dealing (F := F) w.τ} {y : p.Row} : ((shiftS σ δ).mem π).held i = some (d, some y) ↔
    ∃ y', (σ.mem π).held i = some (d, some y') ∧ y = y' + δ (σ.run π) i (w.point π) := by
  show ((σ.mem π).held i).map _ = _ ↔ _
  rcases (σ.mem π).held i with _ | ⟨d', _ | y'⟩
  · simp only [Option.map_none, reduceCtorEq, false_and, exists_false]
  · simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and,
      exists_false]
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨y', ⟨h.1, rfl⟩, h.2.symm⟩, fun ⟨_, h, e⟩ => ⟨h.1, by rw [e, h.2]⟩⟩

theorem fit_shift (hδ : Shape δ) (hf : Fit σ) : Fit (shiftS σ δ) := by
  intro r i d
  obtain ⟨c, hc⟩ := hf r i d
  obtain ⟨c', hc'⟩ := hδ.deg r i
  refine ⟨c + c', fun π y hr hy => ?_⟩
  obtain ⟨y', h1, rfl⟩ := held_shift.1 hy
  rw [hc π y' hr h1, show σ.run π = r from hr, hc']
  simp only [at', Pi.add_apply, smul_add, sum_add_distrib]

theorem truth_shift (hi : Inv z σ) (hδ : Shape δ) (hf : Fit σ) (hs : Settled r σ D) {i : F} (h : (D.1 i).isSome)
    (x : F) : truth (shiftS σ δ) r D i x = truth σ r D i x + δ r i x := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨-, J, hJ, hh⟩ := hs.2 i d hd
  refine congrFun (poly_ext (poly_truth i) ((poly_truth i).add (hδ.deg r i)) hJ fun j hj => ?_) x
  obtain ⟨ρ, y, a, hy⟩ := hh j hj
  rw [truth_held hf a (a.joins hi) hd hy, truth_held (σ := shiftS σ δ) (fit_shift hδ hf) a (a.joins hi) hd
    (held_shift.2 ⟨y, hy, rfl⟩), a.1, a.2.1]

theorem column_shift (hw : w.Ok N B ε η) (hi : Inv z σ) (hδ : Shape δ) (hf : Fit σ) (hs : Settled r σ D) (j x : F) :
    column (shiftS σ δ) r D j x = column σ r D j x + (δ r j x).1 := by
  obtain ⟨h1, h2⟩ := hw.low _ _ hs.1
  rw [← through_poly (hδ.lin r x) h2.ge j]
  refine Eq.trans ?_ (through_add _ _ _ j)
  exact through_congr (fun i hm => congrArg Prod.fst (truth_shift hi hδ hf hs (mem_filter.1 (h1 hm)).2 x)) j

theorem coin_shift (hw : w.Ok N B ε η) (hi : Inv z σ) (hδ : Shape δ) (hf : Fit σ) (hs : Settled r σ D) :
    (trueTable (shiftS σ δ) r D).coin = (trueTable σ r D).coin + ∑ i ∈ dom (p := p) r.1 D.1, (δ r i 0).2 := by
  show ∑ i ∈ dom (p := p) r.1 D.1, (truth (shiftS σ δ) r D i 0).2 =
    ∑ i ∈ dom (p := p) r.1 D.1, (truth σ r D i 0).2 + _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hm => congrArg Prod.snd (truth_shift hi hδ hf hs (mem_filter.1 hm).2 0)
end Seed.Session.Frame
