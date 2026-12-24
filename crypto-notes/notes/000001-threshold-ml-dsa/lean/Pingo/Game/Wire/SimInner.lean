import Pingo.Game.Wire.Sim

/-! # Pingo: under fresh draws, the mirror answers a call of the inner game as the true game does -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold
variable {Γ : Family} {α β : Type}

/-- The piece changes the state of the true game alone, as `y` does. -/
def Lifts (x : M Γ α) (y : Truth Γ → Common.P (α × Truth Γ)) : Prop :=
  ∀ s, (up x s).Same ((fun r => (r.1, { s with truth := r.2 })) <$> y s.truth)

theorem up_mint_bind {z : Ora Γ} (h : ¬ IsFips z) (f : z.Ans → M Γ α) (s) :
    up (M.mint z >>= f) s = .draw (lawOf z) fun a => up (f a) s := by rw [up_bind, up_mint h]; rfl
theorem up_draw_bind (p : PMF β) (f : β → M Γ α) (s) : up (M.draw p >>= f) s = .draw p fun a => up (f a) s := rfl
theorem lifts_covering (L : Layout Γ) (ct j i) : Lifts (M.covering L ct j i) (covering ct j i) := fun s => by
  rw [M.covering, up_get, covering]
  dsimp only
  cases s.truth.cover ct j i with
  | some u => exact .refl _
  | none =>
    refine .of_eq ((up_mint_bind ?_ _ _).trans rfl)
    rintro ⟨_, ⟨⟩⟩

/-- A list of draws from one distribution is one draw of a list. -/
theorem up_draws (μ : PMF α) (l : List β) {f : β → M Γ α} (h : ∀ b s, up (f b) s = (·, s) <$> sample μ) (s) :
    (up (l.mapM f) s).Same ((·, s) <$> sample (l.mapM fun _ => μ)) := by
  induction l with
  | nil => exact (Prog.Same.sample_pure [] fun a => pure (a, s)).symm
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, up_bind, h, bind_map_left]
    refine .trans ?_ (Prog.Same.sample_bind μ _ _).symm
    refine .right _ fun v => ?_
    rw [up_bind]
    refine (ih.left _).trans ?_
    rw [bind_map_left]
    refine .trans ?_ (Prog.Same.sample_bind _ _ _).symm
    exact .right _ fun w => (Prog.Same.sample_pure (v :: w) fun a => pure (a, s)).symm
theorem mapM_const (μ : PMF α) (l : List β) : (l.mapM fun _ => μ) = (each l.length fun _ => μ).map List.ofFn := by
  induction l with
  | nil => exact (PMF.pure_map (List.ofFn (n := 0)) Fin.elim0).symm
  | cons a l ih =>
    rw [List.mapM_cons, ih]
    exact ext_mean fun g => by simp [each_succ, List.ofFn_succ]
theorem draws_unif {n : ℕ} [Fintype α] [Nonempty α] [i : Fintype (Fin n → α)] (d : α) :
    ((List.finRange n).mapM fun _ => unif α).map (fun v (i : Fin n) => v.getD i d) = unif (Fin n → α) := by
  have (m) (e : m = n) : ((each m fun _ => unif α).map List.ofFn).map (fun v (i : Fin n) => v.getD i d) = unif (Fin n → α) := by
    subst e
    rw [PMF.map_comp, ← unif_pi]
    convert PMF.map_id _
    funext v i; simp
  rw [mapM_const]; exact this _ List.length_finRange

variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part)
theorem lifts_truth (l : Ledger Γ) (x : Inner Γ) : Lifts (M.truth C key part l x) (truth C key part l x) := by
  have rest (s : Mir Γ) : (up (fun s => (fun r => (r.1, { s with truth := r.2 })) <$>
      (truth C key part l x s.truth).via fun y => call (Cal.fips y)) s).Same
      ((fun r => (r.1, { s with truth := r.2 })) <$> truth C key part l x s.truth) := .of_eq (by
    rw [up, via_map, via_via]
    exact congrArg _ ((congrArg (Prog.via · _) (funext fun y => via_call _ _)).trans (via_self _)))
  cases x
  case toss pid b k x =>
    intro s
    rw [M.truth, up_book, up_bind]
    refine ((up_draws (unif Γ.tw.W) _ (fun i s => ?_) s).left _).trans ?_
    · by_cases e : i ∈ C ∧ ∃ L ∈ l.layout pid, ∃ p, L.S p = i
      · refine (congrArg (up · s) (if_pos e)).trans (up_mint ?_ s)
        rintro ⟨_, ⟨⟩⟩
      · exact congrArg (up · s) (if_neg e)
    · rw [bind_map_left, truth, ← draws_unif (Classical.arbitrary _)]
      exact (Prog.Same.sample_map _ (fun v (i : Party Γ) => List.getD v i (Classical.arbitrary Γ.tw.W)) fun a => pure (a, s)).symm
  case cells pid b k j w =>
    intro s
    rw [M.truth, up_get, truth]
    dsimp only
    cases (l.layout pid).bind fun L => (s.truth.att pid b k j).map (L, ·) with
    | none => exact .refl _
    | some y =>
      refine .of_eq ((up_draw_bind _ _ _).trans (congrArg (Prog.draw _) (funext fun r => ?_)))
      refine (up_mint_bind ?_ _ _).trans rfl
      rintro ⟨_, ⟨⟩⟩
  case gate ct j i =>
    intro s
    rw [M.truth, truth]
    cases l.place ct with
    | none => exact .refl _
    | some y =>
      refine .trans (.of_eq ((up_get _ _).trans (up_map _ _ _))) (((lifts_covering _ ct j i s).map _).trans (.of_eq ?_))
      simp only [Functor.map_map, Option.elim]
  case reply ct j known =>
    intro s
    rw [M.truth, truth]
    cases l.place ct with
    | none => exact .refl _
    | some y =>
      obtain ⟨pid, b, L⟩ := y
      simp only [Option.elim, up_get]
      generalize s.truth.sd pid b j + known = r
      generalize List.finRange Γ.row.T = v
      induction v generalizing r s with
      | nil => exact .refl _
      | cons p v ih =>
        rw [List.foldlM_cons, List.foldlM_cons, up_bind, map_bind]
        split
        · rw [up_map, bind_map_left, bind_map_left]
          refine ((lifts_covering L ct p j s).left _).trans ?_
          rw [bind_map_left]
          exact .right _ fun u => ih _ _
        · exact ih _ _
  case respond vw j =>
    intro s
    rw [M.truth, truth]
    cases (l.scene vw).bind fun x => (l.place x.ct).map (x, ·) with
    | none => exact .refl _
    | some y =>
      obtain ⟨x, pid, b, L⟩ := y
      simp only [Option.elim, up_get]
      split
      · refine .of_eq ((up_mint_bind ?_ _ _).trans rfl)
        rintro ⟨_, ⟨⟩⟩
      · exact .refl _
  all_goals exact rest

variable {C key part}
theorem Sim.inner (x : Inner Γ) : Sim C key part (M.inner C key part x) (inner x) := fun s => by
  have : down C key part (Pingo.inner x) s = (fun r => (r.1, ⟨s.book, r.2.1, r.2.2.1, r.2.2.2⟩)) <$>
      ruled C key part (.inr x) (s.ledger, s.foul, s.truth) := by
    show _ <$> (ruled C key part (.inr x) _ >>= _) = _
    rw [map_bind]; rfl
  rw [this, M.inner, up_get, ruled, guarded]
  split
  · rw [up_bind]
    refine ((lifts_truth C key part _ x s).left _).trans (.of_eq ?_)
    rw [bind_map_left, Functor.map_map]; rfl
  · exact .refl _
end Pingo.Game
