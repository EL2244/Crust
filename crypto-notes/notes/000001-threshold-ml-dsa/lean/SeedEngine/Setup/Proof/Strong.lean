import SeedEngine.Setup.Proof.Goals
/-! The steps for ideal pair keys, joined. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal
variable {G : Setting} {L O α : Type}

/-- A program over a table of its own runs as over a random oracle. -/
theorem lawWith_serve_fetch {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (h : (x : Q) → σ → PMF (R x × σ))
    (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) (s : σ) :
    lawWith h (p.serve (fetch ν) T) s = (lawWith (ro ν) p T).map (·, s) := by
  induction p generalizing T with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw μ k ih => simp only [Prog.serve, lawWith, ih, PMF.map_bind]
  | ask z k ih => simp only [Prog.serve, lawWith_bind, lawWith_fetch, PMF.bind_map, lawWith, PMF.map_bind, comp_def, ih]

/-- The chance of a collision among the inputs of honest runs is at most that of the finder. -/
theorem collide_le {Z : Type} [Nonempty Z] (h : Z → G.Dg) (W : G.State (G.Link O) → Set (Z × Z)) (A : Player G O α) :
    (mean (lawWith mid A (blank G _, fun _ => none)) fun r => ind (Collide h (W r.2.1))).toReal ≤ finds h W A := by
  rw [finds, collision, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  simp only [Env.closed, Env.fixed, mean_pure, pure_bind, mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_map, onTable,
    lawWith_serve_fetch, mean_map, Setting.play, via_serve]
  rw [mean_lawWith_serve]
  refine mean_mono _ fun r _ => ind_mono fun k => ?_
  have e : clash h (W r.2.1) = k.choose := dif_pos k
  exact e ▸ k.choose_spec.2

theorem finds_nonneg {Z : Type} [Nonempty Z] (h : Z → G.Dg) (W : G.State (G.Link O) → Set (Z × Z)) (A : Player G O α) :
    0 ≤ finds h W A := Env.pr_nonneg _ _

/-- A name that a party forms twice comes from a collision or from one salt. -/
theorem repeat_of_twice {s : G.State L} (t : s.Twice) (n : ¬ Named2 s) : Repeat s := by
  obtain ⟨m, m', i, x, x', ne, a, b, e⟩ := t
  obtain rfl : x = x' := by_contra fun k => n (named2_of a b k e)
  have salt {u : G.Run L} (h : u.input = some (i, x)) : saltOf u = some (i, x.2 i) := by
    cases u <;> simp_all [saltOf, Run.input]
  exact ⟨m, m', _, ne, salt a, salt b⟩

/-- The mean over moves by fixed functions is the game with moves by a random function. -/
theorem shift_all (shift : Shift G O) (A : Player G O α) (φ : α → _ → ℝ≥0∞) :
    mean (lawWith mid A (blank G _, fun _ => none)) (fun r => φ r.1 (heads r.2.1)) =
      mean (lawWith mid (movedAll A) (blank G _, fun _ => none)) fun r => φ r.1 (heads r.2.1) := by
  rw [movedAll, aside, mean_lawWith_map]
  refine Eq.trans ?_ (keeps_eager (V := fun _ : G.Dg => G.S → G.K) mid (A.via moving) _ _ fun r => φ r.1 (heads r.2.1)).symm
  exact (mean_const _ _).symm.trans (mean_congr _ fun δ _ => shift α A δ φ)

theorem strong (unhash : Unhash G O) (shift : Shift G O) (follow : Follow G O) (salt : RareSalt G O) (mac : RareMac G O) :
    Strong G O := fun α A E => by
  let P (B : Player G O α) (F : α → G.State (G.Link O) → Prop) :=
    mean (lawWith mid B (blank G _, fun _ => none)) fun r => ind (F r.1 r.2.1)
  let I := mean ((G.ideal O).law A) fun a => ind (E a)
  let F (a : α) (s : G.State (G.Link O)) := E a ∧ ¬ Named2 s ∨ Repeat s
  have h1 : mean (lawWith top A (blank G _, fun _ => none)) (fun r => ind (E r.1 ∨ r.2.1.Twice)) ≤
      P A F + (P A (fun _ s => Named2 s) + (P A (fun _ s => Collide G.hashKey s.keys) + P A fun _ s => Collide G.hashList s.lists)) := by
    refine (unhash α A fun a s => E a ∨ s.Twice).trans ((mean_ind_mono (E' := fun r => F r.1 r.2.1 ∨ Coll r.2.1) _ ?_).trans
      ((mean_ind_or_le ..).trans (add_le_add le_rfl ((mean_ind_or_le ..).trans (add_le_add le_rfl (mean_ind_or_le ..))))))
    rintro r - (k | k)
    · by_cases n : Named2 r.2.1
      · exact .inr (.inl n)
      · exact .inl (k.imp (⟨·, n⟩) (repeat_of_twice · n))
    · exact .inr k
  have h2 : P A F = P (movedAll A) F := shift_all shift A fun a u => ind
    (E a ∧ ¬ Collide G.hashName ({x | ∃ m i, (u m).1 = some (i, x)} ×ˢ {x | ∃ m i, (u m).1 = some (i, x)}) ∨ ∃ m m' y, m ≠ m' ∧ (u m).2 = some y ∧ (u m').2 = some y)
  have h3 : P (movedAll A) F ≤ I + ((Fintype.card G.Id : ℝ≥0∞) ^ 2 / Fintype.card G.Dg + Fintype.card G.Id / Fintype.card G.K) := by
    have s := salt α (movedAll A)
    rw [← mean_flag mid Forges _ _ False fun r => ind (Repeat r.2.1)] at s
    refine (mean_flag mid Forges _ _ False fun r => ind (F r.1 r.2.1)).symm.trans_le ((mean_ind_mono (E' := fun r =>
      (E r.1 ∧ ¬ (Named2 r.2.1.1 ∨ Repeat r.2.1.1 ∨ r.2.2)) ∨ Repeat r.2.1.1 ∨ r.2.2 ∧ ¬ Repeat r.2.1.1) _ ?_).trans
      ((mean_ind_or_le ..).trans (add_le_add (follow α A E) ((mean_ind_or_le ..).trans (add_le_add s (mac α _))))))
    intro r _ k
    dsimp only [F] at k
    tauto
  have nP (B F) : P B F ≠ ⊤ := mean_ind_ne_top _ _
  have nI : I ≠ ⊤ := mean_ind_ne_top _ _
  have n1 : (Fintype.card G.Id : ℝ≥0∞) ^ 2 / Fintype.card G.Dg ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have n2 : (Fintype.card G.Id : ℝ≥0∞) / Fintype.card G.K ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h4 := toReal_le_add (nP _ _) (by simp [nP]) h1
  have h5 := toReal_le_add nI (by simp [n1, n2]) (h2.trans_le h3)
  have add (a b c : α → G.State (G.Link O) → Prop) : (P A a + (P A b + P A c)).toReal =
      (P A a).toReal + ((P A b).toReal + (P A c).toReal) := by
    rw [ENNReal.toReal_add (nP A a) (ENNReal.add_ne_top.2 ⟨nP A b, nP A c⟩), ENNReal.toReal_add (nP A b) (nP A c)]
  replace h4 := h4.trans_eq (congrArg _ (add (fun _ s => Named2 s) (fun _ s => Collide G.hashKey s.keys)
    fun _ s => Collide G.hashList s.lists))
  rw [ENNReal.toReal_add n1 n2] at h5
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h5
  have c1 : (P A fun _ s => Named2 s).toReal ≤ _ := collide_le G.hashName (fun s => s.names ×ˢ s.names) A
  have c2 : (P A fun _ s => Collide G.hashKey s.keys).toReal ≤ _ := collide_le G.hashKey State.keys A
  have c3 : (P A fun _ s => Collide G.hashList s.lists).toReal ≤ _ := collide_le G.hashList State.lists A
  rw [bound]
  linarith

/-- The real world is the game `top`. -/
theorem real_mean (A : Player G O α) (φ : α → ℝ≥0∞) :
    mean ((G.real O).law A) φ = mean (lawWith top A (blank G _, fun _ => none)) fun r => φ r.1 := by
  rw [Env.mean_law]
  exact (mean_map _ _ _).trans (mean_pure _ _)

theorem statDist_of_strong (h : Strong G O) (A : Player G O α) : statDist ((G.real O).law A) ((G.ideal O).law A) ≤ bound A := by
  refine statDist_le_of_events fun E => le_trans ?_ ((h α A (· ∈ E)).trans_eq (by rw [mean_ind_set]))
  rw [← mean_ind_set, real_mean]
  exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun _ _ => .inl)

/-- The claim for ideal pair keys, from its stronger form. -/
theorem realizes_of (h : ∀ (G : Setting), G.Ok → ∀ (O : Type) [Fintype O], Strong G O) : Realizes :=
  fun G ok O _ _ A => statDist_of_strong (h G ok O) A

end SeedEngine.Setup.Proof
