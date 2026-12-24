import MoulinCores.Proof.Wire.Plan
import MoulinCores.Proof.Cells
import Common.Ladder.Proof.Published

/-! # The pads of a label, drawn pair by pair -/
noncomputable section
namespace MoulinCores.Wire.Pads
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} (R : Rings p) {α β : Type}
attribute [-instance] instDecidableEqSum

theorem ro_eq {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    ro ν z T = ((T z).elim (ν z) .pure).map fun v => (v, update T z (some v)) := by
  rcases h : T z with _ | v
  · exact ro_none ν h
  · rw [ro_some ν h, Option.elim_some, PMF.pure_map, ← h, update_eq_self]
theorem coupled_and {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') {P : β → Prop} (h : ∀ b ∈ μ'.support, P b) :
    Coupled (fun a b => Rel a b ∧ P b) 1 0 μ μ' := fun F F' h1 hF => by
  rw [mean_congr μ' (g := F') (g' := fun b => if P b then F' b else 1) fun b hb => (if_pos (h b hb)).symm]
  refine c F _ h1 fun a b r => ?_
  split_ifs with e
  exacts [hF a b ⟨r, e⟩, h1 a]
theorem mean_unif_update {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [Nonempty M] (s : S) (g : (S → M) → ℝ≥0∞) :
    mean (unif M) (fun v => mean (unif (S → M)) fun ω => g (update ω s v)) = mean (unif (S → M)) g := by
  let e : Equiv.Perm (M × (S → M)) := Involutive.toPerm (fun x => (x.2 s, update x.2 s x.1)) fun x => by simp
  have := mean_unif_equiv e fun x => g x.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact this.trans (mean_const (unif M) (mean (unif (S → M)) g))

instance (l : Label) : Fintype (l.Msg R) := match l with | .top .. | .stage .. | .release .. => inferInstance
abbrev Z := Bytes ⊕ Table R
abbrev V : Z R → Type := Two (fun _ => Out) Table.Val
def ν : (z : Z R) → PMF (V R z) | .inl _ => unif Out | .inr z => z.law
abbrev Z' := Z R ⊕ Label × Sym2 p.Party
abbrev V' : Z' R → Type := Two (V R) fun c => c.1.Msg R
def ν' : (z : Z' R) → PMF (V' R z) | .inl z => ν R z | .inr c => unif (c.1.Msg R)
theorem law_pads (l : Label) : ν R (.inr (.pads l)) = unif (Sym2 p.Party → l.Msg R) := by
  cases l <;> exact congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)

variable {R}
def up (z : Z R) : Prog (Z' R) (V' R) (V R z) := call (R := V' R) (.inl z)
/-- Reads the pads of some pairs. -/
def readList (l : Label) : List (Sym2 p.Party) → Prog (Z' R) (V' R) (Sym2 p.Party → l.Msg R)
  | [] => pure 0
  | s :: ss => do let v : l.Msg R ← call (R := V' R) (.inr (l, s)); let w ← readList l ss; pure (update w s v)
def split : (z : Z R) → Prog (Z' R) (V' R) (V R z)
  | .inr (.pads l) => readList l univ.toList
  | .inl x => up (.inl x)
  | .inr (.hash z) => up (.inr (.hash z))
  | .inr (.secrets a v) => up (.inr (.secrets a v))

/-- The table after these reads, where `ω` gives the new values. -/
def fill (l : Label) (ω : Sym2 p.Party → l.Msg R) : List (Sym2 p.Party) → Tab (V' R) → Tab (V' R)
  | [], T => T
  | s :: ss, T => fill l ω ss (update T (.inr (l, s)) (some ((T (.inr (l, s))).getD (ω s))))
theorem fill_other (l : Label) (ω) (ss : List (Sym2 p.Party)) (T : Tab (V' R)) {z : Z' R} (h : ∀ s ∈ ss, z ≠ .inr (l, s)) :
    fill l ω ss T z = T z := by
  induction ss generalizing T with
  | nil => rfl
  | cons s ss ih => rw [fill, ih _ fun s' m => h s' (List.mem_cons_of_mem _ m), update_of_ne (h s List.mem_cons_self)]
theorem fill_cell (l : Label) (ω) (ss : List (Sym2 p.Party)) (T : Tab (V' R)) (s : Sym2 p.Party) :
    fill l ω ss T (.inr (l, s)) = if s ∈ ss then some ((T (.inr (l, s))).getD (ω s)) else T (.inr (l, s)) := by
  induction ss generalizing T with
  | nil => rfl
  | cons s' ss ih =>
    rw [fill, ih]
    by_cases e : s = s'
    · subst e; simp
    · rw [update_of_ne (by simpa using e)]; simp [e]
theorem fill_congr (l : Label) {ω ω'} (ss : List (Sym2 p.Party)) (T : Tab (V' R)) (h : ∀ s, T (.inr (l, s)) = none → ω s = ω' s) :
    fill l ω ss T = fill l ω' ss T := by
  funext z
  by_cases e : ∃ s, z = .inr (l, s)
  · obtain ⟨s, rfl⟩ := e
    rw [fill_cell, fill_cell]
    rcases k : T (.inr (l, s)) with _ | v
    · rw [h s k]
    · rfl
  · rw [fill_other, fill_other] <;> exact fun s _ k => e ⟨s, k⟩
/-- The values that these reads give. -/
def got (l : Label) (ω : Sym2 p.Party → l.Msg R) (ss : List (Sym2 p.Party)) (T : Tab (V' R)) (s : Sym2 p.Party) : l.Msg R :=
  if s ∈ ss then (T (.inr (l, s))).getD (ω s) else 0
theorem read_law (l : Label) (ss : List (Sym2 p.Party)) (T : Tab (V' R)) :
    lawWith (ro (ν' R)) (readList l ss) T = (unif (Sym2 p.Party → l.Msg R)).map fun ω => (got l ω ss T, fill l ω ss T) := by
  induction ss generalizing T with
  | nil => exact ext_mean fun g => by rw [mean_map]; exact (mean_pure _ _).trans (mean_const _ _).symm
  | cons s ss ih =>
    refine ext_mean fun g => ?_
    have step (v : l.Msg R) (T₁ : Tab (V' R)) (e : T₁ = update T (.inr (l, s)) (some v)) (ω : Sym2 p.Party → l.Msg R)
        (hv : (T (.inr (l, s))).getD (ω s) = v) (ω' : Sym2 p.Party → l.Msg R) (h : ∀ s', s' ≠ s → ω' s' = ω s') :
        (update (got l ω' ss T₁) s v, fill l ω' ss T₁) = (got l ω (s :: ss) T, fill l ω (s :: ss) T) := by
      refine Prod.ext (funext fun s' => ?_) ?_
      · by_cases k : s' = s
        · subst k; simp [got, hv]
        · simp only [update_of_ne k, got, e, List.mem_cons, k, false_or, h s' k]
          rw [update_of_ne (by simpa using k)]
      · rw [fill, hv, ← e]
        refine fill_congr l ss T₁ fun s' k => h s' ?_
        rintro rfl; simp [e] at k
    rw [readList, mean_lawWith_call_seq, ro_eq, mean_map, mean_map]
    simp only [mean_lawWith_seq, ih, mean_map, mean_lawWith_pure]
    rcases k : T (.inr (l, s)) with _ | v
    · refine Eq.trans ?_ (mean_unif_update s fun ω => g (got l ω (s :: ss) T, fill l ω (s :: ss) T))
      refine mean_congr _ fun v _ => mean_congr _ fun ω _ => congrArg g (step v _ rfl _ (by simp [k]) ω fun s' e => ?_)
      rw [update_of_ne e]
    · rw [Option.elim_some, mean_pure]
      exact mean_congr _ fun ω _ => congrArg g (step v _ rfl ω (by simp [k]) ω fun _ _ => rfl)

/-! ## A whole table, or its pairs -/
def Whole (T : Tab (V R)) (T' : Tab (V' R)) : Prop := (∀ z, (∀ l, z ≠ .inr (.pads l)) → T' (.inl z) = T z) ∧
  ∀ l s, T' (.inr (l, s)) = (T (.inr (.pads l))).map (· s)
theorem whole_up {T T'} (h : Whole T T') {z : Z R} (hz : ∀ l, z ≠ .inr (.pads l)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Whole r.2 r'.2) 1 0 (ro (ν R) z T) (lawWith (ro (ν' R)) (up z) T') := by
  rw [up, lawWith_call, ro_eq, ro_eq, h.1 z hz]
  refine coupled_maps _ fun v _ => ⟨rfl, fun y hy => ?_, fun l s => ?_⟩
  · by_cases e : y = z
    · subst e; simp
    · dsimp only; rw [update_of_ne e, update_of_ne (by simpa using e), h.1 y hy]
  · dsimp only; rw [update_of_ne (by simp), update_of_ne (hz l).symm, h.2]
theorem whole_sim : Sim Whole (ro (ν R)) fun z T' => lawWith (ro (ν' R)) (split z) T' := fun z T T' h => by
  rcases z with x | z | l | ⟨a, v⟩
  · exact whole_up h (by simp)
  · exact whole_up h (by simp)
  · dsimp only [split]
    rw [read_law, ro_eq]
    have rel (w ω : Sym2 p.Party → l.Msg R) (e : ∀ s, (T' (.inr (l, s))).getD (ω s) = w s) :
        w = got l ω univ.toList T' ∧ Whole (update T (.inr (.pads l)) (some w)) (fill l ω univ.toList T') := by
      refine ⟨funext fun s => by simp [got, e], fun y hy => ?_, fun l' s => ?_⟩
      · rw [fill_other _ _ _ _ (by simp), update_of_ne (hy l), h.1 y hy]
      · by_cases k : l' = l
        · subst k; rw [fill_cell]; simp [e]
        · rw [fill_other _ _ _ _ (by simp [k]), update_of_ne (by simp [k]), h.2]
    rcases k : T (.inr (.pads l)) with _ | w
    · rw [Option.elim_none, law_pads]
      exact coupled_maps _ fun ω _ => rel ω ω fun s => by rw [h.2, k]; rfl
    · rw [Option.elim_some, PMF.pure_map]
      exact coupled_right _ fun ω _ => Coupled.pure (rel w ω fun s => by rw [h.2, k]; rfl)
  · exact whole_up h (by simp)
theorem under_split {Q σ : Type} {A : Q → Type} (k : (x : Q) → σ → Prog (Z R) (V R) (A x × σ)) (s : σ) :
    Under (under (ro (ν R)) k) (s, fun _ => none) (under (ro (ν' R)) fun x s => (k x s).via split) (s, fun _ => none) := fun _ D F h1 => by
  have := whole_sim.run (D.serve k s) (s := fun _ => none) (t := fun _ => none) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (fun r => F r.1.1) (fun r => F r.1.1) (fun _ => h1 _) fun _ _ e => by rw [e.1]
  rwa [← lawWith_via, via_serve, mean_lawWith_serve, mean_lawWith_serve, one_mul, add_zero] at this

/-- Pads that are not read may stay undrawn. -/
theorem blur_read (l : Label) (P : Sym2 p.Party → Prop) (ss : List (Sym2 p.Party)) (f : (Sym2 p.Party → l.Msg R) → Prog (Z' R) (V' R) α)
    (hf : ∀ w w', (∀ s, P s → w s = w' s) → f w = f w') :
    Blur (ν' R) (readList l ss >>= f) (readList l (ss.filter fun s => decide (P s)) >>= f) := by
  induction ss generalizing f with
  | nil => exact .refl _
  | cons s ss ih =>
    by_cases k : P s
    · rw [List.filter_cons_of_pos (by simpa using k)]
      simp only [readList, bind_assoc, pure_bind]
      refine Blur.right _ fun v => ih _ fun w w' e => hf _ _ fun s' h => ?_
      by_cases a : s' = s
      · subst a; simp
      · simp [update_of_ne a, e s' h]
    · rw [List.filter_cons_of_neg (by simpa using k)]
      simp only [readList, bind_assoc, pure_bind]
      have e (v : l.Msg R) : (readList l ss >>= fun w => f (update w s v)) = readList l ss >>= f :=
        congrArg _ (funext fun w => hf _ _ fun s' h => update_of_ne (by rintro rfl; exact k h) _ _)
      simp only [e]
      exact (Blur.drop _ _).trans (ih f hf)

/-! ## Code that reads no pad -/
def Lifted (T₀ : Tab (V R)) (T₀' T' : Tab (V' R)) (T : Tab (V R)) : Prop :=
  (∀ z, T' (.inl z) = T z) ∧ (∀ c, T' (.inr c) = T₀' (.inr c)) ∧ ∀ z v, T₀ z = some v → T z = some v
theorem lift (q : Prog (Z R) (V R) α) {T : Tab (V R)} {T' : Tab (V' R)} (h : ∀ z, T' (.inl z) = T z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Lifted T T' r.2 r'.2) 1 0 (lawWith (ro (ν' R)) (q.via up) T') (lawWith (ro (ν R)) q T) := by
  rw [lawWith_via]
  refine Sim.run (Rel := Lifted T T') (fun z U' U k => ?_) q ⟨h, fun _ => rfl, fun _ _ e => e⟩
  rw [up, lawWith_call, ro_eq, ro_eq, k.1 z]
  refine coupled_maps _ fun v hv => ⟨rfl, fun y => ?_, fun c => ?_, fun y w e => ?_⟩
  · by_cases e : y = z
    · subst e; simp
    · dsimp only; rw [update_of_ne e, update_of_ne (by simpa using e), k.1 y]
  · dsimp only; rw [update_of_ne (by simp), k.2.1]
  · by_cases a : y = z
    · subst a
      rw [k.2.2 y w e] at hv
      simpa using hv
    · dsimp only; rw [update_of_ne a, k.2.2 y w e]

/-- The host of `run`. -/
def host (h : Host R) : (x : Bytes ⊕ Post R) → Board R → Prog (Z R) (V R) (Two (fun _ => Out) Post.Reply x × Board R)
  | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, B => h x B
theorem pr_run (h : Host R) (D : Caller R Prop) :
    Pr (run h D) = (mean (lawWith (under (ro (ν R)) (host h)) D ({}, fun _ => none)) fun r => ind r.1).toReal := by
  have e₀ : run h D = Prod.fst <$> aside Table.law (D.serve (host h) {}) :=
    congrArg (fun k : (x : Bytes ⊕ Post R) → Board R → Prog (Z R) (V R) (Two (fun _ => Out) Post.Reply x × Board R) =>
      Prod.fst <$> aside Table.law (D.serve k ({} : Board R))) (funext fun x => funext fun B => by cases x <;> rfl)
  have e : run h D = aside Table.law (Prod.fst <$> D.serve (host h) {}) := by
    rw [e₀]; simp only [aside, serve_map, Functor.map_map]
  have n : (World.romWith (Table.law (R := R))).env = Env.random (ν R) := congrArg Env.random (funext fun c => by cases c <;> rfl)
  refine ((congrArg Pr e).trans ((World.rom_pr _).symm.trans (Ladder.pr_aside _ _).symm)).trans ?_
  refine (congrArg (fun E : Env (Z R) (V R) => E.Pr (Prod.fst <$> D.serve (host h) {})) n).trans ?_
  rw [Env.pr_eq_mean]
  refine congrArg _ ((mean_pure _ _).trans ?_)
  show mean (lawWith (ro (ν R)) (Prod.fst <$> D.serve (host h) {}) (fun _ => none : Tab (V R))) (fun r => ind r.1) = _
  rw [mean_lawWith_map, mean_lawWith_serve]

end MoulinCores.Wire.Pads
