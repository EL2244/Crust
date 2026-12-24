import MoulinCores.Proof.Wire.FirstBoard.Lift

/-! # The pads of a label of the first kind, drawn pair by pair -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Pairs
open Common Common.KeyOnly MoulinCores.Wire.First.Mid.Lift Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β : Type}
attribute [-instance] instDecidableEqSum

/-- The cell of a pair. -/
abbrev at' (l : Label R) (s : Sym2 p.Party) : Z R := .inl (.inr (.pad l s))
theorem law_pads (l : Label R) : ν₀ R (.inr (.pads l)) = unif (Sym2 p.Party → l.Msg) := by
  cases l <;> exact congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)
theorem law_pad (l : Label R) (s) : ν R (at' l s) = unif l.Msg := rfl
/-- Reads the pads of some pairs. -/
def readList (l : Label R) : List (Sym2 p.Party) → Run R (Sym2 p.Party → l.Msg)
  | [] => pure 0
  | s :: ss => do let v : l.Msg ← call (R := V R) (at' l s); let w ← readList l ss; pure (update w s v)
def split : (z : Z₀ R) → Run R (V₀ R z)
  | .inr (.pads l) => readList l univ.toList
  | .inl x => Lift.up (.inl x)
  | .inr (.hash z) => Lift.up (.inr (.hash z))
  | .inr (.hands y) => Lift.up (.inr (.hands y))
  | .inr .tagKeys => Lift.up (.inr .tagKeys)
  | .inr (.blinds n) => Lift.up (.inr (.blinds n))
  | .inr (.screens κ) => Lift.up (.inr (.screens κ))
  | .inr (.keys a v e) => Lift.up (.inr (.keys a v e))

/-- The table after these reads, where `ω` gives the new values. -/
def fill (l : Label R) (ω : Sym2 p.Party → l.Msg) : List (Sym2 p.Party) → Tab (V R) → Tab (V R)
  | [], T => T
  | s :: ss, T => fill l ω ss (update T (at' l s) (some ((T (at' l s)).getD (ω s))))
theorem fill_other (l : Label R) (ω) (ss : List (Sym2 p.Party)) (T : Tab (V R)) {z : Z R} (h : ∀ s ∈ ss, z ≠ at' l s) :
    fill l ω ss T z = T z := by
  induction ss generalizing T with
  | nil => rfl
  | cons s ss ih => rw [fill, ih _ fun s' m => h s' (List.mem_cons_of_mem _ m), update_of_ne (h s List.mem_cons_self)]
theorem fill_cell (l : Label R) (ω) (ss : List (Sym2 p.Party)) (T : Tab (V R)) (s : Sym2 p.Party) :
    fill l ω ss T (at' l s) = if s ∈ ss then some ((T (at' l s)).getD (ω s)) else T (at' l s) := by
  induction ss generalizing T with
  | nil => rfl
  | cons s' ss ih =>
    rw [fill, ih]
    by_cases e : s = s'
    · subst e; simp
    · rw [update_of_ne (by simpa using e)]; simp [e]
theorem fill_congr (l : Label R) {ω ω'} (ss : List (Sym2 p.Party)) (T : Tab (V R)) (h : ∀ s, T (at' l s) = none → ω s = ω' s) :
    fill l ω ss T = fill l ω' ss T := by
  funext z
  by_cases e : ∃ s, z = at' l s
  · obtain ⟨s, rfl⟩ := e
    rw [fill_cell, fill_cell]
    rcases k : T (at' l s) with _ | v
    · rw [h s k]
    · rfl
  · rw [fill_other, fill_other] <;> exact fun s _ k => e ⟨s, k⟩
/-- The values that these reads give. -/
def got (l : Label R) (ω : Sym2 p.Party → l.Msg) (ss : List (Sym2 p.Party)) (T : Tab (V R)) (s : Sym2 p.Party) : l.Msg :=
  if s ∈ ss then (T (at' l s)).getD (ω s) else 0
theorem read_law (l : Label R) (ss : List (Sym2 p.Party)) (T : Tab (V R)) :
    lawWith (ro (ν R)) (readList l ss) T = (unif (Sym2 p.Party → l.Msg)).map fun ω => (got l ω ss T, fill l ω ss T) := by
  induction ss generalizing T with
  | nil => exact ext_mean fun g => by rw [mean_map]; exact (mean_pure _ _).trans (mean_const _ _).symm
  | cons s ss ih =>
    refine ext_mean fun g => ?_
    have step (v : l.Msg) (T₁ : Tab (V R)) (e : T₁ = update T (at' l s) (some v)) (ω : Sym2 p.Party → l.Msg)
        (hv : (T (at' l s)).getD (ω s) = v) (ω' : Sym2 p.Party → l.Msg) (h : ∀ s', s' ≠ s → ω' s' = ω s') :
        (update (got l ω' ss T₁) s v, fill l ω' ss T₁) = (got l ω (s :: ss) T, fill l ω (s :: ss) T) := by
      refine Prod.ext (funext fun s' => ?_) ?_
      · by_cases k : s' = s
        · subst k; simp [got, hv]
        · simp only [update_of_ne k, got, e, List.mem_cons, k, false_or, h s' k]
          rw [update_of_ne (by simpa using k)]
      · rw [fill, hv, ← e]
        refine fill_congr l ss T₁ fun s' k => h s' ?_
        rintro rfl; simp [e] at k
    rw [readList, mean_lawWith_call_seq, Wire.Pads.ro_eq, mean_map, mean_map]
    simp only [mean_lawWith_seq, ih, mean_map, mean_lawWith_pure]
    rcases k : T (at' l s) with _ | v
    · refine Eq.trans ?_ (Wire.Pads.mean_unif_update s fun ω => g (got l ω (s :: ss) T, fill l ω (s :: ss) T))
      refine mean_congr _ fun v _ => mean_congr _ fun ω _ => congrArg g (step v _ rfl _ (by simp [k]) ω fun s' e => ?_)
      rw [update_of_ne e]
    · rw [Option.elim_some, mean_pure]
      exact mean_congr _ fun ω _ => congrArg g (step v _ rfl ω (by simp [k]) ω fun _ _ => rfl)

/-! ## A whole table, or its pairs -/
def Whole (T : Tab (V₀ R)) (T' : Tab (V R)) : Prop := (∀ x, T' (.inl (.inl x)) = T (.inl x)) ∧
  (∀ z, (∀ l, z ≠ .pads l) → T' (.inr z) = T (.inr z)) ∧ ∀ l s, T' (at' l s) = (T (.inr (.pads l))).map (· s)
theorem whole_hash {T T'} (h : Whole (R := R) T T') (x : Bytes) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Whole r.2 r'.2) 1 0 (ro (ν₀ R) (.inl x) T) (lawWith (ro (ν R)) (Lift.up (.inl x)) T') := by
  rw [Lift.up, lawWith_call, Wire.Pads.ro_eq, Wire.Pads.ro_eq, h.1]
  refine coupled_maps _ fun v _ => ⟨rfl, fun y => ?_, fun y hy => ?_, fun l s => ?_⟩
  · by_cases e : y = x
    · subst e; simp
    · dsimp only; rw [update_of_ne (by simpa using e), update_of_ne (by simpa using e), h.1]
  · dsimp only; rw [update_of_ne (by simp), update_of_ne (by simp), h.2.1 y hy]
  · dsimp only; rw [update_of_ne (by simp), update_of_ne (by simp), h.2.2]
theorem whole_up {T T'} (h : Whole (R := R) T T') {z : Table R} (hz : ∀ l, z ≠ .pads l) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Whole r.2 r'.2) 1 0 (ro (ν₀ R) (.inr z) T) (lawWith (ro (ν R)) (Lift.up (.inr z)) T') := by
  rw [Lift.up, lawWith_call, Wire.Pads.ro_eq, Wire.Pads.ro_eq, h.2.1 z hz]
  refine coupled_maps _ fun v _ => ⟨rfl, fun y => ?_, fun y hy => ?_, fun l s => ?_⟩
  · dsimp only; rw [update_of_ne (by simp), update_of_ne (by simp), h.1]
  · by_cases e : y = z
    · subst e; simp
    · dsimp only; rw [update_of_ne (by simpa using e), update_of_ne (by simpa using e), h.2.1 y hy]
  · dsimp only; rw [update_of_ne (by simp), update_of_ne (by simpa using (hz l).symm), h.2.2]
theorem whole_sim : Sim Whole (ro (ν₀ R)) fun z T' => lawWith (ro (ν R)) (split z) T' := fun z T T' h => by
  rcases z with x | z | l | y | _ | n | κ | ⟨a, v, e⟩
  · exact whole_hash h x
  · exact whole_up h (by simp)
  · dsimp only [split]
    rw [read_law, Wire.Pads.ro_eq]
    have rel (w ω : Sym2 p.Party → l.Msg) (e : ∀ s, (T' (at' l s)).getD (ω s) = w s) :
        w = got l ω univ.toList T' ∧ Whole (update T (.inr (.pads l)) (some w)) (fill l ω univ.toList T') := by
      refine ⟨funext fun s => by simp [got, e], fun y => ?_, fun y hy => ?_, fun l' s => ?_⟩
      · rw [fill_other _ _ _ _ (by simp), update_of_ne (by simp), h.1]
      · rw [fill_other _ _ _ _ (by simp), update_of_ne (by simpa using hy l), h.2.1 y hy]
      · by_cases k : l' = l
        · subst k; rw [fill_cell]; simp [e]
        · rw [fill_other _ _ _ _ (by simp [k]), update_of_ne (by simp [k]), h.2.2]
    rcases k : T (.inr (.pads l)) with _ | w
    · rw [Option.elim_none, law_pads]
      exact coupled_maps _ fun ω _ => rel ω ω fun s => by rw [h.2.2, k]; rfl
    · rw [Option.elim_some, PMF.pure_map]
      exact coupled_right _ fun ω _ => Coupled.pure (rel w ω fun s => by rw [h.2.2, k]; rfl)
  all_goals exact whole_up h (by simp)
theorem under_split {Q σ : Type} {A : Q → Type} (k : (x : Q) → σ → Code R (A x × σ)) (s : σ) :
    Under (under (ro (ν₀ R)) k) (s, fun _ => none) (under (ro (ν R)) fun x s => (k x s).via split) (s, fun _ => none) := fun _ D F h1 => by
  have := whole_sim.run (D.serve k s) (s := fun _ => none) (t := fun _ => none) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    (fun r => F r.1.1) (fun r => F r.1.1) (fun _ => h1 _) fun _ _ e => by rw [e.1]
  rwa [← lawWith_via, via_serve, mean_lawWith_serve, mean_lawWith_serve, one_mul, add_zero] at this

/-- Pads that are not read may stay undrawn. -/
theorem blur_read (l : Label R) (P : Sym2 p.Party → Prop) (ss : List (Sym2 p.Party)) (f : (Sym2 p.Party → l.Msg) → Run R α)
    (hf : ∀ w w', (∀ s, P s → w s = w' s) → f w = f w') :
    Blur (ν R) (readList l ss >>= f) (readList l (ss.filter fun s => decide (P s)) >>= f) := by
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
      have e (v : l.Msg) : (readList l ss >>= fun w => f (update w s v)) = readList l ss >>= f :=
        congrArg _ (funext fun w => hf _ _ fun s' h => update_of_ne (by rintro rfl; exact k h) _ _)
      simp only [e]
      exact (Blur.drop _ _).trans (ih f hf)

/-! ## Code that reads no pad of a pair -/
/-- The tables agree on `H` and the oracles of the game. -/
def Agree (T' T : Tab (V R)) : Prop := (∀ x, T' (.inl (.inl x)) = T (.inl (.inl x))) ∧ ∀ z, T' (.inr z) = T (.inr z)
def Lifted (T₀' T₀ T' T : Tab (V R)) : Prop :=
  Agree T' T ∧ (∀ c, T' (.inl (.inr c)) = T₀' (.inl (.inr c))) ∧ ∀ z v, T₀ z = some v → T z = some v
theorem lifted_update {T₀' T₀ T' T : Tab (V R)} (k : Lifted T₀' T₀ T' T) {z : Z R} (hz : ∀ c, z ≠ .inl (.inr c)) {v : V R z}
    (hv : ∀ w, T z = some w → v = w) : Lifted T₀' T₀ (update T' z (some v)) (update T z (some v)) := by
  have both (y : Z R) (e : T' y = T y) : update T' z (some v) y = update T z (some v) y := by
    by_cases a : y = z
    · subst a; simp
    · rw [update_of_ne a, update_of_ne a, e]
  refine ⟨⟨fun x => both _ (k.1.1 x), fun y => both _ (k.1.2 y)⟩, fun c => by rw [update_of_ne (hz c).symm, k.2.1], fun y w e => ?_⟩
  by_cases a : y = z
  · subst a; rw [update_self, hv w (k.2.2 y w e)]
  · rw [update_of_ne a, k.2.2 y w e]
theorem both (q : Code R α) {T' T : Tab (V R)} (h : Agree T' T) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Lifted T' T r.2 r'.2) 1 0 (lawWith (ro (ν R)) (lift q) T') (lawWith (ro (ν R)) (lift q) T) := by
  rw [lift, lawWith_via, lawWith_via]
  refine Sim.run (Rel := Lifted T' T) (fun z U' U k => ?_) q ⟨h, fun _ => rfl, fun _ _ e => e⟩
  have one (y : Z R) (hy : ∀ c, y ≠ .inl (.inr c)) (e : U' y = U y) :
      Coupled (fun r r' => r.1 = r'.1 ∧ Lifted T' T r.2 r'.2) 1 0 (ro (ν R) y U') (ro (ν R) y U) := by
    rw [Wire.Pads.ro_eq, Wire.Pads.ro_eq, e]
    refine coupled_maps _ fun v hv => ⟨rfl, lifted_update k hy fun w e => ?_⟩
    rw [e] at hv; simpa using hv
  rcases z with x | z
  · simpa only [Lift.up, lawWith_call] using one (.inl (.inl x)) (by simp) (k.1.1 x)
  · simpa only [Lift.up, lawWith_call] using one (.inr z) (by simp) (k.1.2 z)

/-! ## Code with no draw -/
section Still
variable {Z : Type} {W : Z → Type} {μ : (z : Z) → PMF (W z)}
/-- The table holds all points that the code calls, and the code gives `a`. -/
def Gives : Prog Z W α → Tab W → α → Prop
  | .ret b, _, a => a = b
  | .draw .., _, _ => False
  | .ask z k, T, a => ∃ v, T z = some v ∧ Gives (k v) T a
def Still : Prog Z W α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ v, Still (k v)
theorem Gives.grow {q : Prog Z W α} {T U : Tab W} {a} (h : Gives q T a) (g : ∀ z v, T z = some v → U z = some v) : Gives q U a := by
  induction q with
  | ret _ => exact h
  | draw => exact h
  | ask z k ih => obtain ⟨v, e, h⟩ := h; exact ⟨v, g _ _ e, ih v h⟩
theorem Gives.unique {q : Prog Z W α} {T : Tab W} {a b} (h : Gives q T a) (h' : Gives q T b) : a = b := by
  induction q with
  | ret _ => exact h.trans h'.symm
  | draw => exact h.elim
  | ask z k ih =>
    obtain ⟨v, e, h⟩ := h; obtain ⟨v', e', h'⟩ := h'
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact ih v h h'
theorem grows (q : Prog Z W α) (T : Tab W) : ∀ r ∈ (lawWith (ro μ) q T).support, ∀ z v, T z = some v → r.2 z = some v := fun r hr z v e =>
  lawWith_inv (Inv := fun U => U z = some v) (fun y U h r hr => by
    rw [(mem_ro _ hr).1]
    by_cases a : z = y
    · subst a; rw [update_self, (mem_ro _ hr).2 v h]
    · rwa [update_of_ne a]) q e r hr
theorem gives_run {q : Prog Z W α} (hq : Still q) (T : Tab W) : ∀ r ∈ (lawWith (ro μ) q T).support, Gives q r.2 r.1 := by
  induction q generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; rfl
  | draw => exact hq.elim
  | ask z k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ⟨y.1, grows _ _ r hr _ _ ?_, ih _ (hq _) _ r hr⟩
    rw [(mem_ro _ hy).1, update_self]
end Still

end MoulinCores.Wire.First.Mid.Pairs
