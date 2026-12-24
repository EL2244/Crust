import KeyMoves.Proof.EngineOne
import Common.Tools.Calls

/-! # The hybrid over systems in the order of their first calls -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Finset Function Classical
open scoped ENNReal
namespace HybridAt
variable {ι O α : Type} {Y : ι → Type} {A : (i : ι) → Y i → Type} (i : ι)

abbrev All (Y : ι → Type) (A : (i : ι) → Y i → Type) := Prog ((i : ι) × Y i) fun x => A x.1 x.2
abbrev States (E : (i : ι) → Env (Y i) (A i)) := (i : ι) → Option (E i).σ
/-- The caller runs all other systems itself. -/
def others (E : (i : ι) → Env (Y i) (A i)) : (x : (i : ι) × Y i) → States E → Prog (Y i) (A i) (A x.1 x.2 × States E)
  | ⟨j, y⟩, s => if h : j = i then by subst h; exact (·, s) <$> call y else sample (sideBy E ⟨j, y⟩ s)
variable (F : Env (Y i) (A i)) (E : (i : ι) → Env (Y i) (A i))
/-- The caller runs the system `i` itself. -/
def absorb : (x : (i : ι) × Y i) → F.σ → All Y A (A x.1 x.2 × F.σ)
  | ⟨j, y⟩, a => if h : j = i then by subst h; exact sample (F.answer y a) else (·, a) <$> call (R := fun x : (i : ι) × Y i => A x.1 x.2) ⟨j, y⟩
def joint : (x : (i : ι) × Y i) → F.σ × States E → PMF (A x.1 x.2 × F.σ × States E)
  | ⟨j, y⟩, u => if h : j = i then by subst h; exact (F.answer y u.1).map fun r => (r.1, r.2, u.2)
      else (sideBy E ⟨j, y⟩ u.2).map fun r => (r.1, u.1, r.2)
theorem under_absorb : under (sideBy E) (absorb i F) = joint i F E := by
  funext ⟨j, y⟩ u
  by_cases h : j = i
  · subst h; simp only [under, absorb, joint, dif_pos, lawWith_sample, PMF.map_comp]; rfl
  · simp only [under, absorb, joint, dif_neg h, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem under_others (x) (u : States E × F.σ) : (under F.answer (others i E) x u).map (fun r => (r.1, r.2.swap)) = joint i F E x u.swap := by
  obtain ⟨j, y⟩ := x
  by_cases h : j = i
  · subst h; simp only [under, others, joint, dif_pos, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · simp only [under, others, joint, dif_neg h, lawWith_sample, PMF.map_comp]; rfl
theorem joint_side (x) (u : (E i).σ × States E) :
    (joint i (E i) E x u).map (fun r => (r.1, update r.2.2 i (some r.2.1))) = sideBy E x (update u.2 i (some u.1)) := by
  obtain ⟨j, y⟩ := x
  by_cases h : j = i
  · subst h
    simp only [joint, dif_pos, sideBy, update_self, Option.elim, PMF.pure_bind, PMF.map_comp, update_idem]; rfl
  · simp only [joint, dif_neg h, sideBy, update_of_ne h, PMF.map_bind, PMF.map_comp]
    exact congrArg _ (funext fun a => congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (update_comm h ..)))

variable (obs : (i : ι) → (E i).σ → O) (o : O) (shown : F.σ → O) (P : All Y A α) (W : α → (ι → O) → Prop)
def view (s : States E) : ι → O := fun j => (s j).elim o (obs j)
/-- The chance with the system `F` at `i` and those of `E` elsewhere. -/
def mixed : ℝ≥0∞ := mean F.start fun a => mean (lawWith (joint i F E) P (a, fun _ => none)) fun r => ind (W r.1 (update (view E obs o r.2.2) i (shown r.2.1)))
theorem mixed_one : mixed i F E obs o shown P W =
    one F shown (P.serve (others i E) fun _ => none) fun r b => W r.1 (update (view E obs o r.2) i b) := by
  rw [mixed, one, mean_bind]
  refine mean_congr _ fun a _ => ?_
  rw [mean_lawWith_serve]
  have := lawWith_abs Prod.swap (under_others i F E) P (fun _ => none, a)
  refine (congrArg (mean · _) this.symm).trans ?_
  rw [mean_map]; rfl
theorem mixed_many : mixed i F E obs o shown P W =
    mean F.start fun a => many E obs o (P.serve (absorb i F) a) fun r v => W r.1 (update v i (shown r.2)) := by
  refine mean_congr _ fun a _ => ?_
  rw [many, mean_lawWith_serve, under_absorb]; rfl
theorem many_mixed (y : Y i) (k : A i y → All Y A α) : many E obs o (.ask ⟨i, y⟩ k) W = mixed i (E i) E obs o (obs i) (.ask ⟨i, y⟩ k) W := by
  have first : lawWith (sideBy E) (.ask ⟨i, y⟩ k : All Y A α) (fun _ => none) =
      (E i).start.bind fun a => lawWith (sideBy E) (.ask ⟨i, y⟩ k : All Y A α) (update (fun _ => none) i (some a)) := by
    simp only [lawWith, sideBy, update_self, Option.elim, PMF.pure_bind, PMF.bind_bind, update_idem]
  rw [many, first, mean_bind, mixed]
  refine mean_congr _ fun a _ => ?_
  have := lawWith_abs (fun u : (E i).σ × States E => update u.2 i (some u.1)) (joint_side i E) (.ask ⟨i, y⟩ k : All Y A α) (a, fun _ => none)
  refine (congrArg (mean · _) this.symm).trans ?_
  rw [mean_map]
  refine mean_congr _ fun r _ => congrArg (fun v => ind (W r.1 v)) (funext fun j => ?_)
  by_cases h : j = i
  · subst h; simp
  · simp [view, h]

variable {P}
theorem calls_others {c : (i : ι) → Y i → Bool} {n : ℕ} (h : P.Calls (fun x => x.1 = i ∧ c x.1 x.2) n) (s) : (P.serve (others i E) s).Calls (c i) n := by
  refine (Prog.Calls.serve (k := 1) ?_ h s).mono (by omega)
  rintro ⟨j, y⟩ s
  by_cases e : j = i
  · subst e; simp only [others, dif_pos]; exact ((Prog.Calls.call y).mono (by simp)).map
  · simp only [others, dif_neg e]; exact Prog.Calls.sample _ _
end HybridAt
open HybridAt

section Whole
variable {ι O α β σ : Type} {Y : ι → Type} {A : (i : ι) → Y i → Type}
/-- The host answers all calls under the names in `S` itself and hands the others on. -/
def Keeps (S : Finset ι) (h : (x : (i : ι) × Y i) → σ → All Y A (A x.1 x.2 × σ)) : Prop :=
  ∀ x s, if x.1 ∈ S then (h x s).Calls (fun _ => true) 0 else h x s = (·, s) <$> call (R := fun x : (i : ι) × Y i => A x.1 x.2) x
theorem Keeps.calls {S} {h : (x : (i : ι) × Y i) → σ → All Y A (A x.1 x.2 × σ)} (K : Keeps S h) {P : All Y A α} {c n} (a : P.Calls c n) (s) :
    (P.serve h s).Calls c n := by
  refine (Prog.Calls.serve (k := 1) (fun x s => ?_) a s).mono (by omega)
  have := K x s
  split at this
  · exact (Prog.Calls.of_le (fun _ _ => rfl) this).mono (Nat.zero_le _)
  · rw [this]; exact ((Prog.Calls.call _).mono (by simp)).map
theorem Keeps.more {S} {h : (x : (i : ι) × Y i) → σ → All Y A (A x.1 x.2 × σ)} (K : Keeps S h) (i : ι) (F : Env (Y i) (A i)) :
    Keeps (insert i S) fun x (u : σ × F.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (h x u.1).serve (absorb i F) u.2 := by
  rintro ⟨j, y⟩ u
  have := K ⟨j, y⟩ u.1
  by_cases a : j ∈ S
  · rw [if_pos a] at this
    rw [if_pos (mem_insert_of_mem a)]
    refine Prog.Calls.map ?_
    generalize h ⟨j, y⟩ u.1 = d at this
    induction d with
    | ret _ => trivial
    | draw _ _ ih => exact fun b => ih b (this b)
    | ask _ _ _ => exact absurd this.1 (by simp)
  · rw [if_neg a] at this
    by_cases e : j = i
    · subst e
      rw [if_pos (mem_insert_self ..)]
      simp only [this, Functor.map, Function.comp, call, Prog.bind, Prog.serve, absorb, dif_pos]
      exact fun _ => trivial
    · rw [if_neg (by simpa [e] using a)]
      simp only [this, Functor.map, Function.comp, call, Prog.bind, Prog.serve, absorb, dif_neg e]
variable {E E' : (i : ι) → Env (Y i) (A i)} {obs : (i : ι) → (E i).σ → O} {obs' : (i : ι) → (E' i).σ → O} {o : O}
theorem many_map (f : α → β) (P : All Y A α) (W) : many E obs o (f <$> P) W = many E obs o P fun r => W (f r) := by
  simp only [many, lawWith_map, mean_map]
theorem many_quiet {d : All Y A α} (q : d.Calls (fun _ => true) 0) {f : α → All Y A β} {W} {a e : ℝ≥0∞}
    (h : ∀ r, many E obs o (f r) W + a ≤ many E' obs' o (f r) W + e) : many E obs o (d >>= f) W + a ≤ many E' obs' o (d >>= f) W + e := by
  induction d with
  | ret r => exact h r
  | draw l k ih =>
    change many E obs o (.draw l fun b => k b >>= f) W + a ≤ many E' obs' o (.draw l fun b => k b >>= f) W + e
    simp only [many, lawWith, mean_bind] at ih ⊢
    rw [← mean_add_const, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (q b)
  | ask _ _ _ => exact absurd q.1 (by simp)
end Whole

theorem hybrid : Hybrid := by
  intro ι O κ Y A E E' obs obs' o c N ε step α P W e calls few
  suffices ∀ (σ : Type) (h : (x : (i : ι) × Y i) → σ → All Y A (A x.1 x.2 × σ)) S s W, Keeps S h → (∀ k i, P.Calls (fun x => x.1 = i ∧ c k x.1 x.2) (N i k)) →
      Names (fun x => some x.1) (∑ i ∈ ·, ε i ≤ e) P S → many E obs o (P.serve h s) W + ∑ i ∈ S, ε i ≤ many E' obs' o (P.serve h s) W + e by
    have := this Unit (fun x s => (·, s) <$> call x) ∅ () (fun r => W r.1) (fun _ _ => by simp) calls few
    have same : P.serve (fun x s => (·, s) <$> call x) () = (·, ()) <$> P := by
      clear * -
      induction P with
      | ret _ => rfl
      | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
      | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
    rwa [same, many_map, many_map, sum_empty, add_zero] at this
  clear calls few W
  induction P with
  | ret a => intro σ h S s W _ _ few; simp only [Prog.serve, many, lawWith, mean_pure, Option.elim]; exact add_le_add le_rfl few
  | draw l k ih =>
    intro σ h S s W K calls few
    exact many_quiet (d := sample l) (fun _ => trivial) fun b => ih b σ h S s W K (fun k i => calls k i b) (few b)
  | ask x k ih =>
    have inside (σ h S s W) (K : Keeps S h) (calls : ∀ j i, (Prog.ask x k : All Y A α).Calls (fun x => x.1 = i ∧ c j x.1 x.2) (N i j)) (hx : x.1 ∈ S)
        (few : ∀ r, Names (fun x => some x.1) (∑ i ∈ ·, ε i ≤ e) (k r) S) :
        many E obs o ((Prog.ask x k : All Y A α).serve (σ := σ) h s) W + ∑ i ∈ S, ε i ≤ many E' obs' o ((Prog.ask x k : All Y A α).serve h s) W + e :=
      many_quiet (d := h x s) (by simpa only [if_pos hx] using K x s) fun r =>
        ih r.1 σ h S r.2 W K (fun j i => by obtain ⟨-, a⟩ := calls j i; exact (a r.1).mono (Nat.sub_le ..)) (few r.1)
    intro σ h S s W K calls few
    by_cases hx : x.1 ∈ S
    · exact inside σ h S s W K calls hx fun r => by simpa [union_eq_left.2 (singleton_subset_iff.2 hx)] using few r
    obtain ⟨i, y⟩ := x
    have pass : (Prog.ask ⟨i, y⟩ k : All Y A α).serve h s = .ask ⟨i, y⟩ fun r => (k r).serve h s := by
      have := K ⟨i, y⟩ s
      rw [if_neg hx] at this
      simp only [Prog.serve, this]; rfl
    have own := fun j => calls_others i E (K.calls (calls j i) s) fun _ => none
    rw [pass] at own
    rw [pass, many_mixed, many_mixed, mixed_one]
    refine (add_le_add (step i _ _ _ own) le_rfl).trans ?_
    rw [← mixed_one, mixed_many, mixed_many, ← pass, add_assoc, ← sum_insert hx, ← mean_add_const, ← mean_add_const]
    refine mean_mono _ fun a _ => ?_
    rw [serve_serve_pair, many_map, many_map]
    exact inside _ _ _ _ _ (K.more i (E' i)) calls (mem_insert_self ..) fun r => by rw [insert_eq, union_comm]; exact few r

end KeyMoves.OnEngine
