import Common.Tools.OracleTable
import Common.Tools.Prog
import Common.KeyOnly.Statement.Stages

/-! # Secret cells that are drawn late

A host may keep its secrets as *cells* of a table that draws each cell at its first read (`ro ν`). Code that reads cells and ignores
the values changes nothing that a caller sees (`Blur.drop`). So the draw of a cell moves from its creation to its first true read
(`Blur.run`). `Sim` relates two hosts step by step, and carries a host to and from its form on cells. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Classical Function
open scoped ENNReal
variable {Q Z α β γ σ τ υ : Type} {R : Q → Type} {V : Z → Type}

/-! ## Simulations -/
/-- On related states the two hosts give equal replies and related states, along an exact coupling. -/
def Sim (Rel : σ → τ → Prop) (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ)) : Prop :=
  ∀ x s t, Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t)
theorem Sim.run {Rel : σ → τ → Prop} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (H : Sim Rel h h')
    (D : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h D s) (lawWith h' D t) := by
  induction D generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2)
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b hs
  | ask x k ih =>
    simpa [lawWith] using (H x s t hs).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        have := ih r.1 e.2; rwa [e.1] at this ⊢
/-- For each caller, the result has at most the same mean under the first host. -/
def Under (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (h' : (x : Q) → τ → PMF (R x × τ)) (t : τ) : Prop :=
  ∀ (α : Type) (D : Prog Q R α) (F : α → ℝ≥0∞), (∀ a, F a ≤ 1) →
    mean (lawWith h D s) (fun r => F r.1) ≤ mean (lawWith h' D t) fun r => F r.1
theorem Under.trans {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {h'' : (x : Q) → υ → PMF (R x × υ)}
    {s t u} (a : Under h s h' t) (b : Under h' t h'' u) : Under h s h'' u := fun α D F h1 => (a α D F h1).trans (b α D F h1)
theorem Sim.under {Rel : σ → τ → Prop} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (H : Sim Rel h h')
    {s : σ} {t : τ} (hs : Rel s t) : Under h s h' t := fun _ D F h1 => by
  simpa using H.run D hs (fun r => F r.1) (fun r => F r.1) (fun _ => h1 _) fun _ _ e => by rw [e.1]
theorem Under.bounded {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {s t} (a : Under h s h' t) :
    Bounded (α := Prop) ⟨_, h, s, (·.1)⟩ ⟨_, h', t, (·.1)⟩ fun y => y := fun D => by
  have := a Prop D ind ind_le_one
  rw [mean_ind, mean_ind] at this
  exact ENNReal.toReal_mono (by rw [← mean_ind]; exact mean_ind_ne_top _ _) this

/-! ## Small couplings -/
/-- One draw, read in two ways. -/
theorem coupled_maps {Rel : α → β → Prop} (μ : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ c ∈ μ.support, Rel (f c) (g c)) :
    Coupled Rel 1 0 (μ.map f) (μ.map g) := fun F F' _ hF => by
  rw [mean_map, mean_map, one_mul, add_zero]; exact mean_mono μ fun c hc => hF _ _ (h c hc)
/-- One draw, followed by coupled steps. -/
theorem coupled_binds {Rel : α → β → Prop} (μ : PMF γ) {f : γ → PMF α} {g : γ → PMF β}
    (h : ∀ c ∈ μ.support, Coupled Rel 1 0 (f c) (g c)) : Coupled Rel 1 0 (μ.bind f) (μ.bind g) := fun F F' h1 hF => by
  rw [mean_bind, mean_bind, one_mul, add_zero]
  exact mean_mono μ fun c hc => by simpa using h c hc F F' h1 hF
/-- Coupled draws, followed by coupled steps. -/
theorem coupled_seq {δ : Type} {Rel : α → β → Prop} {Rel₂ : γ → δ → Prop} {μ : PMF α} {μ' : PMF β} {f : α → PMF γ} {g : β → PMF δ}
    (c : Coupled Rel 1 0 μ μ') (h : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (g b)) : Coupled Rel₂ 1 0 (μ.bind f) (μ'.bind g) := by
  simpa using c.bind h
/-- A draw that only the left side makes. -/
theorem coupled_left {Rel : α → β → Prop} (μ : PMF γ) {f : γ → PMF α} {g : PMF β}
    (h : ∀ c ∈ μ.support, Coupled Rel 1 0 (f c) g) : Coupled Rel 1 0 (μ.bind f) g := by
  have := coupled_binds μ (g := fun _ => g) h; rwa [PMF.bind_const] at this
/-- A draw that only the right side makes. -/
theorem coupled_right {Rel : α → β → Prop} (μ : PMF γ) {f : PMF α} {g : γ → PMF β}
    (h : ∀ c ∈ μ.support, Coupled Rel 1 0 f (g c)) : Coupled Rel 1 0 f (μ.bind g) := by
  have := coupled_binds μ (f := fun _ => f) h; rwa [PMF.bind_const] at this
/-- Uniform draws along a bijection. -/
theorem coupled_unif [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    Coupled (fun a b => e a = b) 1 0 (unif α) (unif β) := by
  have := coupled_maps (Rel := fun a b => e a = b) (unif α) (f := id) (g := e) fun _ _ => rfl
  rwa [PMF.map_id, unif_map_equiv] at this

/-! ## Reads that are ignored -/
variable (ν : (z : Z) → PMF (V z))
/-- No code that follows tells the two programs apart, under any table. -/
def Blur (p p' : Prog Z V α) : Prop := ∀ (β : Type) (k : α → Prog Z V β) (T : Tab V), lazy ν (p >>= k) T = lazy ν (p' >>= k) T
variable {ν}
namespace Blur
theorem refl (p : Prog Z V α) : Blur ν p p := fun _ _ _ => rfl
theorem symm {p p' : Prog Z V α} (e : Blur ν p p') : Blur ν p' p := fun β k T => (e β k T).symm
theorem trans {p p' p'' : Prog Z V α} (e : Blur ν p p') (e' : Blur ν p' p'') : Blur ν p p'' := fun β k T =>
  (e β k T).trans (e' β k T)
theorem lazy_ro (p : Prog Z V α) (T : Tab V) : lazy ν p T = (lawWith (ro ν) p T).map Prod.fst := lazy_eq_lawWith ν p T
theorem lazy_seq (p : Prog Z V α) (k : α → Prog Z V β) (T : Tab V) :
    lazy ν (p >>= k) T = (lawWith (ro ν) p T).bind fun r => lazy ν (k r.1) r.2 := by
  simp only [lazy_ro, lawWith_seq, PMF.map_bind]
theorem right (p : Prog Z V α) {f f' : α → Prog Z V β} (e : ∀ a, Blur ν (f a) (f' a)) : Blur ν (p >>= f) (p >>= f') :=
  fun γ k T => by
    rw [bind_assoc, bind_assoc, lazy_seq, lazy_seq]; exact congrArg _ (funext fun r => e r.1 γ k r.2)
theorem left {p p' : Prog Z V α} (e : Blur ν p p') (f : α → Prog Z V β) : Blur ν (p >>= f) (p' >>= f) := fun γ k T => by
  rw [bind_assoc, bind_assoc]; exact e γ _ T
theorem bind {p p' : Prog Z V α} {f f' : α → Prog Z V β} (e : Blur ν p p') (e' : ∀ a, Blur ν (f a) (f' a)) :
    Blur ν (p >>= f) (p' >>= f') := (e.left f).trans (right p' e')
theorem touch (z : Z) (p : Prog Z V α) (T : Tab V) : (ro ν z T).bind (fun r => lazy ν p r.2) = lazy ν p T := by
  rcases h : T z with _ | v
  · refine ext_mean fun φ => ?_
    rw [ro_none ν h, PMF.bind_map, mean_bind, lazy_ro, mean_map,
      ro_early ν z p T h (φ := fun r => φ r.1) fun _ _ _ => rfl]
    simp only [Function.comp_def, lazy_ro, mean_map]
  · rw [ro_some ν h, PMF.pure_bind]
theorem ignored (g : Prog Z V γ) (p : Prog Z V α) (T : Tab V) : lazy ν (g >>= fun _ => p) T = lazy ν p T := by
  induction g generalizing T with
  | ret a => rfl
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b T)).trans (PMF.bind_const _ _)
  | ask z k ih =>
    have : lazy ν (Prog.ask z k >>= fun _ => p) T = (ro ν z T).bind fun r => lazy ν (k r.1 >>= fun _ => p) r.2 := by
      simp only [lazy_ro]; exact PMF.map_bind ..
    rw [this]; simp only [ih]; exact touch z p T
/-- **Code whose value is ignored may go.** -/
theorem drop (g : Prog Z V γ) (p : Prog Z V α) : Blur ν (g >>= fun _ => p) p := fun β k T => by
  rw [bind_assoc]; exact ignored g _ T
theorem serve {k k' : (x : Q) → σ → Prog Z V (R x × σ)} (e : ∀ x s, Blur ν (k x s) (k' x s)) (D : Prog Q R α) (s : σ) :
    Blur ν (D.serve k s) (D.serve k' s) := by
  induction D generalizing s with
  | ret a => exact refl _
  | draw l f ih => exact right (sample l) fun b => ih b s
  | ask x f ih => exact bind (e x s) fun r => ih r.1 r.2
/-- **Late draws.** Two hosts on cells whose steps differ in ignored reads give each caller the same result. -/
theorem run {k k' : (x : Q) → σ → Prog Z V (R x × σ)} (e : ∀ x s, Blur ν (k x s) (k' x s)) (s : σ) (T : Tab V) :
    Under (under (ro ν) k) (s, T) (under (ro ν) k') (s, T) := fun _ D F _ => by
  have := congrArg (fun l => mean l fun r => F r.1) (serve e D s _ pure T)
  simp only [bind_pure, lazy_ro, mean_map, mean_lawWith_serve] at this
  exact this.le
end Blur

/-! ## Reading several cells -/
section Each
variable {W : Type} (μ : Z → PMF W) {n : ℕ}
/-- Reads the cells `z i` at the indices that meet `S`. -/
def readAll (z : Fin n → Z) (S : Fin n → Prop) (d : W) : Prog Z (fun _ => W) (Fin n → W) :=
  each n fun i => if S i then call (z i) else pure d
theorem readAll_drawn (z : Fin n → Z) (S : Fin n → Prop) (d : W) (T : Z → Option W) (h : ∀ i, S i → T (z i) ≠ none) :
    lawWith (ro μ) (readAll z S d) T = .pure (fun i => if S i then (T (z i)).getD d else d, T) := by
  induction n with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
  | succ n ih =>
    have e : lawWith (ro μ) (if S 0 then call (z 0) else pure d : Prog Z (fun _ => W) W) T =
        .pure (if S 0 then (T (z 0)).getD d else d, T) := by
      split_ifs with s
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h 0 s)
        rw [lawWith_call, ro_some μ hv, hv]; rfl
      · rfl
    have := ih (fun i => z i.succ) (fun i => S i.succ) fun i => h i.succ
    unfold readAll at this ⊢
    rw [each, lawWith_seq, e, PMF.pure_bind, lawWith_seq, this, PMF.pure_bind]
    refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
    cases i using Fin.cases <;> rfl
/-- New cells at distinct places are independent draws. -/
theorem readAll_fresh (z : Fin n → Z) (S : Fin n → Prop) (d : W) (T : Z → Option W)
    (inj : ∀ i j, S i → S j → z i = z j → i = j) (h : ∀ i, S i → T (z i) = none) :
    Coupled (fun r v => r.1 = v ∧ (∀ i, S i → r.2 (z i) = some (v i)) ∧ ∀ y, (∀ i, S i → z i ≠ y) → r.2 y = T y) 1 0
      (lawWith (ro μ) (readAll z S d) T) (each n fun i => if S i then μ (z i) else pure d) := by
  induction n generalizing T with
  | zero => exact Coupled.pure ⟨rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    have e : Coupled (fun (r : W × (Z → Option W)) v => r.1 = v ∧ r.2 = if S 0 then update T (z 0) (some v) else T) 1 0
        (lawWith (ro μ) (if S 0 then call (z 0) else pure d : Prog Z (fun _ => W) W) T) (if S 0 then μ (z 0) else pure d) := by
      split_ifs with s
      · rw [lawWith_call, ro_none μ (h 0 s)]
        have := coupled_maps (Rel := fun (r : W × (Z → Option W)) v => r.1 = v ∧ r.2 = update T (z 0) (some v)) (μ (z 0))
          (f := fun v => (v, update T (z 0) (some v))) (g := id) fun _ _ => ⟨rfl, rfl⟩
        rwa [PMF.map_id] at this
      · exact Coupled.pure ⟨rfl, rfl⟩
    unfold readAll
    rw [each, each, lawWith_seq]
    refine coupled_seq e ?_
    rintro ⟨v, T'⟩ _ ⟨rfl, hT⟩
    dsimp only at hT
    have off (y) (hy : S 0 → z 0 ≠ y) : T' y = T y := by
      rw [hT]; split_ifs with s
      · exact update_of_ne (hy s).symm _ _
      · rfl
    have := ih (fun i => z i.succ) (fun i => S i.succ) T' (fun i j a b e => Fin.succ_injective _ (inj _ _ a b e))
      fun i s => (off _ fun s0 e => Fin.succ_ne_zero i (inj _ _ s0 s e).symm).trans (h _ s)
    rw [lawWith_seq]
    refine coupled_seq this ?_
    rintro ⟨w, T''⟩ _ ⟨rfl, h1, h2⟩
    refine Coupled.pure ⟨rfl, fun i s => ?_, fun y hy => (h2 y fun i s => hy i.succ s).trans (off y (hy 0))⟩
    cases i using Fin.cases with
    | zero =>
      refine (h2 _ fun i s' e => Fin.succ_ne_zero i (inj _ _ s' s e)).trans ?_
      rw [hT, if_pos s]; exact update_self ..
    | succ i => exact h1 i s
end Each

end MoulinCores
