import RimeCapped.Levers.Proof.Any.Front.Direct
/-! # Any T of N: rules for runs on the table and for Below -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {G : Sharing} {D : Draws G} {α β γ δ : Type} {n : ℕ} {T T' : Table D}

/-! ## Runs -/
theorem run_pure (v : α) (T : Table D) : run (pure v) T = .pure (v, T) := rfl
theorem run_bind (d : Code D α) (f : α → Code D β) (T : Table D) : run (d >>= f) T = (run d T).bind fun r => run (f r.1) r.2 :=
  lawWith_seq _ d f T
theorem run_map (f : α → β) (d : Code D α) (T : Table D) : run (f <$> d) T = (run d T).map fun r => (f r.1, r.2) := lawWith_map f d T
theorem run_call (z : Spot G) (T : Table D) : run (call z) T = ro (oracle D) z T := lawWith_call _ z T
theorem run_known {z : Spot G} {v : Val D z} (h : T z = some v) : run (call z) T = .pure (v, T) := (run_call z T).trans (ro_some _ h)
theorem run_fresh {z : Spot G} (h : T z = none) : run (call z) T = (oracle D z).map fun v => (v, update T z (some v)) :=
  (run_call z T).trans (ro_none _ h)
theorem run_each_pure {f : Fin n → Code D α} {v : Fin n → α} (h : ∀ j, run (f j) T = .pure (v j, T)) : run (each n f) T = .pure (v, T) := by
  induction n with
  | zero => exact congrArg (fun w => PMF.pure (w, T)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, run_bind, h, PMF.pure_bind, run_bind, ih (v := fun j => v j.succ) fun j => h j.succ, PMF.pure_bind, run_pure]
    exact congrArg (fun w => PMF.pure (w, T)) (Fin.cons_self_tail v)
theorem Grows.refl (T : Table D) : Grows T T := fun _ _ h => h
theorem Grows.trans {T'' : Table D} (h : Grows T T') (h' : Grows T' T'') : Grows T T'' := fun z v e => h' z v (h z v e)
theorem Grows.update {z : Spot G} (h : T z = none) (v : Val D z) : Grows T (update T z (some v)) := fun y o e => by
  by_cases c : y = z
  · subst c; rw [h] at e; cases e
  · rwa [update_of_ne c]
theorem mem_run_call {z : Spot G} {r : Val D z × Table D} (h : r ∈ (run (call z) T).support) : Grows T r.2 ∧ r.2 z = some r.1 := by
  rw [run_call] at h
  obtain ⟨e, e'⟩ := mem_ro _ h
  refine ⟨fun y o c => ?_, by rw [e, update_self]⟩
  by_cases c' : y = z
  · subst c'; rw [e, update_self, e' o c]
  · rwa [e, update_of_ne c']
theorem run_grows (d : Code D α) (T : Table D) : ∀ r ∈ (run d T).support, Grows T r.2 :=
  lawWith_inv (Inv := Grows T) (fun z S h r hr => h.trans (mem_run_call (by rwa [run_call])).1) d (Grows.refl T)
theorem mem_run_bind {d : Code D α} {f : α → Code D β} {r : β × Table D} :
    r ∈ (run (d >>= f) T).support ↔ ∃ x ∈ (run d T).support, r ∈ (run (f x.1) x.2).support := mem_lawWith_seq
theorem mem_run_pure {v : α} {r : α × Table D} : r ∈ (run (pure v) T).support ↔ r = (v, T) := mem_lawWith_pure
/-- A fact on each value of a loop that stays as the table grows. -/
theorem mem_run_each {f : Fin n → Code D α} {P : Fin n → α → Table D → Prop} (hP : ∀ j v S S', Grows S S' → P j v S → P j v S')
    (h : ∀ j S, Grows T S → ∀ r ∈ (run (f j) S).support, P j r.1 r.2) : ∀ r ∈ (run (each n f) T).support, ∀ j, P j (r.1 j) r.2 := by
  induction n generalizing T with
  | zero => exact fun _ _ j => j.elim0
  | succ n ih =>
    intro r hr j
    rw [each_succ] at hr
    obtain ⟨x, hx, hr⟩ := mem_run_bind.1 hr
    obtain ⟨y, hy, hr⟩ := mem_run_bind.1 hr
    rw [mem_run_pure.1 hr]
    refine Fin.cases (hP _ _ _ _ (run_grows _ _ y hy) (h 0 T (.refl T) x hx)) (fun j => ?_) j
    exact ih (P := fun j => P j.succ) (fun j => hP j.succ) (fun j S g => h j.succ S ((run_grows _ _ x hx).trans g)) y hy j

/-! ## Several cells -/
theorem puts_other {c : Fin n → Spot G} (v : ∀ j, Val D (c j)) {z : Spot G} (h : ∀ j, z ≠ c j) : puts n c v T z = T z := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih => rw [puts, ih _ fun j => h j.succ, update_of_ne (h 0)]
theorem puts_self {c : Fin n → Spot G} (hc : Injective c) (v : ∀ j, Val D (c j)) (j : Fin n) : puts n c v T (c j) = some (v j) := by
  induction n generalizing T with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [puts, puts_other _ fun j e => (Fin.succ_ne_zero j) (hc e).symm, update_self]
    · exact ih (c := fun j => c j.succ) (fun _ _ e => Fin.succ_injective _ (hc e)) (fun j => v j.succ) j
theorem Grows.puts {c : Fin n → Spot G} (h : ∀ j, T (c j) = none) (v : ∀ j, Val D (c j)) : Grows T (puts n c v T) := fun z o e => by
  rwa [puts_other v fun j e' => by subst e'; rw [h] at e; cases e]

/-! ## Early draws -/
theorem Nice.const (F : α → ℝ≥0∞) : Nice (D := D) fun r => F r.1 := fun _ _ _ _ => (mean_const _ _).symm
theorem Nice.run {Ψ : β × Table D → ℝ≥0∞} (h : Nice Ψ) (f : α → Code D β) : Nice fun r : α × Table D => mean (run (f r.1) r.2) Ψ := by
  intro v T z₀ h₀
  show mean (Middle.run (f v) T) Ψ = mean _ fun o => mean (Middle.run (f v) (update T z₀ (some o))) Ψ
  generalize f v = p
  induction p generalizing T with
  | ret a => simp only [Middle.run, lawWith, mean_pure]; exact h a T z₀ h₀
  | draw l k ih =>
    simp only [Middle.run, lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b T h₀)
  | ask x k ih =>
    simp only [Middle.run, lawWith, mean_bind]
    by_cases hx : x = z₀
    · subst hx
      rw [ro_none _ h₀, mean_map]
      refine congrArg _ (funext fun v => ?_)
      rw [ro_some _ (by simp : update T x (some v) x = some v), mean_pure]
    · have e : ∀ v : Val D z₀, update T z₀ (some v) x = T x := fun v => update_of_ne hx _ _
      rcases hT : T x with _ | w
      · rw [ro_none _ hT, mean_map]
        simp only [fun v => ro_none (oracle D) ((e v).trans hT), mean_map]
        rw [mean_comm]
        refine congrArg _ (funext fun w => ?_)
        refine (ih w (update T x (some w)) (by rw [update_of_ne (Ne.symm hx)]; exact h₀)).trans ?_
        refine congrArg _ (funext fun v => ?_)
        rw [update_comm (Ne.symm hx)]; rfl
      · rw [ro_some _ hT, mean_pure]
        refine (ih w T h₀).trans (congrArg _ (funext fun v => ?_))
        rw [ro_some _ ((e v).trans hT), mean_pure]; rfl
/-- Calls whose answers are dropped change nothing. -/
theorem Nice.idle {Ψ : α × Table D → ℝ≥0∞} (h : Nice Ψ) (v : α) (d : Code D β) (T : Table D) :
    Ψ (v, T) = mean (Middle.run d T) fun r => Ψ (v, r.2) := by
  induction d generalizing T with
  | ret a => exact (mean_pure (a, T) fun r => Ψ (v, r.2)).symm
  | draw l k ih => simp only [Middle.run, lawWith, mean_bind] at ih ⊢; simp only [← ih, mean_const]
  | ask x k ih =>
    simp only [Middle.run, lawWith, mean_bind] at ih ⊢; simp only [← ih]
    rcases hT : T x with _ | w
    · rw [ro_none _ hT, mean_map]; exact h v T x hT
    · rw [ro_some _ hT, mean_pure]
theorem Nice.puts {Ψ : α × Table D → ℝ≥0∞} (h : Nice Ψ) (v : α) {c : Fin n → Spot G} (hc : Injective c) (hT : ∀ j, T (c j) = none)
    (p : PMF β) (emb : ∀ j, β → Val D (c j)) (hp : ∀ j, oracle D (c j) = p.map (emb j)) :
    Ψ (v, T) = mean (each n fun _ => p) fun w => Ψ (v, puts n c (fun j => emb j (w j)) T) := by
  induction n generalizing T with
  | zero => exact (mean_pure' _ fun w => Ψ (v, Middle.puts 0 c (fun j => emb j (w j)) T)).symm
  | succ n ih =>
    rw [h v T (c 0) (hT 0), hp, mean_map, each_succ]
    simp only [mean_bind', mean_pure']
    refine congrArg _ (funext fun o => ?_)
    exact ih (c := fun j => c j.succ) (fun _ _ e => Fin.succ_injective _ (hc e))
      (fun j => by rw [update_of_ne fun e => Fin.succ_ne_zero j (hc e)]; exact hT _) (fun j => emb j.succ) fun j => hp j.succ

/-! ## Below -/
namespace Below
variable {post post' : α × Table D → β → Prop} {e e' : ℝ≥0∞} {d d' : Code D α} {q q' : PMF β}
theorem mono (h : Below post e d T q) (hp : ∀ r r', post r r' → post' r r') (he : e ≤ e') : Below post' e' d T q :=
  fun Ψ Φ h1 hn hr => (h Ψ Φ h1 hn fun r r' c => hr r r' (hp r r' c)).trans (by gcongr)
theorem weaken (h : Below post e d T q) (he : e ≤ e') : Below post e' d T q := h.mono (fun _ _ c => c) he
theorem congr (h : Below post e d T q) (hd : run d' T = run d T) (hq : q' = q) : Below post e d' T q' := by
  intro Ψ Φ; rw [hd, hq]; exact h Ψ Φ
theorem pure {v : α} {b : β} (h : post (v, T) b) : Below post 0 (Pure.pure v) T (Pure.pure b) := fun Ψ Φ _ _ hr => by
  rw [run_pure, mean_pure, mean_pure', add_zero]; exact hr _ _ h
theorem bad : Below post 1 d T q := fun _ _ h1 _ _ => (mean_le_one _ h1).trans le_add_self
theorem «unless» (P : Prop) (h : ¬ P → Below post e d T q) : Below post (ind P + e) d T q := by
  by_cases c : P
  · exact bad.weaken (by rw [ind_pos c]; exact le_self_add)
  · exact (h c).weaken le_add_self
theorem bind {mid : γ × Table D → δ → Prop} {d : Code D γ} {q : PMF δ} {f : γ → Code D α} {q' : δ → PMF β} (h : Below mid e d T q)
    (h' : ∀ r r', mid r r' → Below post e' (f r.1) r.2 (q' r')) : Below post (e + e') (d >>= f) T (q.bind q') := fun Ψ Φ h1 hn hr => by
  rw [run_bind, mean_bind, mean_bind]
  refine (h _ (fun b => mean (q' b) Φ + e') (fun r => mean_le_one _ h1) (hn.run f) fun r r' c => h' r r' c Ψ Φ h1 hn hr).trans_eq ?_
  rw [mean_add_const]; ring
theorem map {mid : γ × Table D → δ → Prop} {d : Code D γ} {q : PMF δ} {f : γ → α} {g : δ → β} (h : Below mid e d T q)
    (h' : ∀ r r', mid r r' → post (f r.1, r.2) (g r')) : Below post e (f <$> d) T (g <$> q) := by
  have := h.bind (post := post) (f := fun v => Pure.pure (f v)) (q' := fun b => Pure.pure (g b)) fun r r' c => pure (h' r r' c)
  rw [add_zero] at this
  exact this.congr (by rw [bind_pure_comp]) rfl
/-- Calls may be made early. -/
theorem early (d₀ : Code D γ) (h : Below post e (d₀ >>= fun _ => d) T q) : Below post e d T q := fun Ψ Φ h1 hn hr => by
  have := h Ψ Φ h1 hn hr
  rw [run_bind, mean_bind] at this
  exact ((hn.run fun _ : Unit => d).idle () d₀ T).trans_le this
/-- One law on both sides, with an error that may read the draw. -/
theorem of_mean (p : PMF γ) {S : γ → Table D} {f : γ → Code D α} {q : γ → PMF β} {e : γ → ℝ≥0∞}
    (hd : ∀ Ψ : α × Table D → ℝ≥0∞, Nice Ψ → mean (run d T) Ψ = mean p fun c => mean (run (f c) (S c)) Ψ)
    (h : ∀ c ∈ p.support, Below post (e c) (f c) (S c) (q c)) : Below post (mean p e) d T (p.bind q) := fun Ψ Φ h1 hn hr => by
  rw [hd Ψ hn, mean_bind, ← mean_add]
  exact mean_mono _ fun c hc => h c hc Ψ Φ h1 hn hr
theorem sample (p : PMF γ) {f : γ → Code D α} {q : γ → PMF β} {e : γ → ℝ≥0∞} (h : ∀ c ∈ p.support, Below post (e c) (f c) T (q c)) :
    Below post (mean p e) (Common.sample p >>= f) T (p.bind q) := of_mean p (fun _ _ => mean_bind _ _ _) h
/-- A call at a new cell. -/
theorem fresh {z : Spot G} (hz : T z = none) {f : Val D z → Code D α} {q : Val D z → PMF β} {e : Val D z → ℝ≥0∞}
    (h : ∀ v, Below post (e v) (f v) (update T z (some v)) (q v)) :
    Below post (mean (oracle D z) e) (call z >>= f) T ((oracle D z).bind q) :=
  of_mean _ (fun _ _ => by rw [run_bind, run_fresh hz, mean_bind, mean_map]) fun v _ => h v
/-- A call at a cell that holds a value. -/
theorem known {z : Spot G} {v : Val D z} (hz : T z = some v) {f : Val D z → Code D α} (h : Below post e (f v) T q) :
    Below post e (call z >>= f) T q := h.congr (by rw [run_bind, run_known hz, PMF.pure_bind]) rfl
/-- New cells may be filled first. -/
theorem puts {c : Fin n → Spot G} (hc : Injective c) (hT : ∀ j, T (c j) = none) (p : PMF γ) (emb : ∀ j, γ → Val D (c j))
    (hp : ∀ j, oracle D (c j) = p.map (emb j)) {q : (Fin n → γ) → PMF β}
    (h : ∀ w, Below post e d (Middle.puts n c (fun j => emb j (w j)) T) (q w)) : Below post e d T ((each n fun _ => p).bind q) := by
  have := of_mean (post := post) (d := d) (T := T) (each n fun _ => p) (e := fun _ => e)
    (fun Ψ hn => (hn.run fun _ : Unit => d).puts () hc hT p emb hp) fun w _ => h w
  rwa [mean_const] at this
/-- A draw on the right alone. -/
theorem right (p : PMF γ) {q : γ → PMF β} {e : γ → ℝ≥0∞} (h : ∀ c ∈ p.support, Below post (e c) d T (q c)) :
    Below post (mean p e) d T (p.bind q) := of_mean p (fun _ _ => (mean_const _ _).symm) h
end Below
end RimeCapped.Levers.Any.Middle
