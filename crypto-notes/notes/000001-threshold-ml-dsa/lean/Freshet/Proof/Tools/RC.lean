import Common.Tools.Coupled
import Common.Tools.OracleTable
/-! # Couplings of two programs on `H`, each with its own table

`RC R q q' T T'` says that the run of `q` from the table `T` and the run of `q'` from `T'`, with `H` a random oracle in both,
are coupled exactly along `R`, which relates results and tables. Such couplings compose along binds. -/
noncomputable section
namespace Freshet.Tools
open Common Classical
open scoped ENNReal
variable {α β γ δ : Type}

/-- Tables of `H`. -/
abbrev Tb := Tab fun _ : Bytes => Out
/-- `H` as a random oracle with its table. -/
abbrev roH : (z : Bytes) → Tb → PMF (Out × Tb) := ro fun _ => unif Out

/-- The two runs are coupled exactly along `R`. -/
def RC (R : α × Tb → β × Tb → Prop) (q : P α) (q' : P β) (T T' : Tb) : Prop :=
  Coupled R 1 0 (lawWith roH q T) (lawWith roH q' T')

theorem rc_pure {R : α × Tb → β × Tb → Prop} {a : α} {b : β} {T T' : Tb} (h : R (a, T) (b, T')) :
    RC R (pure a) (pure b) T T' := Coupled.pure h

theorem rc_bind {R₁ : α × Tb → β × Tb → Prop} {R : γ × Tb → δ × Tb → Prop} {q : P α} {q' : P β}
    {f : α → P γ} {f' : β → P δ} {T T' : Tb} (h : RC R₁ q q' T T')
    (hf : ∀ r r', R₁ r r' → RC R (f r.1) (f' r'.1) r.2 r'.2) : RC R (q >>= f) (q' >>= f') T T' := by
  unfold RC at *
  rw [lawWith_seq, lawWith_seq]
  have := h.bind (f := fun r => lawWith roH (f r.1) r.2) (f' := fun r => lawWith roH (f' r.1) r.2) hf
  simpa using this

theorem rc_mono {R R' : α × Tb → β × Tb → Prop} {q : P α} {q' : P β} {T T' : Tb} (h : RC R q q' T T')
    (hR : ∀ r r', R r r' → R' r r') : RC R' q q' T T' := Coupled.mono h hR le_rfl le_rfl

/-- One draw on both sides, coupled to be equal. -/
theorem rc_sample (l : PMF α) (T T' : Tb) :
    RC (fun r r' => r.1 = r'.1 ∧ r.2 = T ∧ r'.2 = T') (sample l) (sample l) T T' := by
  unfold RC
  rw [lawWith_sample, lawWith_sample]
  exact Coupled.of_joint (l.map fun a => ((a, T), (a, T'))) (by simp [PMF.map_comp]; rfl) (by simp [PMF.map_comp]; rfl)
    fun c hc => by obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc; exact ⟨rfl, rfl, rfl⟩

/-- A draw on the first side only. -/
theorem rc_sample_left (l : PMF α) (b : β) (T T' : Tb) :
    RC (fun r r' => r.2 = T ∧ r'.1 = b ∧ r'.2 = T') (sample l) (pure b) T T' := by
  unfold RC
  rw [lawWith_sample]
  exact Coupled.of_joint (l.map fun a => ((a, T), (b, T'))) (by simp [PMF.map_comp]; rfl)
    (by rw [PMF.map_comp]; exact PMF.map_const l _)
    fun c hc => by obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc; exact ⟨rfl, rfl, rfl⟩

/-- A draw on the second side only. -/
theorem rc_sample_right (a : α) (l : PMF β) (T T' : Tb) :
    RC (fun r r' => r.1 = a ∧ r.2 = T ∧ r'.2 = T') (pure a) (sample l) T T' := by
  unfold RC
  rw [lawWith_sample]
  exact Coupled.of_joint (l.map fun b => ((a, T), (b, T'))) (by rw [PMF.map_comp]; exact PMF.map_const l _)
    (by simp [PMF.map_comp]; rfl)
    fun c hc => by obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc; exact ⟨rfl, rfl, rfl⟩
/-- `H` at a point its table lacks: a fresh answer, kept. -/
theorem roH_none {x : Bytes} {T : Tb} (h : T x = none) :
    roH x T = (unif Out).map fun v => (v, Function.update T x (some v)) := by
  rw [show roH x T = _ from ro_none _ h]
  congr 1; funext v; congr 1
  funext y; by_cases e : y = x
  · subst e; simp
  · simp [Function.update, e]
/-- `H` at a point its table holds: the kept answer. -/
theorem roH_some {x : Bytes} {T : Tb} {v : Out} (h : T x = some v) : roH x T = PMF.pure (v, T) := by
  rw [show roH x T = _ from ro_some _ h]
theorem rc_map {R : γ × Tb → δ × Tb → Prop} {q : P α} {q' : P β} {f : α → γ} {g : β → δ} {T T' : Tb}
    (h : RC (fun r r' => R (f r.1, r.2) (g r'.1, r'.2)) q q' T T') : RC R (f <$> q) (g <$> q') T T' := by
  unfold RC at *; rw [lawWith_map, lawWith_map]; exact Coupled.map h
theorem rc_map_left {R : γ × Tb → β × Tb → Prop} {q : P α} {q' : P β} {f : α → γ} {T T' : Tb}
    (h : RC (fun r r' => R (f r.1, r.2) r') q q' T T') : RC R (f <$> q) q' T T' := by
  unfold RC at *; rw [lawWith_map]
  have := Coupled.map (f := fun r : α × Tb => (f r.1, r.2)) (g := id) (Rel := R) h
  rwa [PMF.map_id] at this
theorem rc_map_right {R : α × Tb → δ × Tb → Prop} {q : P α} {q' : P β} {g : β → δ} {T T' : Tb}
    (h : RC (fun r r' => R r (g r'.1, r'.2)) q q' T T') : RC R q (g <$> q') T T' := by
  unfold RC at *; rw [lawWith_map]
  have := Coupled.map (f := id) (g := fun r : β × Tb => (g r.1, r.2)) (Rel := R) h
  rwa [PMF.map_id] at this
/-- A call at a point the first table holds, against nothing on the second side. -/
theorem rc_call_present {x : Bytes} {T T' : Tb} {u : Out} (h : T x = some u) (b : β) :
    RC (fun r r' => r.1 = u ∧ r.2 = T ∧ r'.1 = b ∧ r'.2 = T') (call x) (pure b) T T' := by
  unfold RC; rw [lawWith_call, lawWith_pure, roH_some h]; exact Coupled.pure ⟨rfl, rfl, rfl, rfl⟩
/-- A step on the first side only. -/
theorem rc_bind_left {R₁ : α × Tb → Unit × Tb → Prop} {R : γ × Tb → δ × Tb → Prop} {q : P α} {f : α → P γ} {q' : P δ}
    {T T' : Tb} (h : RC R₁ q (pure ()) T T') (hf : ∀ r r', R₁ r r' → RC R (f r.1) q' r.2 r'.2) :
    RC R (q >>= f) q' T T' := by
  have := rc_bind (f' := fun _ => q') h hf
  simpa using this
/-- One call on both sides at a point where the tables agree. -/
theorem rc_call_same {x : Bytes} {T T' : Tb} (h : T' x = T x) :
    RC (fun r r' => r.1 = r'.1 ∧ r.2 = Function.update T x (some r.1) ∧ r'.2 = Function.update T' x (some r.1) ∧
      (T x = none ∨ T x = some r.1)) (call x) (call x) T T' := by
  unfold RC; rw [lawWith_call, lawWith_call]
  rcases hT : T x with _ | v
  · rw [hT] at h
    rw [roH_none hT, roH_none h]
    refine Coupled.of_joint ((unif Out).map fun v => ((v, Function.update T x (some v)), (v, Function.update T' x (some v))))
      (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl) fun c hc => ?_
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact ⟨rfl, rfl, rfl, .inl rfl⟩
  · rw [hT] at h
    rw [roH_some hT, roH_some h]
    exact Coupled.pure ⟨rfl, (Function.update_eq_self_iff.2 hT.symm).symm, (Function.update_eq_self_iff.2 h.symm).symm,
      .inr rfl⟩
/-- A draw on the first side against a call on the second: one value if the second table lacks the point. -/
theorem rc_sample_call (x : Bytes) (T T' : Tb) :
    RC (fun r r' => r.2 = T ∧ ((r.1 = r'.1 ∧ T' x = none ∧ r'.2 = Function.update T' x (some r.1)) ∨
      (T' x ≠ none ∧ r'.2 = T'))) (sample (unif Out)) (call x) T T' := by
  unfold RC; rw [lawWith_sample, lawWith_call]
  rcases h : T' x with _ | o
  · rw [roH_none h]
    refine Coupled.of_joint ((unif Out).map fun v => ((v, T), (v, Function.update T' x (some v))))
      (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl) fun c hc => ?_
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  · rw [roH_some h]
    refine Coupled.of_joint (((unif Out).map fun v => (v, T)).map fun a => (a, (o, T')))
      (by rw [PMF.map_comp]; exact PMF.map_id _) (by rw [PMF.map_comp]; exact PMF.map_const _ _) fun c hc => ?_
    obtain ⟨a', ha', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha'
    exact ⟨rfl, .inr ⟨by simp, rfl⟩⟩
/-- A call on the second side at a point its table holds. -/
theorem rc_call_present_right {x : Bytes} {T T' : Tb} {v : Out} (h : T' x = some v) (a : α) :
    RC (fun r r' => r.1 = a ∧ r.2 = T ∧ r'.1 = v ∧ r'.2 = T') (pure a) (call x) T T' := by
  unfold RC; rw [lawWith_call, lawWith_pure, roH_some h]; exact Coupled.pure ⟨rfl, rfl, rfl, rfl⟩
/-- A step on the second side only. -/
theorem rc_bind_right {R₁ : Unit × Tb → β × Tb → Prop} {R : γ × Tb → δ × Tb → Prop} {q : P γ} {q' : P β}
    {f' : β → P δ} {T T' : Tb} (h : RC R₁ (pure ()) q' T T') (hf : ∀ r r', R₁ r r' → RC R q (f' r'.1) r.2 r'.2) :
    RC R q (q' >>= f') T T' := by
  have := rc_bind (f := fun _ => q) h hf
  simpa using this
/-- What a call of `H` at a point leaves: the table with the answer kept, and the kept answer if there was one. -/
theorem mem_roH {x : Bytes} {T : Tb} {r : Out × Tb} (hr : r ∈ (roH x T).support) :
    r.2 = Function.update T x (some r.1) ∧ ∀ v, T x = some v → r.1 = v := by
  rcases h : T x with _ | v
  · rw [roH_none h, PMF.mem_support_map_iff] at hr; obtain ⟨v, -, rfl⟩ := hr; simp
  · rw [roH_some h, PMF.mem_support_pure_iff] at hr; subst hr
    exact ⟨(Function.update_eq_self_iff.2 h.symm).symm, fun v' e => Option.some.inj e⟩

/-- The two runs are coupled along `R` except with chance `ε`. -/
def RCe (R : α × Tb → β × Tb → Prop) (ε : ℝ≥0∞) (q : P α) (q' : P β) (T T' : Tb) : Prop :=
  Coupled R 1 ε (lawWith roH q T) (lawWith roH q' T')

theorem rce_of_rc {R : α × Tb → β × Tb → Prop} {q : P α} {q' : P β} {T T' : Tb} (h : RC R q q' T T') :
    RCe R 0 q q' T T' := h

theorem rce_mono {R R' : α × Tb → β × Tb → Prop} {ε ε' : ℝ≥0∞} {q : P α} {q' : P β} {T T' : Tb} (h : RCe R ε q q' T T')
    (hR : ∀ r r', R r r' → R' r r') (he : ε ≤ ε') : RCe R' ε' q q' T T' := Coupled.mono h hR le_rfl he

theorem rce_bind {R₁ : α × Tb → β × Tb → Prop} {R : γ × Tb → δ × Tb → Prop} {ε₁ ε₂ : ℝ≥0∞} {q : P α} {q' : P β}
    {f : α → P γ} {f' : β → P δ} {T T' : Tb} (h : RCe R₁ ε₁ q q' T T')
    (hf : ∀ r r', R₁ r r' → RCe R ε₂ (f r.1) (f' r'.1) r.2 r'.2) : RCe R (ε₁ + ε₂) (q >>= f) (q' >>= f') T T' := by
  unfold RCe at *
  rw [lawWith_seq, lawWith_seq]
  have := h.bind (f := fun r => lawWith roH (f r.1) r.2) (f' := fun r => lawWith roH (f' r.1) r.2) hf
  simpa using this

/-- A coupling from a joint law whose pairs are related except with chance `ε`. -/
theorem Coupled.of_joint_err {R : α → β → Prop} {p : PMF α} {p' : PMF β} (J : PMF (α × β)) (h1 : J.map Prod.fst = p)
    (h2 : J.map Prod.snd = p') {ε : ℝ≥0∞} (hε : mean J (fun c => ind (¬ R c.1 c.2)) ≤ ε) : Coupled R 1 ε p p' := by
  intro F F' hF h
  rw [← h1, ← h2, mean_map, mean_map, one_mul]
  calc mean J (fun c => F c.1) ≤ mean J (fun c => F' c.2 + ind (¬ R c.1 c.2)) := mean_mono _ fun c _ => by
        by_cases r : R c.1 c.2
        · rw [ind_neg (not_not.2 r), add_zero]; exact h _ _ r
        · rw [ind_pos r]; exact (hF _).trans le_add_self
    _ = mean J (fun c => F' c.2) + mean J (fun c => ind (¬ R c.1 c.2)) := mean_add _ _ _
    _ ≤ _ := by gcongr
end Freshet.Tools
