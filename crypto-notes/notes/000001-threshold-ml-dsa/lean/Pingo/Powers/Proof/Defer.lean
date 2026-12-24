import Pingo.Powers.Proof.Truths
/-! A family of middle games, drawn given what has been shown, is one game with lazy draws. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
open Engine.Proof (on_passes)
variable {G : Setting} {P : G.Label → G.Group → Prop} {σ : G.Secrets}
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- Uniform sums, the points `b` and the secrets `σ`. -/
def lazyRules (σ : G.Secrets) (b : Fin G.T → G.Output) : Rules G :=
  ⟨fun _ _ L v => (unif G.Msg).map (keep L (v.len + 1)), fun _ _ _ => b, σ⟩

variable (G) in
/-- A law of the points at a first pass, by known streams, layout and view. -/
abbrev PtsLaw := G.Table → G.Lay → G.View → PMF (Fin G.T → G.Output)

/-- The points that a call may fix. -/
def lazyBits (μ : PtsLaw G) : G.Call → Mid G → PMF (Fin G.T → G.Output)
  | .verdict i ν _, s =>
    match s.runs i ν with
    | .live L _ v => μ s.table L v
    | _ => .pure 0
  | _, _ => .pure 0

/-- The host with lazy draws. -/
def lazyGen (σ : G.Secrets) (μ : PtsLaw G) (c : G.Call) (s : Mid G) : PMF (Call.Ans G c × Mid G) :=
  (lazyBits μ c s).bind fun b => gen (lazyRules σ b) c s

/-- The family `ρ`, drawn given `K`, makes the lazy draws on sound states. -/
structure Defers (P : G.Label → G.Group → Prop) (σ : G.Secrets) (μ : PtsLaw G) (ρ : Ω → Rules G) (K : Mid G → Ω → Prop) : Prop where
  secrets : ∀ ω, (ρ ω).secrets = σ
  static : ∀ s s' : Mid G, s'.hist = s.hist → s'.log = s.log → s'.shown = s.shown → s'.known = s.known → K s' = K s
  empty : ∀ s : Mid G, (∀ i ν h, s.hist i ν ≠ some h) → (∀ pid b, s.shown pid ≠ some b) → ∀ ω, K s ω
  step : ∀ s ω c (o : Call.Ans G c × Mid G), Inv s → K s ω → o ∈ (gen (ρ ω) c s).support → Clean o.2.tab → K o.2 ω
  send : ∀ s i ν h b, Inv s → Ready s i ν h → ¬ Flawed P h.L h.j h.v → (∃ ω, K s ω) → ∀ F : G.Out × G.Log → Ω → ℝ≥0∞,
    mean (given (unif Ω) (K s)) (fun ω => mean ((ρ ω).send s.table s.log h.L h.j h.v) (F · ω)) =
      mean ((lazyRules σ b).send s.table s.log h.L h.j h.v) fun o => mean (given (unif Ω) (K (s.after i ν h o.2))) (F o)
  pass : ∀ s i ν L j v y, Inv s → Sound P σ s → s.runs i ν = .live L j v → ¬ v.len < 31 → s.log.Passes s.table L j v y →
    (∃ ω, K s ω) → ∀ F : Mid G → Ω → ℝ≥0∞,
    mean (given (unif Ω) (K s)) (fun ω => F (s.pass i ν L j v ((ρ ω).pts s.table L v)) ω) =
      mean (μ s.table L v) fun b => mean (given (unif Ω) (K (s.pass i ν L j v b))) (F (s.pass i ν L j v b))

variable {μ : PtsLaw G} {ρ : Ω → Rules G} {K : Mid G → Ω → Prop} {s : Mid G}

/-- The gate after a sound state. -/
def door (P : G.Label → G.Group → Prop) (σ : G.Secrets) (s : Mid G) (y : ℝ≥0∞) : ℝ≥0∞ := ind (Inv s) * if Sound P σ s then y else 1

theorem gate_eq (h : Sound P σ s) (s' : Mid G) (y : ℝ≥0∞) : gate Inv (Sound P σ) s s' y = door P σ s' y := by
  simp only [gate, door, h, true_and, ite_not]

theorem mean_door {β : Type} (p : PMF β) (s : Mid G) (f : β → ℝ≥0∞) :
    mean p (fun b => door P σ s (f b)) = door P σ s (mean p f) := by
  unfold door
  rw [mean_mul]
  split_ifs
  · rfl
  · rw [mean_const]

theorem still {A : Type} (μ : PMF (A × Mid G)) (e : ∀ r ∈ μ.support, K r.2 = K s) (F : A × Mid G → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => mean μ fun r => door P σ r.2 (F r ω)) =
      mean μ fun r => door P σ r.2 (mean (given (unif Ω) (K r.2)) (F r)) := by
  rw [mean_comm]
  exact mean_congr _ fun r hr => by rw [mean_door, e r hr]

theorem still_pure {A : Type} (r : A × Mid G) (e : K r.2 = K s) (F : A × Mid G → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => mean (.pure r) fun r => door P σ r.2 (F r ω)) =
      mean (.pure r) fun r => door P σ r.2 (mean (given (unif Ω) (K r.2)) (F r)) :=
  still _ (fun r' hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr, e]) F

theorem Defers.sends (D : Defers P σ μ ρ K) (hs : Inv s) (ne : ∃ ω, K s ω) {T : Tb G}
    (e : ∀ z a, s.tab z = some a → T z = some a) {i ν h} (hr : Ready (s.at T) i ν h) (b) (F : G.Out × Mid G → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => mean ((s.at T).sends (ρ ω) i ν h) fun r => door P σ r.2 (F r ω)) =
      mean ((s.at T).sends (lazyRules σ b) i ν h) fun r => door P σ r.2 (mean (given (unif Ω) (K r.2)) (F r)) := by
  simp only [Mid.sends, mean_map]
  by_cases hc : Clean T
  · by_cases nf : Flawed P h.L h.j h.v
    · have one : ∀ (ρ : Rules G) (f : G.Out × G.Log → ℝ≥0∞), mean (ρ.send (s.at T).table (s.at T).log h.L h.j h.v)
          (fun o => door P σ ((s.at T).after i ν h o.2) (f o)) = 1 := fun ρ f =>
        (mean_congr _ fun o ho => by
          rw [door, ind_pos ((hs.at e hc).after hr ho), one_mul, if_neg fun a => (a i ν h (hist_self _ _)).1 _ le_rfl (by
            rwa [cut_self])]).trans (mean_const _ _)
      simp only [one, mean_const]
    · have k : K (s.at T) = K s := D.static _ _ rfl rfl rfl rfl
      rw [← k] at ne ⊢
      rw [D.send (s.at T) i ν h b (hs.at e hc) hr nf ne fun o ω =>
        door P σ ((s.at T).after i ν h o.2) (F (o.1, (s.at T).after i ν h o.2) ω)]
      exact mean_congr _ fun o _ => mean_door ..
  · have z : ∀ l y, door P σ ((s.at T).after i ν h l) y = 0 := fun l y => by rw [door, ind_neg fun a => hc a.clean, zero_mul]
    simp only [z, mean_const]

theorem Defers.defer (D : Defers P σ μ ρ K) (hs : Inv s) (so : Sound P σ s) (ne : ∃ ω, K s ω) (c : G.Call)
    (F : Call.Ans G c × Mid G → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => mean (gen (ρ ω) c s) fun r => door P σ r.2 (F r ω)) =
      mean (lazyGen σ μ c s) fun r => door P σ r.2 (mean (given (unif Ω) (K r.2)) (F r)) := by
  cases c with
  | hash z =>
    simp only [lazyGen, lazyBits, PMF.pure_bind, gen]
    refine still _ (fun r hr => ?_) F
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact D.static _ _ rfl rfl rfl rfl
  | fix k =>
    simp only [lazyGen, lazyBits, PMF.pure_bind, gen]
    refine still_pure _ ?_ F
    split_ifs with e
    · rfl
    · have h1 : ∀ i ν h, s.hist i ν ≠ some h := fun i ν h hh => e (hs.entry _ _ _ hh).2.1
      have h2 : ∀ pid b, s.shown pid ≠ some b := fun pid b hb => by
        obtain ⟨i, ν, o, k⟩ := (hs.shown pid).1 (by simp [hb])
        obtain ⟨h, hh, -⟩ := hs.passed _ _ _ _ k
        exact h1 _ _ _ hh
      exact funext fun ω => propext (iff_of_true (D.empty _ (by exact h1) (by exact h2) ω) (D.empty _ h1 h2 ω))
  | draw i =>
    simp only [lazyGen, lazyBits, PMF.pure_bind, gen]
    split_ifs
    · refine still _ (fun r hr => ?_) F
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact D.static _ _ rfl rfl rfl rfl
    · exact still_pure _ (by rfl) F
  | start i ν x =>
    simp only [lazyGen, lazyBits, PMF.pure_bind, gen]
    split_ifs with k
    · cases e : opens i ν x with
      | none => exact still_pure _ (by exact D.static _ _ rfl rfl rfl rfl) F
      | some y =>
        obtain ⟨L, j⟩ := y
        simp only [mean_bind, mean_map]
        rw [mean_comm]
        exact mean_congr _ fun r hr => D.sends hs ne (ro_extends hr) (ready_start hs k e hr) _
          fun o => F (some (r.1, o.1), o.2)
    · exact still_pure _ (by rfl) F
  | reply i ν e =>
    simp only [lazyGen, lazyBits, PMF.pure_bind, gen]
    split
    · next L j v h hl hh =>
      split_ifs with lt
      · simp only [mean_bind]
        rw [mean_comm]
        refine mean_congr _ fun r hr => ?_
        split
        · exact still_pure _ (by exact D.static _ _ rfl rfl rfl rfl) F
        · next v' e' => exact D.sends hs ne (advance_extends hr) (ready_reply hs hl hh lt hr e') _ F
      · exact still_pure _ (by rfl) F
    · exact still_pure _ (by rfl) F
  | verdict i ν y =>
    simp only [lazyGen, lazyBits, gen]
    cases k : s.runs i ν with
    | live L j v =>
      simp only
      split_ifs with lt hp
      · rw [PMF.bind_const]; exact still_pure _ (by rfl) F
      · simp only [mean_bind, mean_pure]
        rw [D.pass s i ν L j v y hs so k lt hp ne fun s' ω => door P σ s' (F ((), s') ω)]
        exact mean_congr _ fun b _ => mean_door ..
      · rw [PMF.bind_const]; exact still_pure _ (by exact D.static _ _ rfl rfl rfl rfl) F
    | _ => simp only [PMF.pure_bind]; exact still_pure _ (by rfl) F
  | result i ν => simp only [lazyGen, lazyBits, PMF.pure_bind, gen]; exact still_pure _ (by rfl) F
  | pieces A pid =>
    simp only [lazyGen, lazyBits, PMF.pure_bind, gen, D.secrets]; exact still_pure _ (by rfl) F
  | plain A x =>
    simp only [lazyGen, lazyBits, PMF.pure_bind, gen, D.secrets]
    refine still _ (fun r hr => ?_) F
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact D.static _ _ rfl rfl rfl rfl

theorem Defers.nonempty (D : Defers P σ μ ρ K) (hs : Inv s) (so : Sound P σ s) (ne : ∃ ω, K s ω) {c : G.Call}
    {r : Call.Ans G c × Mid G} (hr : r ∈ (lazyGen σ μ c s).support) (hi : Inv r.2) (so' : Sound P σ r.2) : ∃ ω, K r.2 ω := by
  by_contra n
  have h := D.defer hs so ne c fun r ω => ind (K r.2 ω)
  have one : mean (given (unif Ω) (K s)) (fun ω => mean (gen (ρ ω) c s) fun r => door P σ r.2 (ind (K r.2 ω))) =
      mean (given (unif Ω) (K s)) fun ω => mean (gen (ρ ω) c s) fun r => door P σ r.2 1 :=
    mean_congr _ fun ω hω => mean_congr _ fun o ho => by
      by_cases a : Inv o.2
      · rw [ind_pos (D.step s ω c o hs (on_passes ne hω) ho a.clean)]
      · simp only [door, ind_neg a, zero_mul]
  rw [one, D.defer hs so ne c fun _ _ => 1] at h
  have le : mean (lazyGen σ μ c s) (fun o => door P σ o.2 (mean (given (unif Ω) (K o.2)) fun ω => ind (K o.2 ω))) +
      mean (lazyGen σ μ c s) (fun o => ind (o = r)) ≤
      mean (lazyGen σ μ c s) (fun o => door P σ o.2 (mean (given (unif Ω) (K o.2)) fun ω => ind (K o.2 ω))) + 0 := by
    rw [add_zero, ← mean_add]
    conv_rhs => rw [← h]
    refine mean_mono _ fun o _ => ?_
    by_cases e : o = r
    · subst e
      simp only [door, ind_pos hi, if_pos so', one_mul, mean_const, ind_neg fun k => n ⟨_, k⟩, zero_add, ind_le_one]
    · rw [ind_neg e, add_zero, mean_const]
      unfold door
      gcongr
      split_ifs
      · exact mean_ind_le_one ..
      · rfl
  have fin := mean_ne_top (lazyGen σ μ c s) (g := fun o => door P σ o.2 (mean (given (unif Ω) (K o.2)) fun ω => ind (K o.2 ω)))
    fun o => (mul_le_mul' (ind_le_one _) (by split_ifs; exact mean_ind_le_one ..; rfl)).trans (one_mul _).le
  have := (ENNReal.add_le_add_iff_left fin).1 le
  rw [mean_ind_eq] at this
  exact hr (nonpos_iff_eq_zero.1 this)

/-- Two families that make the lazy draws give one mean on runs with no collision. -/
theorem Defers.le {Ω' : Type} [Fintype Ω'] [Nonempty Ω'] {ρ' : Ω' → Rules G} {K' : Mid G → Ω' → Prop} (D : Defers P σ μ ρ K)
    (D' : Defers P σ μ ρ' K') {α : Type} (A : Prog G.Call (Call.Ans G) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (unif Ω) (fun ω => val (gen (ρ ω)) (gate Inv (Sound P σ)) g A (Mid.first G)) ≤
      mean (unif Ω') fun ω => val (gen (ρ' ω)) (gate Inv (Sound P σ)) g A (Mid.first G) := by
  let Z := {s : Mid G // Inv s ∧ Sound P σ s ∧ (∃ ω, K s ω) ∧ ∃ ω, K' s ω}
  have step : ∀ c (z : Z), Step (family fun ω => gen (ρ ω)) (family fun ω => gen (ρ' ω))
      (fun s s' => gate Inv (Sound P σ) s.1 s'.1) (fun s s' => gate Inv (Sound P σ) s.1 s'.1)
      (fun z : Z => (given (unif Ω) (K z.1)).map (z.1, ·)) (fun z => (given (unif Ω') (K' z.1)).map (z.1, ·)) c z 0
      fun _ => 0 := by
    rintro c ⟨s, hs, so, n, n'⟩ u u' - hz
    simp only [mean_map, family, add_zero, gate_eq so] at hz ⊢
    rw [D.defer hs so n c fun r ω => u r.1 (r.2, ω), D'.defer hs so n' c fun r ω => u' r.1 (r.2, ω)]
    refine mean_mono _ fun r hr => ?_
    unfold door
    by_cases a : Inv r.2
    · split_ifs with b
      · exact mul_le_mul_right (hz r.1 ⟨r.2, a, b, D.nonempty hs so n hr a b, D'.nonempty hs so n' hr a b⟩) _
      · rfl
    · simp only [ind_neg a, zero_mul, le_refl]
  have e := D.empty (Mid.first G) (fun _ _ _ h => nomatch h) fun _ _ h => nomatch h
  have e' := D'.empty (Mid.first G) (fun _ _ _ h => nomatch h) fun _ _ h => nomatch h
  have := link_exact (fun s s' y hy => small_gate Inv (Sound P σ) _ _ y hy) step hg A
    ⟨Mid.first G, Inv.first, fun _ _ _ h => (nomatch h), ⟨Classical.arbitrary _, e _⟩, Classical.arbitrary _, e' _⟩
  simp only [mean_map] at this
  rwa [on_all e, on_all e', funext fun ω => val_family (fun ω => gen (ρ ω)) (fun _ => gate Inv (Sound P σ)) g A _ ω,
    funext fun ω => val_family (fun ω => gen (ρ' ω)) (fun _ => gate Inv (Sound P σ)) g A _ ω] at this

end Pingo.Powers.Proof
