import Pingo.Engine.Proof.Truths
import Pingo.Engine.Proof.MiddleTools
/-! A family of middle games, drawn given what has been shown, is one game with lazy draws. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- Uniform sums, and the bits `b`. -/
def lazyRules (b : G.Group → G.Bits) : Rules G := ⟨fun _ _ L v => (unif G.Msg).map (keep L (v.len + 1)), fun _ _ => b⟩

/-- The law of the bits at a first pass on the view `v`. -/
def bitsLaw (known : G.Table) (L : G.Lay) (v : G.View) : PMF (G.Group → G.Bits) :=
  ((given (unif ((G.Group → G.Bits) × (G.Att → G.circ.Fair → Bit))) fun y =>
    Pool.masked ⟨L, fun a => (G.circ.coin (y.2 a) : ℤ), ∅, none⟩ (pick y.1 (known.bits v.pid)) = shownCoins v.seen).map
      Prod.fst).map fun b => pick b (known.bits v.pid)

/-- The bits that a call may show. -/
def lazyBits : G.Call → Mid G → PMF (G.Group → G.Bits)
  | .verdict i ν _, s =>
    match s.runs i ν with
    | .live L _ v => bitsLaw s.table L v
    | _ => .pure fun _ _ _ _ => false
  | _, _ => .pure fun _ _ _ _ => false

/-- The host with lazy draws. -/
def lazyGen (c : G.Call) (s : Mid G) : PMF (Call.Ans G c × Mid G) := (lazyBits c s).bind fun b => gen (lazyRules b) c s

/-- The family `ρ`, drawn given `K`, makes the lazy draws. -/
structure Defers (ρ : Ω → Rules G) (K : Mid G → Ω → Prop) : Prop where
  static : ∀ s s' : Mid G, s'.hist = s.hist → s'.log = s.log → s'.shown = s.shown → s'.known = s.known → K s' = K s
  empty : ∀ s : Mid G, (∀ i ν h, s.hist i ν ≠ some h) → (∀ pid b, s.shown pid ≠ some b) → ∀ ω, K s ω
  step : ∀ s ω c (o : Call.Ans G c × Mid G), Inv s → K s ω → o ∈ (gen (ρ ω) c s).support → Clean o.2.tab → K o.2 ω
  send : ∀ s i ν h b, Inv s → Ready s i ν h → (∃ ω, K s ω) → ∀ F : G.Out × G.Log → Ω → ℝ≥0∞,
    mean (given (unif Ω) (K s)) (fun ω => mean ((ρ ω).send s.table s.log h.L h.j h.v) (F · ω)) =
      mean ((lazyRules b).send s.table s.log h.L h.j h.v) fun o => mean (given (unif Ω) (K (s.after i ν h o.2))) (F o)
  pass : ∀ s i ν L j v y, Inv s → s.runs i ν = .live L j v → ¬ v.len < last L → s.log.Passes s.table L j v y →
    (∃ ω, K s ω) → ∀ F : Mid G → Ω → ℝ≥0∞,
    mean (given (unif Ω) (K s)) (fun ω => F (s.pass i ν v ((ρ ω).bits s.table v.pid)) ω) =
      mean (bitsLaw s.table L v) fun b => mean (given (unif Ω) (K (s.pass i ν v b))) (F (s.pass i ν v b))

variable {ρ : Ω → Rules G} {K : Mid G → Ω → Prop} {s : Mid G}

theorem still {A : Type} (μ : PMF (A × Mid G)) (e : ∀ r ∈ μ.support, K r.2 = K s) (F : A × Mid G → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => mean μ fun r => ind (Inv r.2) * F r ω) =
      mean μ fun r => ind (Inv r.2) * mean (given (unif Ω) (K r.2)) (F r) := by
  rw [mean_comm]
  exact mean_congr _ fun r hr => by rw [mean_mul, e r hr]

theorem still_pure {A : Type} (r : A × Mid G) (e : K r.2 = K s) (F : A × Mid G → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => mean (.pure r) fun r => ind (Inv r.2) * F r ω) =
      mean (.pure r) fun r => ind (Inv r.2) * mean (given (unif Ω) (K r.2)) (F r) :=
  still _ (fun r' hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr, e]) F

theorem Defers.sends (D : Defers ρ K) (hs : Inv s) (ne : ∃ ω, K s ω) {T : Tb G} (e : ∀ z a, s.tab z = some a → T z = some a)
    {i ν h} (hr : Ready (s.at T) i ν h) (b) (F : G.Out × Mid G → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => mean ((s.at T).sends (ρ ω) i ν h) fun r => ind (Inv r.2) * F r ω) =
      mean ((s.at T).sends (lazyRules b) i ν h) fun r => ind (Inv r.2) * mean (given (unif Ω) (K r.2)) (F r) := by
  simp only [Mid.sends, mean_map]
  by_cases hc : Clean T
  · have k : K (s.at T) = K s := D.static _ _ rfl rfl rfl rfl
    rw [← k] at ne ⊢
    rw [D.send (s.at T) i ν h b (hs.at e hc) hr ne fun o ω =>
      ind (Inv ((s.at T).after i ν h o.2)) * F (o.1, (s.at T).after i ν h o.2) ω]
    exact mean_congr _ fun o _ => mean_mul ..
  · have z : ∀ l, ind (Inv ((s.at T).after i ν h l)) = 0 := fun l => ind_neg fun a => hc a.clean
    simp only [z, zero_mul, mean_const]

theorem Defers.defer (D : Defers ρ K) (hs : Inv s) (ne : ∃ ω, K s ω) (c : G.Call) (F : Call.Ans G c × Mid G → Ω → ℝ≥0∞) :
    mean (given (unif Ω) (K s)) (fun ω => mean (gen (ρ ω) c s) fun r => ind (Inv r.2) * F r ω) =
      mean (lazyGen c s) fun r => ind (Inv r.2) * mean (given (unif Ω) (K r.2)) (F r) := by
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
        rw [D.pass s i ν L j v y hs k lt hp ne fun s' ω => ind (Inv s') * F ((), s') ω]
        exact mean_congr _ fun b _ => mean_mul ..
      · rw [PMF.bind_const]; exact still_pure _ (by exact D.static _ _ rfl rfl rfl rfl) F
    | _ => simp only [PMF.pure_bind]; exact still_pure _ (by rfl) F
  | result i ν => simp only [lazyGen, lazyBits, PMF.pure_bind, gen]; exact still_pure _ (by rfl) F
  | bits A pid => simp only [lazyGen, lazyBits, PMF.pure_bind, gen]; exact still_pure _ (by rfl) F

theorem Defers.nonempty (D : Defers ρ K) (hs : Inv s) (ne : ∃ ω, K s ω) {c : G.Call} {r : Call.Ans G c × Mid G}
    (hr : r ∈ (lazyGen c s).support) (hi : Inv r.2) : ∃ ω, K r.2 ω := by
  by_contra n
  have h := D.defer hs ne c fun r ω => ind (¬ K r.2 ω)
  have z : mean (given (unif Ω) (K s)) (fun ω => mean (gen (ρ ω) c s) fun r => ind (Inv r.2) * ind (¬ K r.2 ω)) = 0 :=
    nonpos_iff_eq_zero.1 (mean_le _ fun ω hω => mean_le _ fun o ho => by
      by_cases a : Inv o.2
      · rw [ind_neg (not_not.2 (D.step s ω c o hs (on_passes ne hω) ho a.clean)), mul_zero]
      · rw [ind_neg a, zero_mul])
  rw [z] at h
  have le : mean (lazyGen c s) (fun o => ind (o = r)) ≤ 0 := h ▸ mean_mono _ fun o _ => by
    by_cases e : o = r
    · subst e
      rw [ind_pos rfl, ind_pos hi, one_mul]
      exact le_mean _ fun ω _ => (ind_pos fun k => n ⟨ω, k⟩).ge
    · rw [ind_neg e]; exact zero_le
  rw [mean_ind_eq] at le
  exact hr (nonpos_iff_eq_zero.1 le)

theorem on_all {W : Type} [Fintype W] [Nonempty W] {t : W → Prop} (h : ∀ w, t w) : given (unif W) t = unif W :=
  ext_mean fun φ => by
    have k := mul_mean_given (unif W) t φ
    rwa [← mean_ind, mean_congr _ fun w _ => ind_pos (h w), mean_const, one_mul,
      mean_congr (unif W) fun w _ => if_pos (h w)] at k

/-- Two families that make the lazy draws give one mean on runs with no collision. -/
theorem Defers.le {Ω' : Type} [Fintype Ω'] [Nonempty Ω'] {ρ' : Ω' → Rules G} {K' : Mid G → Ω' → Prop} (D : Defers ρ K)
    (D' : Defers ρ' K') {α : Type} (A : Prog G.Call (Call.Ans G) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (unif Ω) (fun ω => val (gen (ρ ω)) Inv g A (Mid.first G)) ≤
      mean (unif Ω') fun ω => val (gen (ρ' ω)) Inv g A (Mid.first G) := by
  let Z := {s : Mid G // Inv s ∧ (∃ ω, K s ω) ∧ ∃ ω, K' s ω}
  have step : ∀ c (z : Z), Step (family fun ω => gen (ρ ω)) (family fun ω => gen (ρ' ω)) (fun s => Inv s.1) (fun s => Inv s.1)
      (fun z : Z => (given (unif Ω) (K z.1)).map (z.1, ·)) (fun z => (given (unif Ω') (K' z.1)).map (z.1, ·)) c z 0
      fun _ => 0 := by
    rintro c ⟨s, hs, n, n'⟩ u u' - hz
    simp only [mean_map, family, add_zero] at hz ⊢
    rw [D.defer hs n c fun r ω => u r.1 (r.2, ω), D'.defer hs n' c fun r ω => u' r.1 (r.2, ω)]
    refine mean_mono _ fun r hr => ?_
    by_cases a : Inv r.2
    · exact mul_le_mul_right (hz r.1 ⟨r.2, a, D.nonempty hs n hr a, D'.nonempty hs n' hr a⟩) _
    · simp only [ind_neg a, zero_mul, le_refl]
  have e := D.empty (Mid.first G) (fun _ _ _ h => nomatch h) fun _ _ h => nomatch h
  have e' := D'.empty (Mid.first G) (fun _ _ _ h => nomatch h) fun _ _ h => nomatch h
  have := link_exact step hg A ⟨Mid.first G, Inv.first, ⟨Classical.arbitrary _, e _⟩, Classical.arbitrary _, e' _⟩
  simp only [mean_map, val_family] at this
  rwa [on_all e, on_all e'] at this

end Pingo.Engine.Proof
