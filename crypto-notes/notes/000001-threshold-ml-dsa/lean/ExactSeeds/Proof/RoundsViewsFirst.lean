import ExactSeeds.Proof.Runs
/-! # A run on the first attempts of a batch, over the ideal preparation -/
noncomputable section
namespace ExactSeeds.Proof.Runs
open Classical Finset Function Common Protocol Completes Loop
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal

/-- A value that reads the first of many draws has the mean that fewer draws give. -/
theorem mean_many_first {α : Type} (p : PMF α) (d : α) {m k : ℕ} (h : m ≤ k) {g : (ℕ → α) → ℝ≥0∞}
    (hg : ∀ v v', (∀ i < m, v i = v' i) → g v = g v') : mean (many k p d) g = mean (many m p d) g := by
  induction m generalizing k g with
  | zero => rw [show g = fun _ => g fun _ => d from funext fun v => hg _ _ nofun, mean_const, mean_const]
  | succ m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show k ≠ 0 by omega)
    simp only [many_succ, mean_bind, mean_map]
    refine congrArg _ (funext fun a => ih (by omega) fun v v' e => hg _ _ fun i hi => ?_)
    cases i with
    | zero => rfl
    | succ i => exact e i (by omega)

variable {E : Scene} {x : Session E.Γ E.ρ} {k m g : ℕ}
theorem ready_prefix (F : Fits E.C E.s x) (hm : 0 < m) (mk : m ≤ k) (hg : 0 < g) (w p) :
    Ready (x.request m g) 0 (batched (approvedBy x.S x.msg (State.start (Held.empty E.ρ))) (x.first k g) w p) := by
  have R := ready_request F (hm.trans_le mk) hg w p
  have sub : (x.request m g).attempts ⊆ (x.request k g).attempts := List.map_subset _ (List.range_subset.2 mk)
  refine ⟨online_of_fits F rfl, fun j hj => ?_, R.length, fun y hy => R.own y (sub hy), R.clean⟩
  obtain ⟨a, b, c, d, -, -, e, f, ready, free, ⟨prep, h₁, h₂⟩, h₃⟩ := R.may j hj
  exact ⟨a, b, c, d, by simpa [Session.request] using hm.ne', nodup_names m, e, f, fun y hy => ready y (sub hy), free,
    ⟨prep, h₁, fun y hy => h₂ y (List.mem_append.2 ((List.mem_append.1 hy).imp_left (sub ·)))⟩, h₃⟩
theorem output_prefix (F : Fits E.C E.s x) (mk : m ≤ k) (kp f v ω ζ) :
    inTurn (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu x.msg) ((List.range m).map fun i => join (kp i) (f i))
      ((List.range g).map fun i p => (v i p).val + x.named i p) =
    pure (output (x.request m g) (laid E (x.first k g) 0 x.named (Held.empty E.ρ) kp f v ω ζ)) := by
  rw [← output_eq marks F.short.2 (small_of_valid F.valid), Session.request, List.map_map, List.map_map]
  · congr 1
    exact List.map_congr_left fun i hi => (values_first ((List.mem_range.1 hi).trans_le mk)).2.symm
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact (values_first ((List.mem_range.1 hi).trans_le mk)).1
  · intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact gate_range (F.named i) (v i)
/-- A batch of `k` attempts and a run on the first `m` have the outcome of a batch and a run on `m` attempts. -/
theorem law_prefix (F : Fits E.C E.s x) (hm : 0 < m) (mk : m ≤ k) (hg : 0 < g) (hc : k ≤ E.cap) (z : E.ρ.Z) :
    law ((fun r => ((r.1.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed}) : Outcome)) <$>
      (toAll E.Γ E.ρ E.C x.S (.approve · x.msg) >>= fun _ => batch E.Γ E.ρ E.C 0 (x.first k g) z x.named >>= fun _ =>
        run E.H E.Γ E.ρ E.C E.pk (x.request m g) 0).serve E.host (State.start (Held.empty E.ρ))) =
      outcome E.H E.C E.cap E.a E.s (sign E.H E.C · x m g) := by
  rw [signs E.H E.Γ E.ρ E.C E.cap E.a E.s x m g F hm hg (mk.trans hc), expected_eq, law_draws]
  refine ((same_first (x := { x with z := z }) (g := g) ⟨F.1, F.2, F.3, F.4, F.5⟩ hc _ _
    (fun kp f v => (fun o => (o, {y | ∃ σ ∈ o, y = (x.msg, σ)}, {x.msg})) <$> inTurn (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s
      (E.mu x.msg) ((List.range m).map fun i => join (kp i) (f i)) ((List.range g).map fun i p => (v i p).val + x.named i p))
    fun kp f v ω ζ p => ?_).env_law Env.closed).trans (ext_mean fun φ => ?_)
  · obtain ⟨o, st, e, R⟩ := ends_run (ready_prefix F hm mk hg (laid E (x.first k g) 0 x.named (Held.empty E.ρ) kp f v ω ζ) p)
    erw [e, output_prefix F mk kp f v ω ζ]
    simp only [map_pure]
    erw [← R.out]
    refine .of_eq (congrArg pure (outcome_eq (fun y => (R.given y).trans (or_iff_right List.not_mem_nil))
      (fun m hm => (R.settles.only m hm).resolve_left List.not_mem_nil) ?_))
    exact R.settles.new (0, 0) rfl (R.settled _ (List.mem_map.2 ⟨0, List.mem_range.2 hm, rfl⟩))
  · change mean (law _) φ = _
    simp only [law_draws, mean_bind, mean_map, law_map]
    refine (mean_many_first _ _ mk fun v v' e => ?_).trans (congrArg _ (funext fun v => mean_many_first _ _ mk fun u u' e => ?_))
    · have (a : ℕ → Vec 2 ℤ) : ((List.range m).map fun i => join (v i) (a i)) = (List.range m).map fun i => join (v' i) (a i) :=
        List.map_congr_left fun i hi => by rw [e i (List.mem_range.1 hi)]
      simp only [this]
    · rw [List.map_congr_left fun i hi => by rw [e i (List.mem_range.1 hi)]]
end ExactSeeds.Proof.Runs
