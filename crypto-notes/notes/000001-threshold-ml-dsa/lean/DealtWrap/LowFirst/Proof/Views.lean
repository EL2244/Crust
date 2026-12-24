import DealtWrap.LowFirst.Proof.Model
/-! # Tools for the single steps -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open SealedScalar (Moves costs_one)
open scoped ENNReal
set_option synthInstance.maxSize 4096

variable {S : Setting} (g : Ctx S)
theorem mean_reals (j : Ideal S) (φ : Real S → ℝ≥0∞) : mean (j.reals g) φ = mean (unif (Hid S)) fun h => φ (j.real g h) :=
  mean_map ..
/-! ## Public code -/
/-- The state with another table. -/
abbrev Ideal.withTable (j : Ideal S) (T : Table S) : Ideal S := ({ j.1 with table := T }, j.2)
variable {β : Type}
theorem real_public (p : Prog (Oracle S) Oracle.Answer β) (u : Real S) :
    lawWith realRead p u = (lawWith tab p u.2).map fun r => (r.1, u.1, r.2) := by
  induction p generalizing u with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw q k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask z k ih => simp only [lawWith, realRead, PMF.map_bind, PMF.bind_map, ih]; rfl
theorem ideal_public (p : Prog (Oracle S) Oracle.Answer β) (j : Ideal S) :
    lawWith idealRead p j = (lawWith tab p j.1.table).map fun r => (r.1, j.withTable r.2) := by
  induction p generalizing j with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw q k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask z k ih => simp only [lawWith, idealRead, PMF.map_bind, PMF.bind_map, ih]; rfl
theorem tab_none {z : Oracle S} {T : Table S} (h : T z = none) : tab z T = z.law.map fun v => (v, update T z (some v)) := by
  simp only [tab, Env.random, h]
theorem tab_some {z : Oracle S} {T : Table S} {v} (h : T z = some v) : tab z T = .pure (v, T) := by
  simp only [tab, Env.random, h]
theorem low_look (a) (z : Oracle S) (T : Table S) (h) :
    lawWith (low g a) (look z T) h = (tab z T).map (·, h) := by
  rcases e : T z with _ | v
  · rw [tab_none e]; simp only [look, e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [tab_some e]; simp only [look, e, lawWith_pure, PMF.pure_map]
/-- **Public code with at most `k` calls**, on both sides. -/
theorem Reads.run (rd : Reads) (good : g.Good) {N k n : ℕ} {p : Prog (Oracle S) Oracle.Answer β} (hp : Law.Calls (fun _ => true) p k)
    {j : Ideal S} (i : Inv g N (n + k) j) {F : β × Real S → ℝ≥0∞} {F' : β × Table S → ℝ≥0∞} (one : ∀ r, F r ≤ 1)
    (H : ∀ r ∈ (lawWith tab p j.1.table).support, Inv g N n (j.withTable r.2) →
      mean ((j.withTable r.2).reals g) (fun u => F (r.1, u)) ≤ F' r + Ψ (j.withTable r.2)) :
    mean (j.reals g) (fun u => mean (lawWith tab p u.2) fun r => F (r.1, u.1, r.2)) ≤
      mean (lawWith tab p j.1.table) F' + Ψ j + k * δ S N := by
  have := (Moves.run (Inv.mono (g := g) (N := N)) (fun z => rd S g N z good) (costs_one hp)).on i
    (F' := fun r => F' (r.1, r.2.1.table)) one fun r hr => by
      rw [ideal_public, PMF.mem_support_map_iff] at hr
      obtain ⟨y, hy, rfl⟩ := hr
      exact H y hy
  simpa only [real_public, ideal_public, mean_map] using this
/-- A read returns what the table holds afterwards, and keeps all entries. -/
theorem tab_holds {z : Oracle S} {T : Table S} {r} (hr : r ∈ (tab z T).support) : r.2 z = some r.1 := by
  rcases h : T z with _ | w
  · rw [tab_none h] at hr
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact update_self z (some w) T
  · rw [tab_some h] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr; exact h
theorem tab_grows {z : Oracle S} {T : Table S} {r} (hr : r ∈ (tab z T).support) (z' v) (e : T z' = some v) : r.2 z' = some v := by
  rcases h : T z with _ | w
  · rw [tab_none h] at hr
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (update_of_ne (fun c : z' = z => by subst c; cases e.symm.trans h) ..).trans e
  · rw [tab_some h] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr; exact e
theorem run_grows (p : Prog (Oracle S) Oracle.Answer β) {T : Table S} {r} (hr : r ∈ (lawWith tab p T).support) (z' v)
    (e : T z' = some v) : r.2 z' = some v :=
  lawWith_inv (h := tab) (Inv := fun T : Table S => T z' = some v) (fun _ _ i _ h => tab_grows h _ _ i) p e r hr

variable {g} {N n : ℕ} {j : Ideal S}
/-- A call that both sides answer alike with no change of state. -/
theorem idle {c : ℕ} {F : β × Real S → ℝ≥0∞} {F' : β × Ideal S → ℝ≥0∞} (i : Inv g N (n + c) j)
    (H : ∀ r j', Inv g N n j' → mean (j'.reals g) (fun s => F (r, s)) ≤ F' (r, j') + Ψ j') (r : β) :
    mean (j.reals g) (fun s => F (r, s)) ≤ F' (r, j) + Ψ j + c * δ S N :=
  (H r j (i.mono _ _ _ (Nat.le_add_right ..))).trans le_self_add
/-- A call of the oracle is a read. -/
theorem answers_oracle (rd : Reads) (z : Oracle S) : Answers (.oracle z) := fun g N good => by
  have e : realHost g (.oracle z) = realRead z := by
    funext u; simp only [realHost, under, answer, lawWith_map, lawWith_call, PMF.map_comp, realRead]; rfl
  have e' : idealHost g (.oracle z) = idealRead z := by
    funext u; simp only [idealHost, under, simulate, lawWith_map, low_look, PMF.map_comp, idealRead]; rfl
  rw [e, e']; exact rd S g N z good
/-- The simulator reads the points of the corrupt parties alone. -/
theorem simulate_leaked {Q : Type} {R : Q → Type} (H a₀ t) (points : Party S → Vec 5 Fq) :
    (simulate H a₀ t points : (x : Call S) → Sim S → Code Q R _) = simulate H a₀ t fun i => (leaked points i).getD 0 := by
  funext x σ
  cases x with
  | set n members holds lowFirst known more =>
    have : ∑ i ∈ members ∩ S.corrupt, weight members i • points i =
        ∑ i ∈ members ∩ S.corrupt, weight members i • (leaked points i).getD 0 :=
      sum_congr rfl fun i hi => by rw [leaked, if_pos (mem_inter.1 hi).2]; rfl
    simp only [simulate, this]
  | _ => rfl
end DealtWrap.LowFirst
