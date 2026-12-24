import Common.Tools.Coupled
/-! # Random oracles drawn as they are read

Facts on the host `(Env.random ν).answer`, which answers a call at a new point by a fresh draw from `ν` and keeps it in a
table: how large the table grows, how likely a new value is to be rare or to meet an old one (birthday bound), that a
hidden point is rarely queried, that a value may be drawn before the run (early sampling), and the one step of
reprogramming a point of high min-entropy. -/
noncomputable section
namespace Common
open Classical Function Finset
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

/-- The host of random oracles with the distributions `ν`. -/
abbrev ro (ν : (z : Z) → PMF (V z)) : (z : Z) → Tab V → PMF (V z × Tab V) := (Env.random ν).answer
namespace Tab
/-- The points at which the table holds a value. -/
def dom (T : Tab V) : Set Z := {z | T z ≠ none}
/-- The number of points at which the table holds a value. -/
def size (T : Tab V) : ℕ∞ := (dom T).encard
theorem dom_update (T : Tab V) (z : Z) (v : V z) : dom (update T z (some v)) = insert z (dom T) := by
  ext y; by_cases h : y = z
  · subst h; simp [dom]
  · simp [dom, h]
theorem size_update_le (T : Tab V) (z : Z) (v : V z) : size (update T z (some v)) ≤ size T + 1 := by
  rw [size, dom_update]; exact Set.encard_insert_le _ _
end Tab
variable (ν : (z : Z) → PMF (V z))
theorem ro_some {z : Z} {T : Tab V} {v : V z} (h : T z = some v) : ro ν z T = .pure (v, T) := by
  simp [ro, Env.random, h]
theorem ro_none {z : Z} {T : Tab V} (h : T z = none) : ro ν z T = (ν z).map fun v => (v, update T z (some v)) := by
  simp [ro, Env.random, h]
theorem mem_ro {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) :
    r.2 = update T z (some r.1) ∧ (∀ v, T z = some v → r.1 = v) := by
  rcases h : T z with _ | v
  · rw [ro_none ν h, PMF.mem_support_map_iff] at hr; obtain ⟨v, -, rfl⟩ := hr; simp
  · rw [ro_some ν h, PMF.mem_support_pure_iff] at hr; subst hr
    refine ⟨?_, fun w e => by simp_all⟩
    funext y; by_cases e : y = z
    · subst e; simp [h]
    · simp [update_of_ne e]
theorem ro_size {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) : Tab.size r.2 ≤ Tab.size T + 1 := by
  rw [(mem_ro ν hr).1]; exact Tab.size_update_le _ _ _
/-- The table grows by at most one point a call. -/
theorem ro_table_grows {o : Z → Bool} {p : Prog Z V α} {n : ℕ} (hp : Law.Calls o p n) (ho : ∀ z, o z) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p T).support, Tab.size r.2 ≤ Tab.size T + n := by
  have := lawWith_grows (h := ro ν) (μ := Tab.size) (k := 1) (fun x s r hr => by simpa [ho x] using ro_size ν hr) hp T
  simpa using this

/-! ## Rare values and collisions -/
/-- A value that each new point gets with probability at most `ε` shows up in at most `n ε` of the runs with `n` calls. -/
theorem ro_rare {W : (z : Z) → V z → Prop} {ε : ℝ≥0∞} (hw : ∀ z, mean (ν z) (fun v => ind (W z v)) ≤ ε) (p : Prog Z V α)
    {n : ℕ} (hp : Law.Calls (fun _ => true) p n) (T : Tab V) :
    mean (lawWith (ro ν) p T) (fun r => ind (∃ z v, r.2 z = some v ∧ W z v)) ≤
      ind (∃ z v, T z = some v ∧ W z v) + n * ε := by
  refine mean_lawWith_le_calls (h := ro ν) (Ψ := fun T => ind (∃ z v, T z = some v ∧ W z v)) (Inv := fun _ _ => True)
    (c := fun _ => false) (fun _ _ _ _ _ _ _ => trivial) (fun x T _ _ _ => ?_) hp (Prog.Calls.none p 0).law trivial
  simp only [Bool.toNat_true, Nat.cast_one, one_mul]
  rcases h : T x with _ | w
  · rw [ro_none ν h, mean_map]
    calc mean (ν x) (fun v => ind (∃ z u, update T x (some v) z = some u ∧ W z u))
        ≤ mean (ν x) (fun v => ind (∃ z u, T z = some u ∧ W z u) + ind (W x v)) := mean_mono _ fun v _ => by
          by_cases hW : W x v
          · rw [ind_pos hW]; exact (ind_le_one _).trans le_add_self
          · refine (ind_mono (fun ⟨z, u, e1, e2⟩ => ?_)).trans le_self_add
            by_cases hz : z = x
            · subst hz; simp only [update_self, Option.some.injEq] at e1; subst e1; exact absurd e2 hW
            · rw [update_of_ne hz] at e1; exact ⟨z, u, e1, e2⟩
      _ ≤ ind (∃ z u, T z = some u ∧ W z u) + ε := by rw [mean_add, mean_const]; gcongr; exact hw x
  · rw [ro_some ν h, mean_pure]; exact le_self_add

/-- **The birthday bound.** If a new value meets a given old one under `f` with probability at most `γ`, then a run with
`n` calls, from a table of at most `s₀` points, makes two points meet with probability at most `n (s₀ + n) γ` more. -/
theorem ro_birthday {Y : Type} (f : (z : Z) → V z → Y) {γ : ℝ≥0∞}
    (hγ : ∀ x z (w : V z), x ≠ z → mean (ν x) (fun v => ind (f x v = f z w)) ≤ γ) (p : Prog Z V α) {n s₀ : ℕ}
    (hp : Law.Calls (fun _ => true) p n) (T : Tab V) (hT : Tab.size T ≤ s₀) :
    let Coll := fun T : Tab V => ∃ z z' v v', z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ f z v = f z' v'
    mean (lawWith (ro ν) p T) (fun r => ind (Coll r.2)) ≤ ind (Coll T) + n * ((s₀ + n) * γ) := by
  intro Coll
  refine mean_lawWith_le_calls (h := ro ν) (Ψ := fun T => ind (Coll T)) (Inv := fun m (T : Tab V) => Tab.size T + m ≤ s₀ + n) (c := fun _ => true) (fun x T m l i r hr => ?_)
    (fun x T m l i => ?_) hp hp (by simpa using hT)
  · have := ro_size ν hr; simp only [Bool.toNat_true] at l ⊢
    calc Tab.size r.2 + (m - 1 : ℕ) ≤ Tab.size T + 1 + (m - 1 : ℕ) := by gcongr
      _ = Tab.size T + m := by rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' l]
      _ ≤ s₀ + n := i
  simp only [Bool.toNat_true, Nat.cast_one, one_mul]
  have hfin : (Tab.dom T).Finite := Set.finite_of_encard_le_coe (le_trans (le_self_add.trans i) (by norm_cast))
  have hcard : (hfin.toFinset.card : ℝ≥0∞) ≤ s₀ + n := by
    have : (hfin.toFinset.card : ℕ∞) ≤ s₀ + n := by
      rw [← hfin.encard_eq_coe_toFinset_card]; exact le_self_add.trans i
    exact_mod_cast this
  rcases h : T x with _ | w
  · rw [ro_none ν h, mean_map]
    have hx : x ∉ Tab.dom T := by simp [Tab.dom, h]
    calc mean (ν x) (fun v => ind (Coll (update T x (some v))))
        ≤ mean (ν x) (fun v => ind (Coll T) + ind (∃ z ∈ hfin.toFinset, ∃ u, T z = some u ∧ f x v = f z u)) :=
          mean_mono _ fun v _ => by
          by_cases hB : ∃ z ∈ hfin.toFinset, ∃ u, T z = some u ∧ f x v = f z u
          · rw [ind_pos hB]; exact (ind_le_one _).trans le_add_self
          · refine (ind_mono (fun ⟨z, z', u, u', ne, e1, e2, e3⟩ => ?_)).trans le_self_add
            by_cases hz : z = x
            · subst hz
              have hz' : z' ≠ z := fun e => ne e.symm
              rw [update_of_ne hz'] at e2; simp only [update_self, Option.some.injEq] at e1; subst e1
              exact absurd ⟨z', by simp [Tab.dom, e2], u', e2, e3⟩ hB
            · by_cases hz' : z' = x
              · subst hz'; rw [update_of_ne hz] at e1; simp only [update_self, Option.some.injEq] at e2; subst e2
                exact absurd ⟨z, by simp [Tab.dom, e1], u, e1, e3.symm⟩ hB
              · rw [update_of_ne hz] at e1; rw [update_of_ne hz'] at e2
                exact ⟨z, z', u, u', ne, e1, e2, e3⟩
      _ ≤ ind (Coll T) + ∑ z ∈ hfin.toFinset, mean (ν x) (fun v => ind (∃ u, T z = some u ∧ f x v = f z u)) := by
          rw [mean_add, mean_const]; gcongr
          exact (mean_mono _ fun v _ => ind_exists_mem_le _ _).trans (mean_sum ..).le
      _ ≤ ind (Coll T) + ∑ _z ∈ hfin.toFinset, γ := by
          gcongr with z hz
          rcases e : T z with _ | u
          · simp
          · have ne : x ≠ z := fun e' => hx (e' ▸ (Set.Finite.mem_toFinset _).1 hz)
            exact (mean_mono _ fun v _ => ind_mono fun ⟨u', e1, e2⟩ => by
              simp only [Option.some.injEq] at e1; exact e1 ▸ e2).trans (hγ x z u ne)
      _ ≤ ind (Coll T) + (s₀ + n) * γ := by rw [sum_const, nsmul_eq_mul]; gcongr
  · rw [ro_some ν h, mean_pure]; exact le_self_add

/-! ## Hidden points -/
/-- A point that the run does not know, drawn with probability at most `ε` at each point, lies in the final table with
probability at most `(s₀ + n) ε`. -/
theorem ro_hidden {S : Type} (μ : PMF S) (g : S → Z) {ε : ℝ≥0∞} (hμ : ∀ z, μ.map g z ≤ ε) (p : Prog Z V α) {n s₀ : ℕ}
    (hp : Law.Calls (fun _ => true) p n) (T : Tab V) (hT : Tab.size T ≤ s₀) :
    mean μ (fun s => mean (lawWith (ro ν) p T) fun r => ind (r.2 (g s) ≠ none)) ≤ (s₀ + n) * ε := by
  rw [mean_comm]
  refine mean_le _ fun r hr => ?_
  have hs : Tab.size r.2 ≤ s₀ + n := (ro_table_grows ν hp (fun _ => rfl) T r hr).trans (by gcongr)
  have := mean_ind_mem_le (μ.map g) hμ (Tab.dom r.2) (s₀ + n) (by exact_mod_cast hs)
  rw [mean_map] at this; simpa [Tab.dom] using this

/-! ## Early sampling -/
/-- **Early sampling.** The value at a point that the table lacks may be drawn before the run, for any test of the end
that does not read the table at that point. -/
theorem ro_early (z₀ : Z) (p : Prog Z V α) (T : Tab V) (h₀ : T z₀ = none) {φ : α × Tab V → ℝ≥0∞}
    (hφ : ∀ a T' (w : Option (V z₀)), φ (a, update T' z₀ w) = φ (a, T')) :
    mean (lawWith (ro ν) p T) φ = mean (ν z₀) fun v => mean (lawWith (ro ν) p (update T z₀ (some v))) φ := by
  induction p generalizing T with
  | ret a =>
    simp only [lawWith, mean_pure]
    rw [show (fun v => φ (a, update T z₀ (some v))) = fun _ => φ (a, T) from funext fun v => hφ a T _, mean_const]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b T h₀)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    by_cases hx : x = z₀
    · subst hx
      rw [ro_none ν h₀, mean_map]
      refine congrArg _ (funext fun v => ?_)
      rw [ro_some ν (by simp : update T x (some v) x = some v), mean_pure]
    · have e : ∀ v : V z₀, update T z₀ (some v) x = T x := fun v => update_of_ne hx _ _
      rcases h : T x with _ | w
      · rw [ro_none ν h, mean_map]
        simp only [fun v => ro_none ν ((e v).trans h), mean_map]
        rw [mean_comm]
        refine congrArg _ (funext fun w => ?_)
        rw [ih w (update T x (some w)) (by rw [update_of_ne (Ne.symm hx)]; exact h₀)]
        refine congrArg _ (funext fun v => ?_)
        rw [update_comm (Ne.symm hx)]
      · rw [ro_some ν h, mean_pure, ih w T h₀]
        refine congrArg _ (funext fun v => ?_)
        rw [ro_some ν ((e v).trans h), mean_pure]

/-! ## Reprogramming one point -/
/-- **Reprogramming.** Setting the oracle at a point of high min-entropy to a fresh value, whatever the table held there,
is seen with probability at most the table's size times the largest mass of the point. -/
theorem ro_reprogram (pt : PMF Z) {ε : ℝ≥0∞} (hpt : ∀ z, pt z ≤ ε) (T : Tab V) {s₀ : ℕ} (hT : Tab.size T ≤ s₀) :
    Coupled Eq 1 (s₀ * ε) (pt.bind fun z => (ro ν z T).map fun r => ((⟨z, r.1⟩ : Σ z, V z), r.2))
      (pt.bind fun z => (ν z).map fun v => ((⟨z, v⟩ : Σ z, V z), update T z (some v))) := by
  intro F F' h1 hF
  rw [one_mul, mean_bind, mean_bind]
  calc mean pt (fun z => mean ((ro ν z T).map fun r => ((⟨z, r.1⟩ : Σ z, V z), r.2)) F)
      ≤ mean pt (fun z => mean ((ν z).map fun v => ((⟨z, v⟩ : Σ z, V z), update T z (some v))) F' + ind (z ∈ Tab.dom T)) :=
        mean_mono _ fun z _ => by
        by_cases h : T z = none
        · rw [ro_none ν h, PMF.map_comp]
          exact (mean_mono _ fun a _ => hF a a rfl).trans le_self_add
        · exact (mean_le_one _ h1).trans ((ind_pos h).symm ▸ le_add_self)
    _ ≤ _ := by
        rw [mean_add]; gcongr
        exact mean_ind_mem_le pt hpt (Tab.dom T) s₀ hT
end Common
