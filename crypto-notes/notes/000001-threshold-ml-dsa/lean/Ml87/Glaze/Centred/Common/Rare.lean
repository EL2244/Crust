import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Centred.Common.Potential
-- A part of `Common.Tools.OracleTable` that the copy in `Ml87/Glaze/Common` leaves out, with no constant changed.
/-! # Rare values and collisions on a table -/
noncomputable section
namespace Common
open Classical Function Finset
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}
variable (ν : (z : Z) → PMF (V z))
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
end Common
