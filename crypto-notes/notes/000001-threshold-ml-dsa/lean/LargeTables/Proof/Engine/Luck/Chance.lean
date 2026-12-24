import LargeTables.Proof.Rings.Error
import SeedEngine.Proof.CheckLevel

/-! The chance that weights or the coin of a level hide a false claim. -/
noncomputable section
namespace LargeTables.Engine.Luck
open Finset Function Classical Common SeedEngine
open scoped ENNReal

theorem weigh_le {Λ A B : Type} [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] [Fintype A] [Fintype B] (R : A × Option B → Λ) (h : R ≠ 0) (u : Λ) :
    mean (unif ((A → Λ) × (B → Λ))) (fun α => ind (u + ∑ a, R a * (α.1 a.1 * (a.2.map α.2).getD 1) = 0)) ≤ 2 / residues Λ := by
  obtain ⟨⟨a₀, b₀⟩, h₀⟩ := ne_iff.1 h
  let L (β : B → Λ) (a : A) : Λ := R (a, none) + ∑ b, β b * R (a, some b)
  have e (α : A → Λ) (β : B → Λ) : ∑ a : A × Option B, R a * (α a.1 * (a.2.map β).getD 1) = ∑ a, α a * L β a := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fintype.sum_option, L, mul_add, mul_sum, Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
    congr 1
    · ring
    · exact sum_congr rfl fun b _ => by ring
  have one : mean (unif (B → Λ)) (fun β => ind (L β a₀ = 0)) ≤ 1 / residues Λ := by
    by_cases z : (fun b => R (a₀, some b)) = 0
    · refine mean_le _ fun β _ => (ind_neg ?_).le.trans zero_le
      have z' (b) : R (a₀, some b) = 0 := congrFun z b
      cases b₀ with
      | none => simpa [L, z'] using h₀
      | some b => exact absurd (z' b) h₀
    · exact (mean_ind_mono _ fun β _ x => eq_neg_of_add_eq_zero_right x).trans ((Proof.blinds Λ B _).2 z (-R (a₀, none)))
  rw [mean_unif_prod, mean_comm, show (2 : ℝ≥0∞) / residues Λ = 1 / residues Λ + 1 / residues Λ by rw [← ENNReal.add_div, one_add_one_eq_two]]
  refine le_trans (mean_mono _ fun β _ => ?_) ((mean_add_const _ _ _).le.trans (add_le_add one le_rfl))
  by_cases z : L β a₀ = 0
  · rw [ind_pos z]; exact (mean_ind_le_one ..).trans le_self_add
  · refine le_trans (mean_ind_mono _ fun α _ x => ?_) (((Proof.blinds Λ A (L β)).2 (fun x => z (congrFun x a₀)) (-u)).trans le_add_self)
    rw [e] at x; exact eq_neg_of_add_eq_zero_right x

open Setting
variable {G : Setting} {ρ : G.Rg} {P : G.Program}
theorem mean_coins (ρ : G.Rg) (φ : ((G.A → G.Λ ρ) × (G.B → G.Λ ρ)) × G.Λ ρ → ℝ≥0∞) : mean (unif G.Coins) (fun c => φ (c ρ)) = mean (unif _) φ := by
  have := mean_unif_congr (Equiv.piSplitAt ρ fun ρ => ((G.A → G.Λ ρ) × (G.B → G.Λ ρ)) × G.Λ ρ) fun y => φ y.1
  rw [mean_unif_prod] at this
  simpa using this
/-- A sum over indices that share pairs of weights. -/
theorem grouped_le {ι : Type} [Fintype ι] (T : Finset ι) (pair : ι → G.A × Option G.B) (y : ι → G.Λ ρ) (u : G.Λ ρ)
    (h : ∃ a, ∑ x ∈ T with pair x = a, y x ≠ 0) :
    mean (unif G.Coins) (fun c => ind (u + ∑ x ∈ T, y x * c.weigh (pair x) = 0)) ≤ 2 / residues (G.Λ ρ) := by
  have e (c : G.Coins) : ∑ x ∈ T, y x * c.weigh (pair x) = ∑ a, (∑ x ∈ T with pair x = a, y x) * ((c ρ).1.1 a.1 * (a.2.map (c ρ).1.2).getD 1) := by
    rw [← sum_fiberwise T pair]
    exact sum_congr rfl fun a _ => by rw [sum_mul]; exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]; rfl
  simp only [e]
  rw [mean_coins ρ fun α => ind (u + ∑ a, (∑ x ∈ T with pair x = a, y x) * (α.1.1 a.1 * (a.2.map α.1.2).getD 1) = 0), mean_unif_prod]
  simpa using weigh_le (fun a => ∑ x ∈ T with pair x = a, y x) (ne_iff.2 h) u

theorem folded_congr {v v' : G.Seen} (y : G.Pts) : ∀ i, (∀ m ≤ i, v[m]? = v'[m]?) → P.folded ρ y v i = P.folded ρ y v' i
  | 0, h => by simp only [Setting.Program.folded, Seen.coins, h 0 le_rfl]
  | i + 1, h => by simp only [Setting.Program.folded, Seen.coins, h (i + 1) le_rfl, folded_congr y i fun m hm => h m (by omega)]
theorem error_congr {v v' : G.Seen} (w : G.Slotted) (i) (h : ∀ m ≤ i, v[m]? = v'[m]?) : P.error w v ρ i = P.error w v' ρ i := by
  simp only [Program.error, folded_congr _ i h]
theorem trueLevel_congr {v v' : G.Seen} (w : G.Slotted) (i m) (h : ∀ m ≤ i, v[m]? = v'[m]?) : P.trueLevel w v ρ i m = P.trueLevel w v' ρ i m := by
  simp only [Program.trueLevel, folded_congr _ i h]

/-- The weights. -/
theorem rows_le (g : P.Good) (hρ : ρ ∈ P.rings) (w : G.Slotted) (e : G.Pub) (h : ∃ z : G.Row ρ, P.rowValue w z ≠ 0) :
    mean (unif G.Coins) (fun c => ind (P.error w [(e, c)] ρ 0 = 0)) ≤ 2 / residues (G.Λ ρ) := by
  obtain ⟨-, -, -, laid, sep, -⟩ := g.checks ρ hρ
  obtain ⟨z, hz⟩ := h
  refine le_trans (mean_ind_mono _ fun c _ x => ?_) (grouped_le univ (P.pair ρ) (fun z => P.rowValue w z • P.scale ρ z) 0 ⟨P.pair ρ z, fun x => hz ?_⟩)
  · rw [Program.error_zero laid] at x
    rw [zero_add, ← x]
    exact sum_congr rfl fun z _ => by rw [smul_mul_assoc, mul_comm]; rfl
  · exact sep _ _ x (fun z e => by simp [Program.rowValue, e]) z rfl
/-- A level. -/
theorem level_le (g : P.Good) (hρ : ρ ∈ P.rings) (w : G.Slotted) {v : G.Seen} {i : ℕ} (hv : v.length = i + 1) (hi : i < (P.blocks ρ).length) (e : G.Pub)
    (h : P.error w v ρ i ≠ 0) : mean (unif G.Coins) (fun c => ind (P.error w (v ++ [(e, c)]) ρ (i + 1) = 0)) ≤ 14 / residues (G.Λ ρ) := by
  have hb := (g.checks ρ hρ).2.2.1
  set b := (P.blocks ρ).getD i 0 with eb
  have mb : b ∈ P.blocks ρ := by rw [eb, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  obtain ⟨b₁, b₈⟩ := hb b mb
  let k := G.kind ρ
  let δ' (m : Fin 14) : G.Λ ρ := P.trueLevel w v ρ i m - Seen.level (v ++ [(e, 0)]) i ρ m
  let δ (n : ℕ) : G.Λ ρ := if h : n - 1 < 14 then δ' ⟨n - 1, h⟩ else 0
  let t : Triple Unit (G.Λ ρ) := ⟨0, 0, fun _ => -P.error w v ρ i⟩
  have t₀ (n) : t.error n = P.error w v ρ i := by simp [t, Triple.error, SeedEngine.inner]
  have t₁ (z s) : t.part k.node b 0 z s = 0 := by simp [Triple.part, SeedEngine.inner]
  have key := Proof.levelSound Unit _ k.node k.nodes b 0 b₁ b₈ t () (fun n => -δ n) (.inl (by rwa [t₀]))
  refine le_trans (le_of_eq ?_) key
  have := mean_coins ρ fun α => ind ((t.next k.node b 0 () (fun n => -δ n) α.2).error 0 = 0)
  rw [mean_unif_prod] at this
  simp only [mean_const] at this
  rw [← this]
  refine congrArg _ (funext fun c => ind_congr (Iff.of_eq (congrArg (· = 0) ?_)))
  have same (m) (hm : m ≤ i) : (v ++ [(e, c)])[m]? = v[m]? := List.getElem?_append_left (by omega)
  have last (c : G.Coins) : (v ++ [(e, c)])[i + 1]? = some (e, c) := by rw [← hv]; simp
  have lev : Seen.level (v ++ [(e, c)]) i ρ = Seen.level (v ++ [(e, 0)]) i ρ := by simp only [Seen.level, last]; cases e <;> rfl
  have coin : (Seen.coins (v ++ [(e, c)]) (i + 1) ρ).2 = (c ρ).2 := by simp only [Seen.coins, last]; rfl
  have err := Program.error_succ hi (g.checks ρ hρ).2.2.1 w (v ++ [(e, c)])
  simp only [← eb, coin, lev, error_congr w i same, trueLevel_congr w i _ same] at err
  rw [err, Proof.levelError Unit _ k.node k.nodes b 0 b₁ b₈ t () _ _]
  simp only [t₀, t₁, sum_const_zero, zero_sub, neg_neg]
  have s := sum_nodes (n := 2 * b - 2) (by omega) fun n => (lag k.node (2 * b - 1) n (c ρ).2 - if n < b then lag k.node (2 * b - 1) 0 (c ρ).2 else 0) * δ n
  have d (m : Fin 14) : δ (m + 1) = δ' m := by simp [δ]
  simp only [d] at s
  rw [s, show 2 * b - 2 + 1 = 2 * b - 1 by omega]
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, ← sum_filter, mul_sub, mul_sum]
  rw [show {n ∈ Ico 1 (2 * b - 1) | n < b} = Ico 1 b by ext n; simp; omega]
  ring

end LargeTables.Engine.Luck
