import LargeTables.Proof.Engine.Move.Alike
import LargeTables.Proof.Engine.Luck.Chance

/-! # The ideal of all rows and slips -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine Engine.Luck
open scoped ENNReal
namespace Kind
variable {H σ : Type} (k : Kind H σ)
/-- A power of p tells the elements that generate an ideal from the others. -/
theorem exists_power (T : Set k.Λ) : (∀ x, Ideal.span T ≤ Ideal.span {x}) ∨ ∃ n : ℕ, (∃ y ∈ T, (k.p : k.Λ) ^ n * y ≠ 0) ∧
    ∀ x ∈ Ideal.span T, ¬ Ideal.span T ≤ Ideal.span {x} → (k.p : k.Λ) ^ n * x = 0 := by
  obtain ⟨g, hg⟩ := k.principal (Ideal.span T)
  by_cases z : g = 0
  · exact .inl fun x => by rw [← hg, z]; simp
  have ex : ∃ a, (k.p : k.Λ) ^ a * g = 0 := let ⟨a, h⟩ := k.p_nil; ⟨a, by rw [h, zero_mul]⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find ex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun e => z (by simpa [e] using Nat.find_spec ex)
  refine .inr ⟨n, by_contra fun c => Nat.find_min ex (show n < _ by omega) ?_, fun x hx lt => ?_⟩
  · have m : g ∈ Ideal.span T := hg ▸ Ideal.mem_span_singleton_self g
    clear hg z hn ex
    induction m using Submodule.span_induction with
    | mem y hy => exact by_contra fun e => c ⟨y, hy, e⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, ha, hb, add_zero]
    | smul a b _ hb => rw [smul_eq_mul, mul_left_comm, hb, mul_zero]
  · rw [← hg] at hx lt
    obtain ⟨y, rfl⟩ := under_of_not_mem (g := g) ((Ideal.span_singleton_le_iff_mem _).2 hx) (fun m => lt ((Ideal.span_singleton_le_iff_mem _).2 m))
      (Ideal.mem_span_singleton_self x)
    have := Nat.find_spec ex
    rw [hn, pow_succ] at this
    linear_combination y * this
end Kind
namespace Setting.Program
variable {G : Setting} {ρ : G.Rg} {P : G.Program} {v v' : G.Seen} {w w' : G.Slotted} (g : P.Good) (hρ : ρ ∈ P.rings)
include g
theorem row_mem {I : Ideal (G.Λ ρ)} (h : ∀ z : G.Row ρ, (∀ e, z ≠ .further e) → algebraMap _ _ (P.rowValue w z) ∈ I) (z : G.Row ρ) :
    algebraMap _ _ (P.rowValue w z) ∈ I := by
  cases z
  case further e =>
    have : Ideal.span {a | ∃ z : G.Row ρ, (∀ e', z ≠ .further e') ∧ a = P.rowValue w z} ≤ I.comap (algebraMap (G.V ρ) (G.Λ ρ)) :=
      Ideal.span_le.2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)
    exact this ((g.further ρ e).2 w)
  all_goals exact h _ nofun
include hρ
theorem error_in {I : Ideal (G.Λ ρ)} (rows : ∀ z : G.Row ρ, algebraMap _ _ (P.rowValue w z) ∈ I) {i : ℕ} (hi : i ≤ (P.blocks ρ).length)
    (slips : ∀ j < i, ∀ m : Fin 14, m.val < 2 * (P.blocks ρ).getD j 0 - 2 → P.slip w v ρ j m ∈ I) : P.error w v ρ i ∈ I := by
  obtain ⟨-, -, hb, laid, -⟩ := g.checks ρ hρ
  induction i with
  | zero => rw [error_zero laid]; exact Ideal.sum_mem _ fun z _ => by rw [Algebra.smul_def]; exact Ideal.mul_mem_right _ _ (rows z)
  | succ i ih =>
    rw [error_succ hi hb]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (ih (by omega) fun j hj => slips j (by omega)))
      (Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ (slips i (by omega) m (mem_filter.1 hm).2))
theorem error_mem (w : G.Slotted) (v : G.Seen) : P.error w v ρ (P.blocks ρ).length ∈ P.reach w v ρ := by
  unfold reach; split_ifs
  · exact error_in g hρ (fun z => Ideal.subset_span (.inl ⟨z, rfl⟩)) le_rfl fun j hj m hm => Ideal.subset_span (.inr ⟨j, hj, m, hm, rfl⟩)
  · exact Ideal.mem_span_singleton_self _
/-- The ideal reads the rows that are not further rows, and the true replies. -/
theorem reach_keep (rows : ∀ z : G.Row ρ, (∀ e, z ≠ .further e) → P.rowValue w' z = P.rowValue w z)
    (lev : ∀ i < (P.blocks ρ).length, ∀ m : Fin 14, m.val < 2 * (P.blocks ρ).getD i 0 - 2 → P.trueLevel w' v ρ i m = P.trueLevel w v ρ i m) :
    P.reach w' v ρ = P.reach w v ρ := by
  have one {w w' : G.Slotted} (rows : ∀ z : G.Row ρ, (∀ e, z ≠ .further e) → P.rowValue w' z = P.rowValue w z)
      (lev : ∀ i < (P.blocks ρ).length, ∀ m : Fin 14, m.val < 2 * (P.blocks ρ).getD i 0 - 2 → P.trueLevel w' v ρ i m = P.trueLevel w v ρ i m)
      (c : Nonempty (G.Further ρ)) : P.reach w' v ρ ≤ P.reach w v ρ := by
    simp only [reach, if_pos c]
    refine Ideal.span_le.2 ?_
    rintro _ (⟨z, rfl⟩ | ⟨i, hi, m, hm, rfl⟩)
    · exact row_mem g (fun z hz => Ideal.subset_span (.inl ⟨z, by rw [rows z hz]⟩)) z
    · exact Ideal.subset_span (.inr ⟨i, hi, m, hm, by simp only [slip, lev i hi m hm]⟩)
  by_cases c : Nonempty (G.Further ρ)
  · exact le_antisymm (one rows lev c) (one (fun z hz => (rows z hz).symm) (fun i hi m hm => (lev i hi m hm).symm) c)
  · obtain ⟨-, -, hb, laid, -⟩ := g.checks ρ hρ
    simp only [reach, if_neg c]
    rw [P.error_keep v hb (by simp only [error_zero laid, fun z => rows z fun e _ => c ⟨e⟩]) lev le_rfl]
theorem alike_level (h : ∀ s, P.Same (w s) (w' s)) {i : ℕ} (hi : i < (P.blocks ρ).length) {m : Fin 14} (hm : m.val < 2 * (P.blocks ρ).getD i 0 - 2) :
    P.trueLevel w v ρ i m = P.trueLevel w' v ρ i m := by simp only [trueLevel, alike_folded g hρ h _ hi.le, mask_congr g (h _).checked hρ hm]
theorem alike_reach (h : ∀ s, P.Same (w s) (w' s)) : P.reach w v ρ = P.reach w' v ρ ∧
    P.error w v ρ (P.blocks ρ).length = P.error w' v ρ (P.blocks ρ).length ∧ ∀ o, P.blindSum w v o ρ = P.blindSum w' v o ρ :=
  ⟨reach_keep g hρ (fun z _ => alike_row g h z) fun _ hi _ hm => alike_level g hρ h hi hm, by simp only [error, alike_folded g hρ h _ le_rfl],
    fun o => by simp only [blindSum, final, alike_folded g hρ h _ le_rfl, (alike_gamma hρ h).1]⟩
omit g hρ
theorem slip_congr {i : ℕ} (h : ∀ m ≤ i + 1, v[m]? = v'[m]?) (m) : P.slip w v ρ i m = P.slip w v' ρ i m := by
  simp only [slip, trueLevel_congr w i m fun m hm => h m (by omega), Seen.level, h _ le_rfl]
/-- Views that agree up to the last level give one ideal. -/
theorem reach_views (h : ∀ m ≤ (P.blocks ρ).length, v[m]? = v'[m]?) (w : G.Slotted) : P.reach w v ρ = P.reach w v' ρ ∧
    P.error w v ρ (P.blocks ρ).length = P.error w v' ρ (P.blocks ρ).length ∧ ∀ o, P.star w v o ρ = P.star w v' o ρ ∧ P.blindSum w v o ρ = P.blindSum w v' o ρ := by
  have e := error_congr (P := P) (ρ := ρ) w _ h
  refine ⟨?_, e, fun o => ⟨?_, by simp only [blindSum, final, Engine.Luck.folded_congr _ _ h]⟩⟩
  · simp only [reach, e]
    congr 2; ext x
    exact or_congr_right (exists_congr fun i => and_congr_right fun hi => by simp only [slip_congr (i := i) fun m hm => h m (by omega)])
  · have : P.delta w v o ρ = P.delta w v' o ρ := funext fun s => by simp only [delta, final, Engine.Luck.folded_congr _ _ h]
    simp only [star, this]

/-! ## The chance that a call lowers the ideal -/
include g hρ
theorem rows_drop (w : G.Slotted) (e : G.Pub) : mean (unif G.Coins) (fun c => ind (¬ ∀ z : G.Row ρ,
    algebraMap _ _ (P.rowValue w z) ∈ Ideal.span {P.error w [(e, c)] ρ 0})) ≤ 2 / residues (G.Λ ρ) := by
  obtain ⟨-, -, -, laid, sep, -⟩ := g.checks ρ hρ
  rcases (G.kind ρ).exists_power (Set.range fun z : G.Row ρ => algebraMap _ (G.Λ ρ) (P.rowValue w z)) with h | ⟨n, ⟨_, ⟨z, rfl⟩, hz⟩, h⟩
  · exact mean_le _ fun c _ => (ind_neg fun x => x fun z => h _ (Ideal.subset_span ⟨z, rfl⟩)).le.trans zero_le
  refine le_trans (mean_ind_mono _ fun c _ x => ?_) (grouped_le univ (P.pair ρ) (fun z => (((G.kind ρ).p : G.V ρ) ^ n * P.rowValue w z) • P.scale ρ z) 0
    ⟨P.pair ρ z, fun x => hz ?_⟩)
  · have := h _ (error_in g hρ (w := w) (v := [(e, c)]) (fun z => Ideal.subset_span (Set.mem_range_self z)) (Nat.zero_le _) nofun) fun le => x fun z => le (Ideal.subset_span ⟨z, rfl⟩)
    rw [error_zero laid, mul_sum] at this
    rw [zero_add, ← this]
    refine sum_congr rfl fun z _ => ?_
    simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, show Seen.coins [(e, c)] 0 = c from rfl]; ring
  · have := congrArg (algebraMap _ (G.Λ ρ)) (sep _ _ x (fun z e => by simp [rowValue, e]) z rfl)
    simpa using this
theorem level_drop (w : G.Slotted) {i : ℕ} (hv : v.length = i + 1) (hi : i < (P.blocks ρ).length) (e : G.Pub) :
    mean (unif G.Coins) (fun c => ind (¬ (P.error w (v ++ [(e, c)]) ρ i ∈ Ideal.span {P.error w (v ++ [(e, c)]) ρ (i + 1)} ∧ ∀ m : Fin 14,
      m.val < 2 * (P.blocks ρ).getD i 0 - 2 → P.slip w (v ++ [(e, c)]) ρ i m ∈ Ideal.span {P.error w (v ++ [(e, c)]) ρ (i + 1)}))) ≤ 14 / residues (G.Λ ρ) := by
  have hb := (g.checks ρ hρ).2.2.1
  set b := (P.blocks ρ).getD i 0 with eb
  have mb : b ∈ P.blocks ρ := by rw [eb, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  obtain ⟨b₁, b₈⟩ := hb b mb
  let k := G.kind ρ
  have same (c : G.Coins) (m) (hm : m ≤ i) : (v ++ [(e, c)])[m]? = v[m]? := List.getElem?_append_left (by omega)
  have last (c : G.Coins) : (v ++ [(e, c)])[i + 1]? = some (e, c) := by rw [← hv]; simp
  let δ' (m : Fin 14) : G.Λ ρ := P.slip w (v ++ [(e, 0)]) ρ i m
  have sl (c : G.Coins) (m) : P.slip w (v ++ [(e, c)]) ρ i m = δ' m := by
    simp only [δ', slip, trueLevel_congr w i _ (same _), Seen.level, last]; cases e <;> rfl
  have err (c : G.Coins) : P.error w (v ++ [(e, c)]) ρ (i + 1) = lag k.node (2 * b - 1) 0 (c ρ).2 * P.error w v ρ i + ∑ m : Fin 14 with m.val < 2 * b - 2,
      (lag k.node (2 * b - 1) (m + 1) (c ρ).2 - if m.val + 1 < b then lag k.node (2 * b - 1) 0 (c ρ).2 else 0) * δ' m := by
    have coin : (Seen.coins (v ++ [(e, c)]) (i + 1) ρ).2 = (c ρ).2 := by simp only [Seen.coins, last]; rfl
    have := error_succ hi (g.checks ρ hρ).2.2.1 w (v ++ [(e, c)])
    simp only [← eb, coin, error_congr w i (same c)] at this
    simp only [← sl c]; exact this
  simp only [sl, error_congr w i (same _)]
  rcases k.exists_power (insert (P.error w v ρ i) {x | ∃ m : Fin 14, m.val < 2 * b - 2 ∧ x = δ' m}) with h | ⟨n, hy, h⟩
  · exact mean_le _ fun c _ => (ind_neg fun x => x ⟨h _ (Ideal.subset_span (.inl rfl)), fun m hm => h _ (Ideal.subset_span (.inr ⟨m, hm, rfl⟩))⟩).le.trans zero_le
  generalize (k.p : k.Λ) ^ n = a at hy h
  let δ (n : ℕ) : G.Λ ρ := if h : n - 1 < 14 then a * δ' ⟨n - 1, h⟩ else 0
  let t : Triple Unit (G.Λ ρ) := ⟨0, 0, fun _ => -(a * P.error w v ρ i)⟩
  have t₀ (n) : t.error n = a * P.error w v ρ i := by simp [t, Triple.error, SeedEngine.inner]
  have t₁ (z s) : t.part k.node b 0 z s = 0 := by simp [Triple.part, SeedEngine.inner]
  have d (m : Fin 14) : δ (m + 1) = a * δ' m := by simp [δ]
  have key := Proof.levelSound Unit _ k.node k.nodes b 0 b₁ b₈ t () (fun n => -δ n) (by
    obtain ⟨y, rfl | ⟨m, hm, rfl⟩, hy⟩ := hy
    · exact .inl (by rwa [t₀])
    · exact .inr ⟨m + 1, by simp; omega, by simpa [t₁, d] using hy⟩)
  refine le_trans ?_ key
  have := mean_coins ρ fun α => ind ((t.next k.node b 0 () (fun n => -δ n) α.2).error 0 = 0)
  rw [mean_unif_prod] at this
  simp only [mean_const] at this
  rw [← this]
  refine mean_ind_mono _ fun c _ x => ?_
  have z := h (P.error w (v ++ [(e, c)]) ρ (i + 1)) (by
      rw [err]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl rfl)))
        (Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr ⟨m, (mem_filter.1 hm).2, rfl⟩))))
    fun le => x ⟨le (Ideal.subset_span (.inl rfl)), fun m hm => le (Ideal.subset_span (.inr ⟨m, hm, rfl⟩))⟩
  rw [← z, err, Proof.levelError Unit _ k.node k.nodes b 0 b₁ b₈ t () _ _]
  simp only [t₀, t₁, sum_const_zero, zero_sub, neg_neg]
  have s := sum_nodes (n := 2 * b - 2) (by omega) fun n => (lag k.node (2 * b - 1) n (c ρ).2 - if n < b then lag k.node (2 * b - 1) 0 (c ρ).2 else 0) * δ n
  simp only [d, mul_left_comm _ a, ← mul_sum] at s
  rw [mul_add, s, show 2 * b - 2 + 1 = 2 * b - 1 by omega]
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, ← sum_filter, mul_sub, mul_sum]
  rw [show {n ∈ Ico 1 (2 * b - 1) | n < b} = Ico 1 b by ext n; simp; omega]
  ring
end Setting.Program
end LargeTables
