import GyreHelped.Engine.Proof.Hide.Spec
/-! # The check reads its tapes below their counts: `Check.Reads`

Each part of the check reads the check's tape at places that it names: a coin's sharings, a fold's masks, the last fold's random
chunks and the degree test's mask, in order from place 0. The last place read is the check's count of random sharings less one,
and the degree test reads the program's tape below `n`. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide
variable {S α : Type} [AddCommGroup S] [Module Fq S]

theorem coinPlan_congr (g : Geometry) {τ'₁ τ'₂ : ℕ → S} {i : ℕ} (t : Tag) (k : Ext Fq → Plan g.κ S α)
    (h : ∀ j < coinShares g.κ, τ'₁ (i + j) = τ'₂ (i + j)) : coinPlan g τ'₁ i t k = coinPlan g τ'₂ i t k := by
  unfold coinPlan
  congr 1
  exact List.map_congr_left fun j hj => by rw [h j (List.mem_range.1 hj)]

theorem mem_foldShown {K lo c : ℕ} (h : c ∈ foldShown K lo) : lo ≤ c ∧ c < lo + (2 * K + 1 - 2 * lo) ∧ c ≠ K := by
  simp only [foldShown, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem foldPos_lt {K lo c : ℕ} (hK : 1 ≤ K) (hlo : lo ≤ 1) (h1 : lo ≤ c) (h2 : c < lo + (2 * K + 1 - 2 * lo)) (h3 : c ≠ K) :
    foldPos K lo c < (foldShown K lo).length :=
  (shown_get (nH := 2 * K + 1 - 2 * lo) (by omega) (by omega) h1 h2 h3).1

theorem fold_congr (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) {τ'₁ τ'₂ : ℕ → S} (f K lo : ℕ) (a b : Ext S) (i len : ℕ)
    (u v : ℕ → Ext S) (z : Ext S) (k₁ k₂ : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α)
    (hK : 1 ≤ K) (hlo : lo ≤ 1)
    (h : ∀ p, i ≤ p → p < i + 16 * (foldShown K lo).length + coinShares g.κ → τ'₁ p = τ'₂ p)
    (hk : ∀ r u' v' z', k₁ (i + 16 * (foldShown K lo).length + coinShares g.κ) r u' v' z' =
      k₂ (i + 16 * (foldShown K lo).length + coinShares g.κ) r u' v' z') :
    fold g pub τ'₁ f K lo a b i len u v z k₁ = fold g pub τ'₂ f K lo a b i len u v z k₂ := by
  have hpos : ∀ c ∈ foldShown K lo, ∀ kk : Fin 16, τ'₁ (i + 16 * foldPos K lo c + kk) = τ'₂ (i + 16 * foldPos K lo c + kk) :=
    fun c hc kk => by
      obtain ⟨h1, h2, h3⟩ := mem_foldShown hc
      have := foldPos_lt hK hlo h1 h2 h3
      exact h _ (by omega) (by omega)
  have hs : foldShows τ'₁ K lo a b i len u v = foldShows τ'₂ K lo a b i len u v := by
    unfold foldShows
    refine List.flatMap_congr fun c hc => ?_
    congr 1; funext kk; rw [hpos c hc kk]
  have hHs : ∀ o c, c ∈ foldShown K lo → foldHs pub τ'₁ K lo i o c = foldHs pub τ'₂ K lo i o c := fun o c hc => by
    funext kk; simp only [foldHs, hpos c hc kk]
  have hmem : ∀ c, lo ≤ c → c < lo + (2 * K + 1 - 2 * lo) → c ≠ K → c ∈ foldShown K lo := fun c h1 h2 h3 => by
    simp only [foldShown, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]; exact ⟨⟨h1, h2⟩, h3⟩
  have hv : ∀ o r, interp lo (2 * K + 1 - 2 * lo) (foldHv pub τ'₁ K lo i z o) r =
      interp lo (2 * K + 1 - 2 * lo) (foldHv pub τ'₂ K lo i z o) r := fun o r => by
    unfold interp
    refine sum_congr rfl fun c hc => ?_
    simp only [mem_Ico] at hc
    congr 1
    unfold foldHv
    split_ifs with hcK
    · congr 1
      exact sum_congr rfl fun c' hc' => by simp only [mem_Ico] at hc'; exact hHs o c' (hmem c' (by omega) (by omega) (by omega))
    · exact hHs o c (hmem c hc.1 hc.2 hcK)
  rw [fold_eq, fold_eq, hs]
  congr 1
  funext o
  congr 1
  rw [coinPlan_congr g _ _ fun j hj => h _ (by omega) (by omega)]
  congr 1
  funext r
  rw [hv o r, hk]

/-- The place after the last fold's coin. -/
def lastPos (cs : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, i, _ => i
  | fuel + 1, i, len => if 16 < len then lastPos cs fuel (i + 16 * (foldShown 16 1).length + cs) ((len + 15) / 16)
      else i + 32 + 16 * (foldShown (max len 1) 0).length + cs

theorem le_lastPos (cs : ℕ) : ∀ fuel i len, i ≤ lastPos cs fuel i len
  | 0, i, len => le_rfl
  | fuel + 1, i, len => by
    unfold lastPos; split_ifs
    · exact le_trans (by omega) (le_lastPos cs fuel _ _)
    · omega

theorem folds_congr (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) {τ'₁ τ'₂ : ℕ → S}
    (last₁ last₂ : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) :
    ∀ fuel f i len u v z, (∀ p, i ≤ p → p < lastPos (coinShares g.κ) fuel i len → τ'₁ p = τ'₂ p) →
      (∀ F G H, last₁ (lastPos (coinShares g.κ) fuel i len) F G H = last₂ (lastPos (coinShares g.κ) fuel i len) F G H) →
      foldsTo g pub τ'₁ last₁ fuel f i len u v z = foldsTo g pub τ'₂ last₂ fuel f i len u v z
  | 0, f, i, len, u, v, z, _, _ => rfl
  | fuel + 1, f, i, len, u, v, z, h, hl => by
    unfold foldsTo
    by_cases h16 : 16 < len
    · rw [if_pos h16, if_pos h16]
      have hlp : lastPos (coinShares g.κ) (fuel + 1) i len =
          lastPos (coinShares g.κ) fuel (i + 16 * (foldShown 16 1).length + coinShares g.κ) ((len + 15) / 16) := by
        rw [lastPos, if_pos h16]
      rw [hlp] at h hl
      have hle := le_lastPos (coinShares g.κ) fuel (i + 16 * (foldShown 16 1).length + coinShares g.κ) ((len + 15) / 16)
      refine fold_congr g pub f 16 1 0 0 i len u v z _ _ (by norm_num) le_rfl (fun p hp1 hp2 => ?_) fun r u' v' z' => ?_
      · by_cases hp : p < i + 16 * (foldShown 16 1).length + coinShares g.κ
        · exact h p hp1 (by omega)
        · exact h p hp1 (by omega)
      · exact folds_congr g pub last₁ last₂ fuel (f + 1) _ _ u' v' z' (fun p hp1 hp2 => h p (by omega) hp2) hl
    · rw [if_neg h16, if_neg h16]
      have hlp : lastPos (coinShares g.κ) (fuel + 1) i len = i + 32 + 16 * (foldShown (max len 1) 0).length + coinShares g.κ := by
        rw [lastPos, if_neg h16]
      rw [hlp] at h hl
      have e1 : Ext.read τ'₁ i = Ext.read τ'₂ i := funext fun k => h _ (by omega) (by omega)
      have e2 : Ext.read τ'₁ (i + 16) = Ext.read τ'₂ (i + 16) := funext fun k => h _ (by omega) (by omega)
      rw [e1, e2]
      refine fold_congr g pub f (max len 1) 0 _ _ (i + 32) len u v z _ _ (le_max_right _ _) (by norm_num)
        (fun p hp1 hp2 => h p (by omega) (by omega)) fun r u' v' z' => ?_
      exact hl _ _ _

theorem lastOpen_congr (g : Geometry) (n : ℕ) {τ₁ τ₂ τ'₁ τ'₂ : ℕ → S} (i : ℕ) (F G H : Ext S) (k : Plan g.κ S α)
    (h : ∀ u < n, τ₁ u = τ₂ u) (h' : ∀ c < 16, τ'₁ (i + c) = τ'₂ (i + c)) :
    lastOpen g n τ₁ τ'₁ i F G H k = lastOpen g n τ₂ τ'₂ i F G H k := by
  have e : ∀ δ, combine (Ext.read τ'₁ i) τ₁ n δ = combine (Ext.read τ'₂ i) τ₂ n δ := fun δ => by
    unfold combine
    rw [show Ext.read τ'₁ i = Ext.read τ'₂ i from funext fun c => h' c c.2]
    congr 1
    exact sum_congr rfl fun u hu => by rw [h u (mem_range.1 hu)]
  unfold lastOpen
  simp only [e]

/-- The masks kept by the folds of a schedule. -/
def keptOf (s : List ℕ) : ℕ := (s.dropLast.map fun K => 2 * K - 2).sum + (s.getLast?.map (2 * ·)).getD 0

theorem lastPos_eq (cs : ℕ) : ∀ fuel i len, 1 ≤ fuel → len ≤ 16 ^ fuel →
    lastPos cs fuel i len = i + (scheduleTo fuel len).length * cs + 16 * keptOf (scheduleTo fuel len) + 32
  | 0, i, len, h, _ => by omega
  | fuel + 1, i, len, _, hlen => by
    unfold lastPos scheduleTo
    by_cases h16 : 16 < len
    · rw [if_pos h16, if_pos h16]
      have hX : len ≤ 16 * 16 ^ fuel := by rw [pow_succ] at hlen; linarith
      have hfuel : 1 ≤ fuel := by
        by_contra h0; push_neg at h0; interval_cases fuel; simp at hX; omega
      have hne : scheduleTo fuel ((len + 15) / 16) ≠ [] := by
        cases fuel with
        | zero => omega
        | succ fuel' => unfold scheduleTo; split_ifs <;> simp
      rw [lastPos_eq cs fuel _ _ hfuel ((Nat.div_le_iff_le_mul_add_pred (by norm_num)).2 (by omega))]
      have hk : keptOf (16 :: scheduleTo fuel ((len + 15) / 16)) = 30 + keptOf (scheduleTo fuel ((len + 15) / 16)) := by
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
        rw [hx]
        unfold keptOf
        rw [List.dropLast_cons₂, List.getLast?_cons_cons, List.map_cons, List.sum_cons]
        ring
      rw [hk, List.length_cons, length_foldShown 16 1 (by norm_num) le_rfl]
      ring
    · rw [if_neg h16, if_neg h16]
      simp [keptOf, length_foldShown (max len 1) 0 (le_max_right _ _) (by norm_num)]
      ring

theorem lastPos_counts (κ pairs : ℕ) (h : pairs ≤ 16 ^ 8) :
    lastPos (coinShares κ) 8 (coinShares κ) pairs + 16 = (checkCounts κ pairs).1 := by
  rw [lastPos_eq _ 8 _ _ (by norm_num) h, checkCounts, schedule_min]
  simp only [keptOf]
  ring
end Hide

theorem Check.reads : Check.Reads := by
  intro g S α _ _ pub n τ₁ τ₂ τ'₁ τ'₂ log k hτ hτ'
  simp only [check_to]
  unfold checkTo
  dsimp only
  split_ifs with hcap
  · rfl
  · push_neg at hcap
    have hc := Hide.lastPos_counts g.κ _ hcap.2
    have hle := Hide.le_lastPos (coinShares g.κ) 8 (coinShares g.κ) (log.map (·.1.pairs.length)).sum
    refine congrArg (Plan.deal _ _) (congrArg Plan.echo (congrArg Plan.take (congrArg Plan.echo ?_)))
    rw [Hide.coinPlan_congr g _ _ fun j hj => hτ' _ (by simpa using (show j < _ by omega))]
    congr 1
    funext γ
    exact Hide.folds_congr g pub _ _ 8 0 _ _ _ _ _ (fun p _ hp2 => hτ' p (by omega)) fun F G H =>
      Hide.lastOpen_congr g n _ F G H _ hτ fun c hc' => hτ' _ (by omega)
end GyreHelped.Engine
