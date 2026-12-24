import SeedEngine.Proof.Game.ChainLuckViews
import SeedEngine.Proof.Game.ChainLuckBatch
import SeedEngine.Proof.CheckLevel
/-! The check, round by round: uniform coins free a false view with a small chance. -/
noncomputable section
namespace SeedEngine.Proof.Game.ChainLuck
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {P : G.Program} {N : G.Matching} {W : G.World} {v : G.Seen} {c : G.Rg}

/-- The error after `i` levels. -/
def err (P : G.Program) (c : G.Rg) (W : G.World) (v : G.Seen) : ℕ → (G.ring c).Λ
  | 0 => rowSum P c W v
  | i + 1 => (P.folded c none W v (i + 1)).error ((P.blocks c).drop (i + 1)).prod

/-- A row or a kept value of the first `n` levels is false. -/
def Wrong (P : G.Program) (c : G.Rg) (W : G.World) (v : G.Seen) (n : ℕ) : Prop :=
  (∃ l, (P.row c none W v l).value ≠ 0) ∨ ∃ i < n, ∃ m ∈ Ico 1 (2 * (P.blocks c).getD i 0 - 1),
    P.levelWire c none W v i m ≠ ∑ s, (P.folded c none W v i).part (G.ring c).node ((P.blocks c).getD i 0)
      ((P.blocks c).drop (i + 1)).prod ((G.ring c).node m) s

/-- The view holds the weights, a value is false, and the error after the levels so far is zero. -/
def Freed (P : G.Program) (W : G.World) (v : G.Seen) (c : G.Rg) : Prop :=
  P.depth ≤ v.length ∧ Wrong P c W v (min (v.length - P.depth) (P.blocks c).length) ∧
    err P c W v (min (v.length - P.depth) (P.blocks c).length) = 0

theorem drop_prod {l : List ℕ} {i : ℕ} (h : i < l.length) : (l.drop i).prod = l.getD i 0 * (l.drop (i + 1)).prod := by
  rw [List.drop_eq_getElem_cons h, List.prod_cons, List.getD_eq_getElem _ _ h]

theorem err_eq (hP : P.Shape X) (hc : P.Folds c) (i : ℕ) :
    err P c W v i = (P.folded c none W v i).error ((P.blocks c).drop i).prod := by
  cases i with
  | zero => exact (batch_error hP hc W v).symm
  | succ i => rfl

theorem err_congr (hP : P.Shape X) {w : G.Seen} {n : ℕ} (h : ∀ k ≤ P.depth + n, v.step k = w.step k) :
    err P c W v n = err P c W w n := by
  cases n with
  | zero =>
    simp only [err, rowSum]
    rw [omega_congr (h _ le_rfl), funext (row_congr hP (.of_steps h))]
  | succ n => simp only [err]; rw [folded_congr hP h]

theorem wrong_congr (hP : P.Shape X) {w : G.Seen} {n : ℕ} (h : ∀ k ≤ P.depth + n, v.step k = w.step k)
    (a : Wrong P c W v n) : Wrong P c W w n := by
  rcases a with ⟨l, a⟩ | ⟨i, hi, m, hm, a⟩
  · exact .inl ⟨l, by rwa [← row_congr hP (.of_steps fun k hk => h k (by omega))]⟩
  · refine .inr ⟨i, hi, m, hm, ?_⟩
    rwa [← levelWire_congr (.of_steps fun k hk => h k (by omega)), ← folded_congr hP fun k hk => h k (by omega)]

theorem freed_of_slipped (hP : P.Shape X) (len : v.length = P.last) (h : Slipped P W v c) : Freed P W v c := by
  have hh : (P.blocks c).length ≤ P.height := le_sup (f := fun c => (P.blocks c).length) (mem_univ c)
  have hl : P.depth + P.height ≤ v.length := le_trans (Nat.le_add_right _ _) (P.closing_le_last.trans len.ge)
  have hm : min (v.length - P.depth) (P.blocks c).length = (P.blocks c).length := by omega
  obtain ⟨a, b⟩ := h
  have fold (hc : P.Folds c) := (Check.tested_eq_zero_iff (P.folded c none W v (P.blocks c).length)
    fun s => P.reply v (.opened c s)).1 fun i => by simpa only [Program.tested, if_pos hc] using b i
  refine ⟨by omega, ?_, ?_⟩ <;> rw [hm]
  · rcases a with a | ⟨i, m, h0, a⟩ | ⟨s, hc, a⟩
    · exact .inl a
    · have h1 : i.val < (P.blocks c).length ∧ m.val < 2 * (P.blocks c).getD i 0 - 2 := by
        by_contra n
        exact h0 (by simp only [Program.when, if_neg n])
      refine .inr ⟨i, h1.1, m + 1, mem_Ico.2 (by omega), fun e => a ?_⟩
      rw [Program.levelWire, dif_pos ⟨i.2, m.2⟩] at e
      simp only [Program.term, Setting.weights, Pi.one_apply, one_mul]
      exact eq_sub_of_add_eq' e
    · refine absurd ?_ a
      simp only [Program.term, Setting.weights, Pi.one_apply, one_mul]
      exact (fold hc).2 s
  · by_cases hc : P.Folds c
    · rw [err_eq hP hc, List.drop_length, List.prod_nil]
      exact (fold hc).1
    · have e : P.blocks c = [] := not_not.1 hc
      have := b none
      simp only [Program.tested, if_neg hc, if_true] at this
      rw [e, List.length_nil, err, ← plain_error]
      exact this

/-- The coins of one ring are uniform. -/
theorem mean_coins (c : G.Rg) (f : ((G.A → (G.ring c).Λ) × (G.B → (G.ring c).Λ)) × (G.ring c).Λ → ℝ≥0∞) :
    mean (unif G.Coins) (fun k => f (k c)) = mean (unif _) f := by
  rw [← Check.unif_map_onto (Pi.evalAddMonoidHom (fun c : G.Rg => ((G.A → (G.ring c).Λ) × (G.B → (G.ring c).Λ)) × (G.ring c).Λ) c)
    (surjective_eval c), mean_map]
  rfl

theorem round_le (hP : P.Good N X) (hW : P.Values W.toHand) (h : ¬ Freed P W v c) (m : G.Msg) (o : G.Expansion)
    (z : G.H → ℕ → G.K.Λ) :
    mean (unif G.Coins) (fun k => ind (Freed P W (v ++ [⟨m, k, o, z⟩]) c)) ≤ 14 / residues (G.ring c).Λ := by
  have none' (hn : ∀ k, ¬ Freed P W (v ++ [⟨m, k, o, z⟩]) c) :
      mean (unif G.Coins) (fun k => ind (Freed P W (v ++ [⟨m, k, o, z⟩]) c)) ≤ 14 / residues (G.ring c).Λ :=
    mean_le _ fun k _ => (ind_neg (hn k)).le.trans zero_le
  have hS := hP.shape
  rcases lt_trichotomy (v.length + 1) P.depth with hd | hd | hd
  · exact none' fun k a => by have := a.1; simp at this; omega
  · have row (k : G.Coins) : P.row c none W (v ++ [⟨m, k, o, z⟩]) = P.row c none W (v ++ [⟨m, 0, o, z⟩]) :=
      funext (row_congr hS (hd ▸ agree_last v m k 0 o z))
    have min0 (k : G.Coins) : min ((v ++ [(⟨m, k, o, z⟩ : G.Step)]).length - P.depth) (P.blocks c).length = 0 := by
      simp only [List.length_append, List.length_singleton]; omega
    by_cases hr : ∃ l, (P.row c none W (v ++ [⟨m, 0, o, z⟩]) l).value ≠ 0
    · have := weights_le hS hP.separates hW hr
      refine le_trans ?_ (this.trans (by gcongr; norm_num))
      refine le_trans (mean_ind_mono _ fun k _ a => ?_) (le_of_eq ((mean_coins c fun y => ind ((P.lines.map fun l =>
        y.1.1 (P.pair l).1 * (((P.pair l).2.map y.1.2).getD 1 * P.scale c l) *
          (P.row c none W (v ++ [⟨m, 0, o, z⟩]) l).value).sum = 0)).trans ?_))
      · have e := a.2.2
        rw [min0] at e
        simp only [err, rowSum, row, Program.omega, ← hd, step_last] at e
        exact e
      · rw [mean_unif_prod]
        simp only [mean_const]
    · refine none' fun k a => ?_
      have e := a.2.1
      rw [min0] at e
      rcases e with e | ⟨i, hi, -⟩
      · exact hr (row k ▸ e)
      · omega
  · obtain ⟨i, hi⟩ : ∃ i, v.length = P.depth + i := ⟨v.length - P.depth, by omega⟩
    have old (k : G.Coins) (n : ℕ) (hn : n ≤ P.depth + i) : Seen.step (v ++ [⟨m, k, o, z⟩]) n = v.step n :=
      step_append _ _ (hi ▸ hn)
    by_cases hl : (P.blocks c).length ≤ i
    · refine none' fun k a => h ?_
      have e₁ : min ((v ++ [(⟨m, k, o, z⟩ : G.Step)]).length - P.depth) (P.blocks c).length = (P.blocks c).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have e₂ : min (v.length - P.depth) (P.blocks c).length = (P.blocks c).length := by omega
      obtain ⟨-, a, b⟩ := a
      rw [e₁] at a b
      refine ⟨by omega, ?_, ?_⟩ <;> rw [e₂]
      · exact wrong_congr hS (fun n hn => old k n (by omega)) a
      · rwa [err_congr hS fun n hn => old k n (by omega)] at b
    · have hl : i < (P.blocks c).length := not_le.1 hl
      have hc : P.Folds c := fun e => by simp [e] at hl
      have e₁ (k : G.Coins) : min ((v ++ [(⟨m, k, o, z⟩ : G.Step)]).length - P.depth) (P.blocks c).length = i + 1 := by
        simp only [List.length_append, List.length_singleton]; omega
      have e₂ : min (v.length - P.depth) (P.blocks c).length = i := by omega
      have wire (k : G.Coins) : P.levelWire c none W (v ++ [⟨m, k, o, z⟩]) i = P.levelWire c none W (v ++ [⟨m, 0, o, z⟩]) i :=
        levelWire_congr (hi ▸ agree_last v m k 0 o z)
      have fold (k : G.Coins) : P.folded c none W (v ++ [⟨m, k, o, z⟩]) i = P.folded c none W v i := folded_congr hS (old k)
      have hb := (hS.blocks c).2.1 ((P.blocks c).getD i 0) (by rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _)
      by_cases hw : (P.folded c none W v i).error ((P.blocks c).getD i 0 * ((P.blocks c).drop (i + 1)).prod) ≠ 0 ∨
          ∃ n ∈ Ico 1 (2 * (P.blocks c).getD i 0 - 1), P.levelWire c none W (v ++ [⟨m, 0, o, z⟩]) i n ≠
            ∑ s, (P.folded c none W v i).part (G.ring c).node ((P.blocks c).getD i 0) ((P.blocks c).drop (i + 1)).prod
              ((G.ring c).node n) s
      · have := levelSound G.σ (G.ring c).Λ _ (G.ring c).nodes _ _ hb.1 hb.2 _ G.base _ hw
        refine le_trans ?_ this
        refine le_trans (mean_ind_mono _ fun k _ a => ?_) (le_of_eq ((mean_coins c fun y => ind
          (((P.folded c none W v i).next (G.ring c).node ((P.blocks c).getD i 0) ((P.blocks c).drop (i + 1)).prod G.base
            (P.levelWire c none W (v ++ [⟨m, 0, o, z⟩]) i) y.2).error ((P.blocks c).drop (i + 1)).prod = 0)).trans ?_))
        · have e := a.2.2
          rw [e₁] at e
          simp only [err, Program.folded, fold, wire, ← hi, step_last] at e
          exact e
        · rw [mean_unif_prod]
          simp only [mean_const]
      · refine none' fun k a => h ⟨by omega, ?_, ?_⟩ <;> rw [e₂]
        · have e := a.2.1
          rw [e₁] at e
          refine wrong_congr hS (old k) ?_
          rcases e with e | ⟨j, hj, n, hn, e⟩
          · exact .inl e
          · rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
            · rw [wire, fold] at e
              exact absurd (.inr ⟨n, hn, e⟩) hw
            · exact .inr ⟨j, hj, n, hn, e⟩
        · rw [err_eq hS hc, drop_prod hl]
          exact not_not.1 fun e => hw (.inl e)

theorem rounds_le (hP : P.Good N X) (hW : P.Values W.toHand) (h : ¬ ∃ c ∈ X.rowed, Freed P W v c) (m : G.Msg)
    (o : G.Expansion) (z : G.H → ℕ → G.K.Λ) :
    mean (unif G.Coins) (fun k => ind (∃ c ∈ X.rowed, Freed P W (v ++ [⟨m, k, o, z⟩]) c)) ≤ .ofReal X.perCall := by
  refine (mean_ind_exists_le _ _ _).trans ((sum_le_sum fun c hc => round_le hP hW (fun a => h ⟨c, hc, a⟩) m o z).trans ?_)
  rw [Profile.perCall, mul_sum, ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity]
  refine sum_le_sum fun c _ => le_of_eq ?_
  have : (0 : ℝ) < residues (G.ring c).Λ := by exact_mod_cast Check.residues_pos
  rw [mul_one_div, ENNReal.ofReal_div_of_pos this, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

end SeedEngine.Proof.Game.ChainLuck
