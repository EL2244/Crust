import Ml87.Glaze.Centred.Game.Proof.Argument.Lab
import Ml87.Glaze.Centred.Game.Proof.Argument.Places
-- A copy of `Glaze.Centred.Game.Proof.Argument.RareWork` at the constants of ML-DSA-87.
/-! # The work of an honest proof rarely gives the positions of an earlier call -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type}

/-! ## Union bounds -/
theorem ind_exists_le {ι : Type} (E : ι → Prop) : ind (∃ i, E i) ≤ ∑' i, ind (E i) := by
  by_cases h : ∃ i, E i
  · obtain ⟨i, e⟩ := h
    exact (ind_le_one _).trans ((ind_pos e).ge.trans (ENNReal.le_tsum (f := fun i => ind (E i)) i))
  · rw [ind_neg h]; exact zero_le
/-- The union bound over the indices that meet `A`. -/
theorem mean_union {ι : Type} (p : PMF α) (A : ι → Prop) (E : ι → α → Prop) {c : ℝ≥0∞}
    (h : ∀ i, A i → mean p (fun a => ind (E i a)) ≤ c) : mean p (fun a => ind (∃ i, A i ∧ E i a)) ≤ c * ∑' i, ind (A i) := by
  refine (mean_mono _ fun a _ => ind_exists_le _).trans ?_
  have : mean p (fun a => ∑' i, ind (A i ∧ E i a)) = ∑' i, mean p fun a => ind (A i ∧ E i a) := by
    unfold mean; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
  rw [this, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases a : A i
  · rw [ind_pos a, mul_one]; exact (mean_ind_mono _ fun _ _ e => e.2).trans (h i a)
  · exact mean_le _ fun _ _ => (ind_neg fun e => a e.1).le.trans zero_le

/-! ## Tables of challenges -/
/-- A point that the program does not call keeps its entry. -/
theorem ro_keeps {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {p : Prog Z V α} (hp : p.Calls (· = z) 0) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p T).support, r.2 z = T z := by
  intro r hr
  obtain ⟨_, e⟩ := lawWith_inv_calls (Inv := fun m T' => m = 0 ∧ T' z = T z) (fun x T' m l i y hy => ⟨by omega, by
    have : z ≠ x := fun e => by simp [e, i.1] at l
    rw [(mem_ro ν hy).1, update_of_ne this, i.2]⟩) hp.law ⟨rfl, rfl⟩ r hr
  exact e.2
/-- Each entry holds at most 27 positions. -/
def Small (T : Table₃ Γ) : Prop := ∀ z w, T z = some w → Few z w
theorem few_law {z : Ora₃ Γ} {w : z.Ans} (h : w ∈ z.law.support) : Few z w := by
  cases z <;> first | trivial | exact (finish_card h).le
theorem Small.put {T : Table₃ Γ} (hT : Small T) {z : Ora₃ Γ} {v : z.Ans} (h : Few z v) : Small (update T z (some v)) := fun y w e => by
  by_cases hy : y = z
  · subst hy; rw [update_self] at e; exact Option.some.inj e ▸ h
  · exact hT y w (update_of_ne hy _ T ▸ e)
theorem Small.ro {T : Table₃ Γ} (hT : Small T) {z : Ora₃ Γ} {r} (hr : r ∈ (ro Ora₃.law z T).support) : Small r.2 ∧ Few z r.1 := by
  rcases h : T z with _ | v
  · rw [ro_none _ h, PMF.mem_support_map_iff] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    exact ⟨hT.put (few_law hv), few_law hv⟩
  · rw [ro_some _ h, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨hT, hT z v h⟩
theorem Small.run {T : Table₃ Γ} (hT : Small T) (p : Code₃ Γ α) : ∀ r ∈ (lawWith (Common.ro Ora₃.law) p T).support, Small r.2 :=
  lawWith_inv (h := Common.ro Ora₃.law) (Inv := Small) (fun _ _ h _ hr => (h.ro hr).1) p hT
/-- The inputs of the last challenge. -/
abbrev Last (Γ : Setting) := Start Γ × Quotients × Values × ℕ
abbrev Last.point (y : Last Γ) : Ora₃ Γ := .finish y.1 y.2.1 y.2.2.1 y.2.2.2
theorem extract_calls (T : Table₃ Γ) (r : Root Γ) (B : Shape) (y : Last Γ) : (T.extract r B).Calls (· = y.point) 0 := by
  refine .bind_le (a := B.blocks * 0) (.each fun b => ?_) (fun _ => .pure _ 0) (by simp)
  rcases T.behind r B b with _ | x
  · exact .pure _ _
  · exact .map (.call_zero (by simp) _)

/-! ## The work -/
variable (t : Start Γ) (q : Quotients)
theorem work_calls (v : Values) {y : Last Γ} (h : y.1 ≠ t) (tries n : ℕ) : (work t q v tries n).Calls (· = y.point) 0 := by
  induction tries generalizing n with
  | zero => exact .pure _ _
  | succ k ih => exact .bind (b := 0) (.call_zero (by simp [h.symm]) 0) fun _ => .ite (.pure _ _) (ih _)
theorem work_few (v : Values) (tries n : ℕ) {T : Table₃ Γ} (hT : Small T) :
    ∀ r ∈ (lawWith (ro Ora₃.law) (work t q v tries n) T).support, #r.1.2 ≤ 27 := by
  induction tries generalizing n T with
  | zero => intro r hr; rw [mem_lawWith_pure.1 hr]; simp
  | succ k ih =>
    intro r hr
    rw [work, ora₃, lawWith_call_seq, PMF.mem_support_bind_iff] at hr
    obtain ⟨x, hx, hr⟩ := hr
    split_ifs at hr
    · obtain rfl := mem_lawWith_pure.1 hr
      exact (hT.ro hx).2
    · exact ih _ (hT.ro hx).1 r hr
/-- On new inputs each try gives a fixed set of positions with chance `2⁻²⁶⁹` at most. -/
theorem work_hits (hP : Places) (v : Values) {G : Finset (Fin 8192)} (hG : G ≠ ∅) (tries n : ℕ) {T : Table₃ Γ}
    (hT : ∀ m, n ≤ m → T (.finish t q v m) = none) :
    mean (lawWith (ro Ora₃.law) (work t q v tries n) T) (fun r => ind (G = r.1.2)) ≤ tries * 2⁻¹ ^ 269 := by
  induction tries generalizing n T with
  | zero => exact (mean_pure ..).le.trans ((ind_neg hG).le.trans zero_le)
  | succ k ih =>
    rw [work, ora₃, mean_lawWith_call_seq, ro_none _ (hT n le_rfl), mean_map, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _ : ℝ≥0∞)]
    refine (mean_mono _ (g' := fun w => ind (w.1 = 0 ∧ w.2 = G) + k * 2⁻¹ ^ 269) fun w _ => ?_).trans ?_
    · by_cases e : w.1 = 0
      · rw [if_pos e]
        exact (mean_pure ..).le.trans ((ind_mono fun h => ⟨e, h.symm⟩).trans le_self_add)
      · rw [if_neg e]
        refine (ih _ fun m hm => ?_).trans le_add_self
        exact (update_of_ne (by simp; omega) ..).trans (hT m (by omega))
    · rw [mean_add_const]; exact add_le_add_left ((hP.2.2 Γ t q v n).2 G) _
theorem card_more {F : Type} [Fintype F] [Nontrivial F] : (Fintype.card (Fin 6 → Fin 4 → Fin 27 → F) : ℝ≥0∞)⁻¹ ≤ 2⁻¹ ^ 249 := by
  have : 2 ^ 249 ≤ Fintype.card (Fin 6 → Fin 4 → Fin 27 → F) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]
    exact (Nat.pow_le_pow_right two_pos (by norm_num)).trans (Nat.pow_le_pow_left Fintype.one_lt_card _)
  rw [← ENNReal.inv_pow, ENNReal.inv_le_inv]; exact_mod_cast this
variable (v : Fin 6 → Fin 221 → Score)
theorem labour_calls {y : Last Γ} (h : y.1 ≠ t) : (labour t q v).Calls (· = y.point) 0 :=
  fun _ _ => .map (work_calls t q _ h _ _)
theorem labour_few {T : Table₃ Γ} (hT : Small T) : ∀ r ∈ (lawWith (ro Ora₃.law) (labour t q v) T).support, #r.1.2.2 ≤ 27 := by
  intro r hr
  obtain ⟨more, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨n, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  exact work_few t q _ _ _ hT x hx
/-- Each earlier call under the name of the proof adds `2⁻²⁴⁸` at most to the chance of a clash. -/
theorem labour_clash (hP : Places) (s : Lab Γ) :
    mean (lawWith (ro Ora₃.law) (labour t q v) s.chal) (fun r => ind (s.Clash t.1 r.1.2.2)) ≤
      2⁻¹ ^ 248 * ∑' y : Last Γ, ind (s.chal y.point ≠ none ∧ y.1.1 = t.1) := by
  set N := ∑' y : Last Γ, ind (s.chal y.point ≠ none ∧ y.1.1 = t.1)
  refine (mean_lawWith_sample_seq ..).le.trans ((mean_mono _ (g' := fun more =>
    ind (∃ y : Last Γ, (s.chal y.point ≠ none ∧ y.1.1 = t.1) ∧ more = y.2.2.1.2) + 2⁻¹ ^ 249 * N) fun more _ => ?_).trans ?_)
  · by_cases old : ∃ y : Last Γ, (s.chal y.point ≠ none ∧ y.1.1 = t.1) ∧ more = y.2.2.1.2
    · rw [ind_pos old]; exact (mean_ind_le_one ..).trans le_self_add
    refine le_trans ((mean_lawWith_sample_seq ..).le.trans (mean_le _ fun n _ => ?_)) le_add_self
    rw [mean_lawWith_map]
    refine (mean_ind_mono _ (E' := fun r => ∃ y : Last Γ, (s.chal y.point ≠ none ∧ y.1.1 = t.1) ∧
      ∃ w ∈ s.chal y.point, w.2 ≠ ∅ ∧ w.2 = r.1.2) fun r _ h => ?_).trans (mean_union _ _ _ fun y hy => ?_)
    · obtain ⟨ne, t', q', v', n', w, hw, e, -, e'⟩ := h
      exact ⟨(t', q', v', n'), ⟨by simp [Option.mem_def.1 hw], e⟩, w, hw, e' ▸ ne, e'⟩
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hy.1
      by_cases ne : w.2 = ∅
      · exact mean_le _ fun r _ => (ind_neg fun ⟨w', h, e, _⟩ => e (Option.some.inj (h.symm.trans hw) ▸ ne)).le.trans zero_le
      refine (mean_ind_mono _ fun r _ ⟨w', h, _, e⟩ => Option.some.inj (h.symm.trans hw) ▸ e).trans
        ((work_hits t q hP (v, more) ne _ n fun m _ => by_contra fun h => old ⟨(t, q, (v, more), m), ⟨h, rfl⟩, rfl⟩).trans (le_of_eq ?_))
      rw [show 269 = 20 + 249 from rfl, pow_add, ← mul_assoc, Nat.cast_pow, ← mul_pow, Nat.cast_ofNat,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
  · rw [mean_add_const, show (2⁻¹ ^ 248 : ℝ≥0∞) = 2⁻¹ ^ 249 + 2⁻¹ ^ 249 by
      rw [← two_mul, pow_succ' _ 248, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul], add_mul]
    exact add_le_add_left (mean_union _ _ _ fun y _ => (mean_ind_eq ..).le.trans ((unif_apply _).le.trans card_more)) _

/-! ## Digests -/
theorem mean_narrow (g : Seed → ℝ≥0∞) : mean (Common.unif Dig) (fun x => g (narrow x)) = mean (Common.unif Seed) g := by
  rw [← mean_unif_congr (Fin.appendEquiv 48 16), mean_unif_prod]
  refine mean_congr _ fun a _ => (mean_congr _ fun b _ => congrArg g (funext fun i => ?_)).trans (mean_const ..)
  exact Fin.append_left a b i
theorem mean_seed (S : Finset Seed) : mean (Common.unif Seed) (fun u => ind (u ∈ S)) ≤ #S * 2⁻¹ ^ 384 := by
  refine (mean_unif_set (S : Set Seed) #S (Set.encard_coe_eq_coe_finsetCard S).le).trans (le_of_eq ?_)
  rw [card_Seed, div_eq_mul_inv, ENNReal.inv_pow]
/-- A new digest falls in a given set of strings with chance `2⁻³⁸⁴` for each string. -/
theorem mean_key {z : Ora₃ Γ} (h : ¬ IsChallenge z) (S : Finset Seed) : mean z.law (fun v => ind (key z v ∈ S)) ≤ #S * 2⁻¹ ^ 384 := by
  cases z with
  | tree l r => exact (mean_narrow fun u => ind (u ∈ S)).le.trans (mean_seed S)
  | leaf | node | block | entries => exact mean_seed S
  | _ => exact absurd trivial h

end Glaze.Game.Argument
