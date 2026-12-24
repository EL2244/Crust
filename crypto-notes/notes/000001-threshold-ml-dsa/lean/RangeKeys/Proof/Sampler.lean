import RangeKeys.Statement.Sampler
import RangeKeys.Proof.FullMore
import ShortLived.Proof.Draw.Near
import ShortLived.Proof.Draw.Table
import Common.Tools.Given
import Common.Ladder.Proof.Convolve
/-! # The specification's sampler: its law, the draw back, and the claims at the rows -/
noncomputable section
namespace RangeKeys.Sampler
open Common ShortLived ShortLived.Draw Classical Finset Function
open scoped ENNReal

/-! ## The law -/
/-- One more weight of a coefficient. -/
def step (p : PMF ℤ) (w : ℕ) : PMF ℤ := do let v ← p; let a ← base; pure (v + w * a)
theorem value_def (ws : List ℕ) : value ws = ws.foldl step (pure 0) := rfl
theorem fold_eq (ws : List ℕ) (p : PMF ℤ) : ws.foldl step p = (do let x ← p; let r ← value ws; pure (x + r)) := by
  induction ws generalizing p with
  | nil => refine ext_mean fun φ => ?_; simp [value_def]
  | cons w ws ih =>
    rw [List.foldl_cons, ih, show value (w :: ws) = List.foldl step (pure 0) (w :: ws) from rfl, List.foldl_cons, ih]
    refine ext_mean fun φ => ?_
    simp only [step, mean_bind', mean_pure']
    simp only [zero_add, add_assoc]
theorem value_cons (w : ℕ) (ws : List ℕ) : value (w :: ws) = (do let a ← base; let r ← value ws; pure (w * a + r)) := by
  rw [value_def, List.foldl_cons, fold_eq]
  refine ext_mean fun φ => ?_
  simp only [step, mean_bind', mean_pure', zero_add]
theorem base_eq' : base = (unif Block).map fun v => signed (num v) := by rw [base, PMF.monad_map_eq_map]
theorem coef_cons {k : ℕ} (ws : List ℕ) (a : Block) (v : Fin k → Block) :
    coef ws (Fin.cons a v : Fin (k + 1) → Block) = (ws.getD 0 0 : ℤ) * signed (num a) + coef ws.tail v := by
  have g (j : ℕ) : ws.getD (j + 1) 0 = ws.tail.getD j 0 := by cases ws <;> simp
  unfold coef
  rw [Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)
  · rw [Fin.cons_zero, Fin.val_zero]
  · rw [Fin.cons_succ, Fin.val_succ, g]
theorem coef_law : ∀ (k : ℕ) (ws : List ℕ), ws.length ≤ k → (each k fun _ => unif Block).map (coef ws) = value ws
  | 0, ws, h => by
    obtain rfl : ws = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    refine ext_mean fun φ => ?_
    simp [coef, value_def, each]
  | k + 1, ws, h => by
    have ih := coef_law k ws.tail (by simp; omega)
    have e : value ws = (do let a ← base; let r ← value ws.tail; pure ((ws.getD 0 0 : ℤ) * a + r)) := by
      cases ws with
      | nil => refine ext_mean fun φ => ?_; simp [value_def]
      | cons w ws => rw [value_cons]; rfl
    rw [e, ← ih, base_eq']
    refine ext_mean fun φ => ?_
    simp only [each, mean_map, mean_bind', mean_pure', coef_cons]
theorem unif_blocks : unif Blocks = (do
    pure (← each (5 * 256) fun _ => each 5 fun _ => unif Block, ← each (6 * 256) fun _ => each 4 fun _ => unif Block)) := by
  rw [unif_prod, unif_pi, unif_pi]
  simp only [unif_pi]
  refine ext_mean fun φ => ?_
  simp only [mean_bind, mean_map, mean_bind', mean_pure']
theorem shape_law (ws ws' : List ℕ) (h : ws.length ≤ 5) (h' : ws'.length ≤ 4) :
    (unif Blocks).map (shapeOf ws ws') = pair ws ws' := by
  have a := Ladder.each_map (5 * 256) (fun _ => each 5 fun _ => unif Block) fun _ => coef ws
  have b := Ladder.each_map (6 * 256) (fun _ => each 4 fun _ => unif Block) fun _ => coef ws'
  simp only [coef_law 5 ws h, coef_law 4 ws' h'] at a b
  rw [unif_blocks, pair, a, b]
  refine ext_mean fun φ => ?_
  simp only [mean_map, mean_bind', mean_pure', shapeOf]
theorem rows_short : ∀ r ∈ rows, r.s1.length ≤ 5 ∧ r.s2.length ≤ 4 ∧ r.y1.length ≤ 5 ∧ r.y2.length ≤ 4 := by decide
theorem fits : Fits := fun G r h n a => by
  obtain ⟨l1, l2, l3, l4⟩ := rows_short r h.1
  show (unif Blocks).map (fun b => if a.val < G.ks then shapeOf r.s1 r.s2 b else shapeOf r.y1 r.y2 b) = lotLaw a
  unfold lotLaw
  split
  · rw [shape_law _ _ l1 l2, h.2.1]; rfl
  · rw [shape_law _ _ l3 l4, h.2.2.1]; rfl

/-! ## Blocks that give a base value -/
theorem size_iff (u s : ℕ) : Draw.sizeOf u = s ↔ c (s + 1) ≤ u ∧ (s = 0 ∨ u < c s) := by
  constructor
  · rintro rfl
    exact ⟨size_low u, (Classical.em (Draw.sizeOf u = 0)).imp id (size_high u)⟩
  · rintro ⟨h1, h2⟩
    have z (k : ℕ) (hk : 143 < k) : c k = 0 := by unfold c; rw [Icc_eq_empty (by omega), sum_empty]
    have hs : s ≤ 143 := by
      rcases h2 with h2 | h2
      · omega
      · by_contra h; rw [z s (by omega)] at h2; omega
    have e : ({k ∈ Icc 1 143 | u < c k} : Finset ℕ) = Icc 1 s := by
      ext k
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨a, b⟩, h⟩
        refine ⟨a, ?_⟩
        by_contra h'
        have := c_anti (show s + 1 ≤ k by omega); omega
      · rintro ⟨a, b⟩
        refine ⟨⟨a, by omega⟩, ?_⟩
        rcases h2 with rfl | h2
        · omega
        · exact h2.trans_le (c_anti b)
    unfold Draw.sizeOf; rw [e, Nat.card_Icc]; omega
theorem thr_eq {k : ℕ} (hk : 1 ≤ k) : thr k = c k := by
  by_cases h : k ≤ 143
  · exact tableOk k (mem_Icc.2 ⟨hk, h⟩)
  · have e : c k = 0 := by unfold c; rw [Icc_eq_empty (by omega), sum_empty]
    rw [e, thr, List.getD_eq_default _ _ (by rw [show thresholds.length = 143 from rfl]; omega)]
theorem signed_eq (x : ℕ) : signed x = if x % 2 = 1 then -(Draw.sizeOf (x / 2) : ℤ) else Draw.sizeOf (x / 2) := by
  rw [signed, size_eq]; rfl
theorem signed_iff (z : ℤ) (x : ℕ) : signed x = z ↔
    (z = 0 ∧ thr 1 ≤ x / 2) ∨ (0 < z ∧ x % 2 = 0 ∧ thr (z.toNat + 1) ≤ x / 2 ∧ x / 2 < thr z.toNat) ∨
      (z < 0 ∧ x % 2 = 1 ∧ thr ((-z).toNat + 1) ≤ x / 2 ∧ x / 2 < thr (-z).toNat) := by
  have s0 : Draw.sizeOf (x / 2) = 0 ↔ thr 1 ≤ x / 2 := by rw [size_iff, thr_eq le_rfl]; simp
  rw [signed_eq]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have e := size_iff (x / 2) (-z).toNat
    rw [thr_eq (show 1 ≤ (-z).toNat + 1 by omega), thr_eq (show 1 ≤ (-z).toNat by omega)]
    by_cases h : x % 2 = 1
    · rw [if_pos h, show (-(Draw.sizeOf (x / 2) : ℤ) = z) ↔ Draw.sizeOf (x / 2) = (-z).toNat by omega, e]
      constructor
      · rintro ⟨a, b⟩; exact .inr (.inr ⟨hz, h, a, b.resolve_left (by omega)⟩)
      · rintro (⟨a, -⟩ | ⟨a, -⟩ | ⟨-, -, a, b⟩)
        · omega
        · omega
        · exact ⟨a, .inr b⟩
    · rw [if_neg h]
      constructor
      · intro e; omega
      · rintro (⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a, -⟩) <;> omega
  · by_cases h : x % 2 = 1
    · rw [if_pos h, neg_eq_zero, Nat.cast_eq_zero, s0]; simp
    · rw [if_neg h, Nat.cast_eq_zero, s0]; simp
  · have e := size_iff (x / 2) z.toNat
    rw [thr_eq (show 1 ≤ z.toNat + 1 by omega), thr_eq (show 1 ≤ z.toNat by omega)]
    by_cases h : x % 2 = 1
    · rw [if_pos h]
      constructor
      · intro e; omega
      · rintro (⟨a, -⟩ | ⟨-, a, -⟩ | ⟨a, -⟩) <;> omega
    · rw [if_neg h, show ((Draw.sizeOf (x / 2) : ℤ) = z) ↔ Draw.sizeOf (x / 2) = z.toNat by omega, e]
      constructor
      · rintro ⟨a, b⟩; exact .inr (.inl ⟨hz, by omega, a, b.resolve_left (by omega)⟩)
      · rintro (⟨a, -⟩ | ⟨-, -, a, b⟩ | ⟨a, -⟩)
        · omega
        · exact ⟨a, .inr b⟩
        · omega

/-! ## Small tables -/
theorem base_small : ∀ a ∈ base.support, a.natAbs ≤ 143 := by
  intro a ha
  rw [base_eq', PMF.support_map] at ha
  obtain ⟨v, -, rfl⟩ := ha
  show (signed (num v)).natAbs ≤ 143
  rw [signed_eq]
  have := size_le (num v / 2)
  by_cases h : num v % 2 = 1
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega
theorem value_small (ws : List ℕ) : ∀ v ∈ (value ws).support, v.natAbs ≤ 143 * ws.sum := by
  induction ws with
  | nil =>
    intro v hv
    rw [value_def, List.foldl_nil, Ladder.pmf_pure, PMF.mem_support_pure_iff] at hv
    rw [hv]; simp
  | cons w ws ih =>
    intro v hv
    simp only [value_cons, Ladder.pmf_bind, Ladder.pmf_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hv
    obtain ⟨a, ha, r, hr, rfl⟩ := hv
    have := base_small a ha; have := ih r hr
    simp only [List.sum_cons]
    calc ((w : ℤ) * a + r).natAbs ≤ w * a.natAbs + r.natAbs := by
          refine (Int.natAbs_add_le _ _).trans ?_; rw [Int.natAbs_mul]; simp
      _ ≤ w * 143 + 143 * ws.sum := by gcongr
      _ = 143 * (w + ws.sum) := by ring
theorem tables : Tables := ⟨value_small, by decide⟩

/-! ## The chain -/
theorem each_succ_pmf {k : ℕ} (p : Fin (k + 1) → PMF ℤ) :
    each (k + 1) p = (do let a ← p 0; let v ← each k fun i => p i.succ; pure (Fin.cons a v)) := rfl
theorem total_cons {k : ℕ} (w : Fin (k + 1) → ℕ) (z : ℤ) (r : Fin k → ℤ) :
    total w (Fin.cons z r) = w 0 * z + total (Fin.tail w) r := by
  rw [total, Fin.sum_univ_succ]; rfl
theorem value_ofFn : ∀ (k : ℕ) (w : Fin k → ℕ), value (List.ofFn w) = (each k fun _ => base).map (total w)
  | 0, w => by
    refine ext_mean fun φ => ?_
    simp [value_def, each, total]
  | k + 1, w => by
    rw [List.ofFn_succ, value_cons, show (List.ofFn fun i => w i.succ) = List.ofFn (Fin.tail w) from rfl, value_ofFn k,
      each_succ_pmf]
    refine ext_mean fun φ => ?_
    simp only [mean_map, mean_bind', mean_pure', total_cons]
theorem value_apply {k : ℕ} (w : Fin k → ℕ) (v : ℤ) :
    value (List.ofFn w) v = mean (each k fun _ => base) fun zs => ind (total w zs = v) := by
  rw [value_ofFn, ← mean_ind_eq, mean_map]
theorem ite_dec {c : Prop} (d d' : Decidable c) (a b : ℝ≥0∞) : @ite _ c d a b = @ite _ c d' a b := by
  congr
theorem mean_zero_of {α} {p : PMF α} {T : α → Prop} (h : mean p (fun x => ind (T x)) = 0) (ψ : α → ℝ≥0∞) :
    mean p (fun x => if T x then ψ x else 0) = 0 := by
  have := (mean_ind_eq_zero p T).1 h
  exact (mean_congr p fun x hx => if_neg (this x hx)).trans (mean_const _ _)
theorem chain_mean : ∀ (k : ℕ) (w : Fin k → ℕ) (v : ℤ), value (List.ofFn w) v ≠ 0 → ∀ φ : (Fin k → ℤ) → ℝ≥0∞,
    value (List.ofFn w) v * mean (chain k w v) φ = mean (each k fun _ => base) fun zs => if total w zs = v then φ zs else 0
  | 0, w, v, hv, φ => by
    have : v = 0 := by
      by_contra c; apply hv; rw [value_apply]; simp [each, total, Ne.symm c]
    subst this
    rw [value_apply]
    simp [chain, each, total]
  | k + 1, w, v, hv, φ => by
    let J : PMF (ℤ × ℤ) := do let z ← base; let s ← value (List.ofFn (Fin.tail w)); pure (z, s)
    have hJ : J.toOuterMeasure {x | (w 0 : ℤ) * x.1 + x.2 = v} = value (List.ofFn w) v := by
      rw [← mean_ind, List.ofFn_succ, value_cons, ← mean_ind_eq]
      simp only [J, mean_bind', mean_pure']; rfl
    have ih (z : ℤ) (ψ : (Fin k → ℤ) → ℝ≥0∞) : mean (value (List.ofFn (Fin.tail w))) (fun s =>
        if (w 0 : ℤ) * z + s = v then mean (chain k (Fin.tail w) s) ψ else 0) =
        mean (each k fun _ => base) fun r => if (w 0 : ℤ) * z + total (Fin.tail w) r = v then ψ r else 0 := by
      have step (s : ℤ) : value (List.ofFn (Fin.tail w)) s * (if (w 0 : ℤ) * z + s = v then mean (chain k (Fin.tail w) s) ψ else 0)
          = ∑' r, if (w 0 : ℤ) * z + s = v then (each k fun _ => base) r * (if total (Fin.tail w) r = s then ψ r else 0) else 0 := by
        split
        · by_cases h0 : value (List.ofFn (Fin.tail w)) s = 0
          · rw [h0, zero_mul]
            exact ((mean_zero_of (p := each k fun _ => base) (T := fun r => total (Fin.tail w) r = s)
              (by rw [value_apply] at h0; exact h0) ψ).symm.trans (tsum_congr fun r => by beta_reduce; split_ifs <;> rfl))
          · exact (chain_mean k (Fin.tail w) s h0 ψ).trans (tsum_congr fun r => by beta_reduce; split_ifs <;> rfl)
        · rw [mul_zero]; simp
      rw [mean, tsum_congr step, ENNReal.tsum_comm, mean]
      refine tsum_congr fun r => ?_
      rw [tsum_eq_single (total (Fin.tail w) r) fun s hs => by split_ifs <;> simp_all]
      split_ifs <;> simp_all
    have g := mul_mean_given J (fun x => (w 0 : ℤ) * x.1 + x.2 = v)
      (fun x => mean (chain k (Fin.tail w) x.2) fun r => φ (Fin.cons x.1 r))
    rw [hJ] at g
    show value (List.ofFn w) v * mean (do
      let zs ← given J fun x => (w 0 : ℤ) * x.1 + x.2 = v
      let rest ← chain k (Fin.tail w) zs.2
      pure (Fin.cons zs.1 rest)) φ = _
    rw [mean_bind', show (fun zs : ℤ × ℤ => mean (do let rest ← chain k (Fin.tail w) zs.2; pure (Fin.cons zs.1 rest)) φ) =
      fun x => mean (chain k (Fin.tail w) x.2) fun r => φ (Fin.cons x.1 r) from funext fun _ => by simp only [mean_bind', mean_pure'], g]
    simp only [J, mean_bind', mean_pure', each_succ_pmf, total_cons]
    refine congrArg _ (funext fun z => ?_)
    refine Eq.trans ?_ (ih z _)
    exact mean_congr _ fun s _ => by split_ifs <;> rfl
theorem chain_eq (k : ℕ) (w : Fin k → ℕ) (v : ℤ) (hv : value (List.ofFn w) v ≠ 0) :
    chain k w v = given (each k fun _ => base) (total w · = v) := by
  have hM : (each k fun _ => base).toOuterMeasure {x | total w x = v} = value (List.ofFn w) v := by
    rw [value_ofFn, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  have top : value (List.ofFn w) v ≠ ⊤ := PMF.apply_ne_top _ _
  refine ext_mean fun φ => (ENNReal.mul_right_inj hv top).1 ?_
  rw [chain_mean k w v hv φ, ← hM, mul_mean_given]
  exact mean_congr _ fun x _ => by split_ifs <;> rfl

/-! ## Conditioning, step by step -/
section Given
variable {α β γ : Type}
theorem mass_eq_mean (p : PMF α) (T : α → Prop) : p.toOuterMeasure {x | T x} = mean p fun x => ind (T x) := (mean_ind p T).symm
theorem mass_ne_top (p : PMF α) (T : α → Prop) : p.toOuterMeasure {x | T x} ≠ ⊤ := by
  rw [mass_eq_mean]; exact mean_ind_ne_top p T
/-- Two means agree if they agree after a factor that is neither 0 nor ⊤. -/
theorem ext_by {p p' : PMF α} {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) (h : ∀ φ, c * mean p φ = c * mean p' φ) : p = p' :=
  ext_mean fun φ => (ENNReal.mul_right_inj h0 h1).1 (h φ)
/-- A draw given the test of a value that each continuation fixes. -/
theorem given_bind {p : PMF α} {K : α → PMF β} {g : β → γ} {h : α → γ} (hk : ∀ x ∈ p.support, ∀ y ∈ (K x).support, g y = h x)
    (v : γ) (h0 : p.toOuterMeasure {x | h x = v} ≠ 0) : given (p.bind K) (g · = v) = (given p (h · = v)).bind K := by
  have hm : (p.bind K).toOuterMeasure {y | g y = v} = p.toOuterMeasure {x | h x = v} := by
    rw [mass_eq_mean, mass_eq_mean, mean_bind]
    refine mean_congr _ fun x hx => ?_
    rw [mean_congr _ fun y hy => by rw [hk x hx y hy]]; exact mean_const _ _
  refine ext_by h0 (mass_ne_top _ _) fun φ => ?_
  rw [← hm, mul_mean_given, hm, mean_bind, mean_bind, mul_mean_given]
  refine mean_congr _ fun x hx => ?_
  split_ifs with e
  · exact mean_congr _ fun y hy => by rw [if_pos ((hk x hx y hy).trans e)]
  · exact (mean_congr _ fun y hy => by rw [if_neg (by rw [hk x hx y hy]; exact e)]).trans (mean_const _ _)
/-- Independent draws, given tests on each. -/
theorem given_two (p : PMF α) (q : PMF β) (f : α → β → γ) (T : γ → Prop) (A : α → Prop) (B : β → Prop)
    (hT : ∀ a b, T (f a b) ↔ A a ∧ B b) (hA : p.toOuterMeasure {x | A x} ≠ 0) (hB : q.toOuterMeasure {x | B x} ≠ 0) :
    given (do let a ← p; let b ← q; pure (f a b)) T = (do let a ← given p A; let b ← given q B; pure (f a b)) := by
  have hm : (do let a ← p; let b ← q; pure (f a b)).toOuterMeasure {x | T x} =
      p.toOuterMeasure {x | A x} * q.toOuterMeasure {x | B x} := by
    rw [mass_eq_mean, mass_eq_mean, mass_eq_mean, ← mean_mul_const]
    simp only [mean_bind', mean_pure', hT, ind_and]
    refine congrArg _ (funext fun a => ?_)
    rw [← mean_mul]
  refine ext_by (c := p.toOuterMeasure {x | A x} * q.toOuterMeasure {x | B x}) (mul_ne_zero hA hB)
    (ENNReal.mul_ne_top (mass_ne_top _ _) (mass_ne_top _ _)) fun φ => ?_
  rw [← hm, mul_mean_given, hm, mul_assoc]
  simp only [mean_bind', mean_pure']
  rw [← mean_mul, mul_mean_given]
  refine mean_congr _ fun a _ => ?_
  split_ifs with ha
  · rw [mul_mean_given]
    exact mean_congr _ fun b _ => by simp only [hT, ha, true_and]
  · exact (mean_congr _ fun b _ => by simp only [hT, ha, false_and, if_false]).trans (mean_const _ _)
theorem each_succ' {n : ℕ} (p : Fin (n + 1) → PMF α) :
    each (n + 1) p = (do let a ← p 0; let v ← each n fun i => p i.succ; pure (Fin.cons a v : Fin (n + 1) → α)) := rfl
theorem mean_each : ∀ (n : ℕ) (p : Fin n → PMF α) (T : Fin n → α → Prop),
    mean (each n p) (fun v => ind (∀ i, T i (v i))) = ∏ i, mean (p i) fun x => ind (T i x)
  | 0, p, T => by
    show mean (PMF.pure Fin.elim0) _ = _
    rw [mean_pure, Finset.univ_eq_empty, Finset.prod_empty]
    exact ind_pos fun i => i.elim0
  | n + 1, p, T => by
    rw [Fin.prod_univ_succ, ← mean_each n (fun i => p i.succ) (fun i => T i.succ), ← mean_mul_const]
    rw [each_succ']
    simp only [mean_bind', mean_pure', Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ind_and]
    refine mean_congr _ fun a _ => ?_
    rw [← mean_mul]
theorem mass_each (n : ℕ) (p : Fin n → PMF α) (T : Fin n → α → Prop) :
    (each n p).toOuterMeasure {v | ∀ i, T i (v i)} = ∏ i, (p i).toOuterMeasure {x | T i x} := by
  rw [mass_eq_mean (each n p) (fun v => ∀ i, T i (v i)), mean_each]
  exact Finset.prod_congr rfl fun i _ => (mass_eq_mean (p i) (T i)).symm
theorem given_each : ∀ (n : ℕ) (p : Fin n → PMF α) (T : Fin n → α → Prop), (∀ i, (p i).toOuterMeasure {x | T i x} ≠ 0) →
    given (each n p) (fun v => ∀ i, T i (v i)) = each n fun i => given (p i) (T i)
  | 0, p, T, _ => by
    have h1 : (each 0 p).toOuterMeasure {v | ∀ i : Fin 0, T i (v i)} = 1 := by rw [mass_each]; simp
    refine ext_by (c := 1) one_ne_zero ENNReal.one_ne_top fun φ => ?_
    rw [← h1, mul_mean_given, h1]
    simp [each]
  | n + 1, p, T, h => by
    rw [each_succ', each_succ', given_two (p 0) (each n fun i => p i.succ) (fun a v => (Fin.cons a v : Fin (n + 1) → α)) _ (T 0) (fun v => ∀ i, T i.succ (v i))
      (fun a v => by simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]) (h 0)
      (by rw [mass_each]; exact Finset.prod_ne_zero_iff.2 fun i _ => h i.succ),
      given_each n (fun i => p i.succ) (fun i => T i.succ) fun i => h i.succ]
theorem mem_support_each {n : ℕ} {p : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n p).support) (i : Fin n) :
    v i ∈ (p i).support := by
  rw [PMF.mem_support_iff, each_apply] at h
  exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ _)
theorem disint (p : PMF α) (f : α → β) : (p.map f).bind (fun y => given p (f · = y)) = p := by
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean]
  have e (y : β) : (p.map f) y * mean (given p (f · = y)) φ = mean p fun x => if f x = y then φ x else 0 := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact mul_mean_given p (f · = y) φ
  rw [tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (f x) fun y hy => by rw [if_neg (Ne.symm hy), mul_zero]]
  simp
theorem each_bind : ∀ (n : ℕ) (p : Fin n → PMF α) (K : Fin n → α → PMF β),
    (each n fun i => (p i).bind (K i)) = (each n p).bind fun v => each n fun i => K i (v i)
  | 0, p, K => by refine ext_mean fun φ => ?_; simp [each]
  | n + 1, p, K => by
    show (do let a ← (p 0).bind (K 0); let v ← each n fun i => (p i.succ).bind (K i.succ); pure (Fin.cons a v : Fin (n + 1) → β)) =
      (do let a ← p 0; let v ← each n fun i => p i.succ; pure (Fin.cons a v : Fin (n + 1) → α)).bind fun u =>
        do let a ← K 0 (u 0); let v ← each n fun i => K i.succ (u i.succ); pure (Fin.cons a v : Fin (n + 1) → β)
    rw [each_bind n]
    refine ext_mean fun φ => ?_
    simp only [mean_bind, mean_bind', mean_pure', Fin.cons_zero, Fin.cons_succ]
    refine mean_congr _ fun x _ => ?_
    exact mean_comm _ _ _
end Given

/-! ## The draw back -/
theorem unif_block : unif Block = base.bind blockFor := by
  rw [base_eq']; exact (disint _ _).symm
theorem blockFor_support {z : ℤ} (hz : z ∈ base.support) {u : Block} (hu : u ∈ (blockFor z).support) : signed (num u) = z := by
  refine given_passes (p := unif Block) (test := fun u => signed (num u) = z) ?_ hu
  show (unif Block).toOuterMeasure ((fun v => signed (num v)) ⁻¹' {z}) ≠ 0
  rw [← PMF.toOuterMeasure_map_apply, show (unif Block).map (fun v => signed (num v)) = base from base_eq'.symm,
    PMF.toOuterMeasure_apply_singleton]
  exact hz
theorem backCoef_eq (ws : List ℕ) (k : ℕ) (v : ℤ) (hv : ∃ u : Fin k → Block, coef ws u = v) :
    backCoef ws k v = given (each k fun _ => unif Block) (coef ws · = v) := by
  obtain ⟨u₀, hu₀⟩ := hv
  have hz : (fun j => signed (num (u₀ j))) ∈ (each k fun _ => base).support := by
    rw [PMF.mem_support_iff, each_apply]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    rw [← PMF.mem_support_iff, base_eq', PMF.mem_support_map_iff]
    exact ⟨u₀ j, PMF.mem_support_uniformOfFintype _, rfl⟩
  have h0 : (each k fun _ => base).toOuterMeasure {zs | total (weights k ws) zs = v} ≠ 0 :=
    event_ne_zero_iff.2 ⟨_, hu₀, hz⟩
  have hv : value (List.ofFn (weights k ws)) v ≠ 0 := by
    rwa [value_ofFn, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have e : (each k fun _ => unif Block) = (each k fun _ => base).bind fun zs => each k fun j => blockFor (zs j) := by
    simp only [unif_block]; exact each_bind k (fun _ => base) fun _ => blockFor
  rw [e, given_bind (h := total (weights k ws)) (fun zs hzs u hu => ?_) v h0, ← chain_eq k _ v hv]
  · rfl
  · show coef ws u = total (weights k ws) zs
    unfold coef total weights
    exact sum_congr rfl fun j _ => by rw [blockFor_support (mem_support_each hzs j) (mem_support_each hu j)]
theorem each_full {n m : ℕ} (v : Fin n → Fin m → Block) : v ∈ (each n fun _ => each m fun _ => unif Block).support := by
  simp only [← unif_pi]; exact PMF.mem_support_uniformOfFintype _
theorem shape_fst (ws ws' : List ℕ) (b : Blocks) (i : Fin (5 * 256)) : (shapeOf ws ws' b).1 i = coef ws (b.1 i) := by
  unfold shapeOf; dsimp only
theorem shape_snd (ws ws' : List ℕ) (b : Blocks) (i : Fin (6 * 256)) : (shapeOf ws ws' b).2 i = coef ws' (b.2 i) := by
  unfold shapeOf; dsimp only
theorem back_eq (ws ws' : List ℕ) (x : Pair) (hx : ∃ b, shapeOf ws ws' b = x) :
    back ws ws' x = given (unif Blocks) (shapeOf ws ws' · = x) := by
  obtain ⟨b₀, rfl⟩ := hx
  have full' {m : ℕ} (T : (Fin m → Block) → Prop) (b : Fin m → Block) (hb : T b) :
      (each m fun _ => unif Block).toOuterMeasure {y | T y} ≠ 0 := by
    rw [← unif_pi]; exact event_ne_zero_iff.2 ⟨b, hb, PMF.mem_support_uniformOfFintype _⟩
  have hT : ∀ (a : Fin (5 * 256) → Fin 5 → Block) (c : Fin (6 * 256) → Fin 4 → Block),
      shapeOf ws ws' (a, c) = shapeOf ws ws' b₀ ↔
        (∀ i, coef ws (a i) = (shapeOf ws ws' b₀).1 i) ∧ ∀ i, coef ws' (c i) = (shapeOf ws ws' b₀).2 i := fun a c => by
    rw [Prod.ext_iff, funext_iff, funext_iff]
    exact ⟨fun h => ⟨fun i => (shape_fst ws ws' (a, c) i).symm.trans (h.1 i), fun i => (shape_snd ws ws' (a, c) i).symm.trans (h.2 i)⟩,
      fun h => ⟨fun i => (shape_fst ws ws' (a, c) i).trans (h.1 i), fun i => (shape_snd ws ws' (a, c) i).trans (h.2 i)⟩⟩
  have g2 := given_two (each (5 * 256) fun _ => each 5 fun _ => unif Block) (each (6 * 256) fun _ => each 4 fun _ => unif Block)
    Prod.mk (fun y => shapeOf ws ws' y = shapeOf ws ws' b₀) (fun a => ∀ i, coef ws (a i) = (shapeOf ws ws' b₀).1 i)
    (fun a => ∀ i, coef ws' (a i) = (shapeOf ws ws' b₀).2 i) hT
    (event_ne_zero_iff.2 ⟨b₀.1, fun i => (shape_fst ..).symm, each_full _⟩)
    (event_ne_zero_iff.2 ⟨b₀.2, fun i => (shape_snd ..).symm, each_full _⟩)
  rw [unif_blocks]
  refine Eq.trans ?_ g2.symm
  rw [given_each _ _ (fun i u => coef ws u = (shapeOf ws ws' b₀).1 i) fun i => full' _ (b₀.1 i) (shape_fst ..).symm,
    given_each _ _ (fun i u => coef ws' u = (shapeOf ws ws' b₀).2 i) fun i => full' _ (b₀.2 i) (shape_snd ..).symm]
  have e1 : (fun i => given (each 5 fun _ => unif Block) fun u => coef ws u = (shapeOf ws ws' b₀).1 i) =
      fun i => backCoef ws 5 ((shapeOf ws ws' b₀).1 i) := funext fun i => (backCoef_eq ws 5 _ ⟨b₀.1 i, (shape_fst ..).symm⟩).symm
  have e2 : (fun i => given (each 4 fun _ => unif Block) fun u => coef ws' u = (shapeOf ws ws' b₀).2 i) =
      fun i => backCoef ws' 4 ((shapeOf ws ws' b₀).2 i) := funext fun i => (backCoef_eq ws' 4 _ ⟨b₀.2 i, (shape_snd ..).symm⟩).symm
  rw [e1, e2]
  rfl
theorem back_holds : Back := ⟨fun ws ws' x _ _ hx => back_eq ws ws' x hx, chain_eq, signed_iff⟩

/-! ## The claims at the rows -/
theorem atRows (full : Full.AtRows) : Sampler.AtRows := by
  intro G E w hG r hr hU hΛ n 𝒜 k m' m hA hk hc
  exact full G _ E w hG (fits G r hr n) r hr hU hΛ 𝒜 k m' m hA hk hc
theorem atRowsQuantum (full : Full.AtRowsQuantum) : Sampler.AtRowsQuantum := by
  intro G E w hG r hr hU hΛ n 𝒜 k d h m' m c hc hA hk hd hc'
  exact full G _ E w hG (fits G r hr n) r hr hU hΛ 𝒜 k d h m' m c hc hA hk hd hc'
end RangeKeys.Sampler
