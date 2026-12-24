import TowerProofs.ChildCommitBuiltField
import TowerProofs.ChildTies
/-! The rounds of sr and er, with pads. A pad list l holds the weights of the pads used so far; p gives their values and pdot l p pairs the two. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP
variable {K Msg Cell σ ι : Type} [Field K] [Fintype K] [CharP K 2] (dE : Msg → ℕ → K) (ch : Cell → Option K)
def nx (c a b y : K) : K := a + y * (c + b) + y * y * b
def pl (l : List K) (y : K) : List K := l.map (· * y) ++ [1, y + y * y]
/-- n rounds of sr: coins, claim, pad weights -/
def sr : ℕ → K → List K → IP Msg Cell (List K × K × List K)
  | 0, c, l => .ret ([], c, l)
  | n + 1, c, l => send 6 fun e => chal ch fun y => (sr n (nx c (dE e 0) (dE e 1) y) (pl l y)).bind fun o => .ret (y :: o.1, o.2)
/-- rounds of er at the point r -/
def er : List K → K → List K → IP Msg Cell (List K × K × List K)
  | [], c, l => .ret ([], c, l)
  | r :: t, c, l => send 6 fun e => chal ch fun y => (er t (c + ((r + y) * dE e 0 + (r + y * y) * dE e 1)) (l ++ [r + y, r + y * y])).bind fun o => .ret (y :: o.1, o.2)
theorem pdot_nil (p : ℕ → K) : pdot [] p = 0 := by simp [pdot, dot]
theorem pdot_zero (l : List K) : pdot l 0 = 0 := by simp [pdot, dot]
theorem pdot_snoc (l : List K) (a) (p : ℕ → K) : pdot (l ++ [a]) p = pdot l p + a * p l.length := by simpa using pdot_app l 1 (fun _ => a) p
theorem pdot_two (l : List K) (a b) (p : ℕ → K) : pdot (l ++ [a, b]) p = pdot l p + a * p l.length + b * p (l.length + 1) := by
  rw [show l ++ [a, b] = l ++ [a] ++ [b] by simp, pdot_snoc, pdot_snoc, List.length_append]; rfl
theorem pdot_map (l : List K) (y) (p : ℕ → K) : pdot (l.map (· * y)) p = y * pdot l p := by
  simp only [pdot, dot, List.length_map, mul_sum]; exact sum_congr rfl fun i m => by simp [mem_range.1 m]; ring
theorem pdot_pl (l : List K) (y) (p : ℕ → K) : pdot (pl l y) p = y * pdot l p + p l.length + (y + y * y) * p (l.length + 1) := by rw [pl, pdot_two, pdot_map, List.length_map, one_mul]
/-- one round of sr against any target t of degree 2 -/
theorem nx_pr {t : K → K} (d : Deg 2 t) {c l} {p : ℕ → K} (n : c ≠ pdot l p + (t 0 + t 1)) (a b) : (pr fun y => nx c a b y = pdot (pl l y) p + t y) ≤ 2 / Fintype.card K := by
  simp only [pdot_pl, nx]
  have y2 : Deg 2 fun y : K => y * y := Deg.id.mul Deg.id
  have y1 : Deg 2 fun y : K => y := Deg.id.le one_le_two
  refine le_trans (Deg.pr (d := 2) (((Deg.const _).add (y1.mulc _)).add (y2.mulc _)) ((((y1.mulc _).add (Deg.const _)).add ((y1.add y2).mulc _)).add d) fun e => n ?_) (by simp)
  have e0 := congrFun e 0; have e1 := congrFun e 1
  linear_combination e0 + e1 + (p l.length + p (l.length + 1) - a - b) * two0 (K := K)
variable [Fintype Cell] {ε δ : ℝ} {ch}
theorem sr_inv (d : Draw ε δ ch) (st : K → σ → σ) (I : ℕ → σ → K → List K → Prop) (h : ∀ n s c l a b, I (n + 1) s c l → (pr fun y => ¬ I n (st y s) (nx c a b y) (pl l y)) ≤ δ) :
    ∀ n s c l, I n s c l → Safe ε (fun o => o.1.length = n ∧ I 0 (o.1.foldl (fun s y => st y s) s) o.2.1 o.2.2) (sr dE ch n c l)
  | 0, _, _, _, i => ⟨rfl, i⟩
  | n + 1, s, c, l, i => fun _ => safe_chal d _ (h n s c l _ _ i) fun _ z => (sr_inv d st I h n _ _ _ (not_not.1 z)).bind fun _ x => ⟨congrArg (· + 1) x.1, x.2⟩
theorem sr_len (e0 : 0 ≤ ε) : ∀ n c l, Safe ε (fun o => o.1.length = n) (sr dE ch n c l)
  | 0, _, _ => rfl
  | n + 1, _, _ => fun _ => safe_chal0 e0 fun _ => (sr_len e0 n _ _).bind fun _ x => congrArg (· + 1) x
/-- a false sum of inner products stays false; T is free of the variables -/
theorem sr_safe (d : Draw ε (2 / Fintype.card K) ch) (s : Finset ι) (p : ℕ → K) (m : ℕ) : ∀ n (A f : ι → ℕ → K) T c l, c ≠ pdot l p + (T + ∑ k ∈ s, ip (m + n) (A k) (f k)) →
    Safe ε (fun o => o.1.length = n ∧ o.2.1 ≠ pdot o.2.2 p + (o.1.prod * T + ∑ k ∈ s, ip m (folds o.1 (A k)) (folds o.1 (f k)))) (sr dE ch n c l)
  | 0, _, _, _, _, _, i => ⟨rfl, by simpa using i⟩
  | n + 1, A, f, T, c, l, i => fun _ => safe_chal d _ (nx_pr (t := fun y => y * T + ∑ k ∈ s, ip (m + n) (fold y (A k)) (fold y (f k))) (((Deg.id.mulc _).le one_le_two).add (Deg.sum _ fun _ _ => ip_deg _ _ _))
      (fun e => i (by rw [e]; simp only [← add_assoc m, ip_succ, sum_add_distrib]; ring)) _ _) fun y z => (sr_safe d s p m n _ _ _ _ _ z).bind fun o x =>
      ⟨congrArg (· + 1) x.1, by simpa only [List.prod_cons, folds_cons, mul_assoc, mul_left_comm y] using x.2⟩
/-- a nonzero table stays nonzero -/
theorem sr_nz (d : Draw ε (2 / Fintype.card K) ch) (N : ℕ) : ∀ n (f : ℕ → K) c l, (∃ i < 2 ^ n * N, f i ≠ 0) → Safe ε (fun o => o.1.length = n ∧ ∃ i < N, folds o.1 f i ≠ 0) (sr dE ch n c l)
  | 0, _, _, _, i => ⟨rfl, by simpa using i⟩
  | n + 1, f, c, l, i => fun _ => safe_chal d _ ((fold_nz (N := 2 ^ n * N) (by rwa [pow_succ', mul_assoc] at i)).trans (by gcongr; norm_num)) fun _ z =>
      (sr_nz d N n _ _ _ (not_not.1 z)).bind fun _ x => ⟨congrArg (· + 1) x.1, x.2⟩
end RecursiveVerifier
