import QuantumRewinding.ItemEnergy
/-! The extractor, the games of the Fills and the chain for one item. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem Run.advT_lin {Ω Tb M ι : Type} [Fintype Ω] [Fintype M] (R : Run E Ω Tb M)
    (fill : ℕ → (ℕ → Tb) → (ℕ → M) → Prog E E Tb) (adv : ℕ → (ℕ → Tb) → (ℕ → M) → E → ℝ) (s : Finset ι) (c : ℝ)
    (a : ι → ℕ → (ℕ → Tb) → (ℕ → M) → E → ℝ) (r : ℕ)
    (h : ∀ i < r, ∀ tb ms x, adv i tb ms x = c * ∑ j ∈ s, a j i tb ms x) (k : ℕ) :
    ∀ i tb ms x, i + k ≤ r → R.advT fill adv k i tb ms x = c * ∑ j ∈ s, R.advT fill (a j) k i tb ms x := by
  induction k with
  | zero => intros; simp [Run.advT]
  | succ k ih =>
    intro i tb ms x hk
    simp only [Run.advT, h i (by omega), fun tb ms x => ih (i + 1) tb ms x (by omega), Finset.sum_add_distrib,
      mul_add, ← Finset.mul_sum, Prog.ex_cmul, ← Prog.ex_sum]
    congr 3; funext t y; exact Finset.sum_comm

/-- Accuracies and parameters of the Fills. -/
structure FP (M : Data) where
  (ζ ζ' Np : ℝ)
  Jmax : ℕ
  (J n C : M.Item → ℕ → ℕ)

namespace FP
open Classical
variable {M : Data} (Φ : FP M)
/-- ζ for leaves and ζ' for nodes; half for the first round, 1/2r for each other. -/
def acc (u : M.Item) (i : ℕ) : ℝ := (if M.node u.1 then Φ.ζ' else Φ.ζ) / (if i = 0 then 2 else 2 * M.r : ℝ)
def N (M : Data) (i : ℕ) : ℝ := if i = 0 then Fintype.card M.Pos + 1 else 1
def N' (i : ℕ) : ℝ := if i = 0 then Φ.Np else 1
structure Hyp (ν : ℝ) : Prop where
  pos : ∀ ρ, ((M.pos ρ).card + 1 : ℝ) ≤ Φ.Np
  par : ∀ u i, FillPar ν (Φ.acc u i) (N M i) (Φ.N' i) (Φ.J u i) (Φ.n u i) (Φ.C u i)
  J : ∀ u i, Φ.J u i ≤ Φ.Jmax
  ζ0 : 0 ≤ Φ.ζ
  ζ0' : 0 ≤ Φ.ζ'
end FP

namespace Par
open Classical
variable {M : Data} {P : Par M} (hP : P.Hyp) (h : M.Hyp) (Φ : FP M)
/-- The supply of round i. -/
def supply (u : M.Item) (i : ℕ) (tb : ℕ → Tb M) (ms : ℕ → Ms M) : Supply M.Hs P.F1 (Sup M) (Option M.Pos) M.Vv where
  J := P.J u
  V := P.V
  s := (P.run u).sup i tb ms
  pl := places M i
  opens := opens i
  val ω := M.val i (bodyS ω)
  con := hP.J_con h u
  orth := hP.V_orth
  sub ω := by unfold opens places; split_ifs <;> simp
def fill (u : M.Item) (i : ℕ) (tb : ℕ → Tb M) (ms : ℕ → Ms M) : Prog M.Hs M.Hs (Tb M) :=
  (supply hP h u i tb ms).Fill ((P.run u).H i tb) P.ν (Φ.acc u i) (Φ.N' i) (Φ.J u i) (Φ.n u i) (Φ.C u i)
def gap (u : M.Item) (j i : ℕ) (tb : ℕ → Tb M) (ms : ℕ → Ms M) (x : M.Hs) : ℝ :=
  (supply hP h u i tb ms).Gap ((P.run u).H i tb) P.ν (Φ.acc u i) (FP.N M i) (Φ.N' i) (Φ.J u i) (Φ.n u i) (Φ.C u i) j x
/-- Placeholder for outcomes not yet measured. -/
def ms0 (u : M.Item) : ℕ → Ms M := fun _ => (.inl u.1, (h.ok_ne u.1).choose)
/-- The whole run for the item u. -/
def whole (u : M.Item) : Prog M.Hs M.Hs ((ℕ → Tb M) × (ℕ → Ms M)) :=
  (P.run u).prog (fill hP h Φ u) (M.rd u.1) 0 (fun _ _ => none) (ms0 h u)
/-- The extractor: measure Π and the leaf's item, then run. -/
def extractor : Prog M.Hs M.Hs (M.Item × (ℕ → Tb M) × (ℕ → Ms M)) :=
  (Prog.meas (fun u => u) fun u => if M.node u.1 then 0 else pj (M.hasI u)).bind fun u =>
    (whole hP h Φ u).bind fun s => Prog.one (u, s) 1
/-- Advantage in the games of round i, epoch j, in the experiment that leaves Π_u φ/√(d+1). -/
def fillGame (φ : M.Hs) (i j : ℕ) : ℝ := (∑ u, (P.run u).advT (fill hP h Φ u)
  (fun i' tb ms x => if i' = i ∧ j < Φ.J u i' then gap hP h Φ u j i' tb ms x else 0)
    (M.rd u.1) 0 (fun _ _ => none) (ms0 h u) (pj (M.hasI u) φ)) / (M.d + 1)
/-- Chance that a final measurement of the supply gives a body that differs from an entry. -/
def colGame (φ : M.Hs) : ℝ :=
  (∑ u, (whole hP h Φ u).ex (fun s y => ev ((P.run u).Vne s.1) y) (pj (M.hasI u) φ)) / (M.d + 1)

theorem fill_spec (hΦ : Φ.Hyp P.ν) (u : M.Item) (i : ℕ) (tb : ℕ → Tb M) (ms : ℕ → Ms M) :
    FillSpec ((P.run u).H i tb) (P.run u).V ((P.run u).sup i tb ms) ((P.run u).full i) (Φ.acc u i)
      (fill hP h Φ u i tb ms) fun x => 6 / 14.21 * ∑ j ∈ range (Φ.J u i), gap hP h Φ u j i tb ms x :=
  (supply hP h u i tb ms).Fill_spec ((hP.run_ok h u).H_pos i tb) (hP.H_le h i tb) (hΦ.par u i)
    (by simp only [supply, places, FP.N]; split_ifs <;> simp) fun ω _ => by
      simp only [supply, opens, FP.N']
      split_ifs
      · refine le_trans ?_ (hΦ.pos (M.recL (labS ω)))
        exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)
      · simp
include h in
theorem err_le (hΦ : Φ.Hyp P.ν) (u : M.Item) : ∑ j ∈ Ico 0 (M.rd u.1), (Φ.acc u j + (P.run u).η j)
    ≤ if M.node u.1 then eta M.K P.C + Φ.ζ' else Φ.ζ := by
  have r1 : (0 : ℝ) < M.r := by exact_mod_cast (h.rd_pos u.1).trans_le (h.rd_le u.1)
  have a : ∀ z : ℝ, 0 ≤ z → ∑ j ∈ Ico 0 (M.rd u.1), z / (if j = 0 then 2 else 2 * M.r : ℝ) ≤ z := fun z hz => by
    rw [Finset.sum_eq_sum_Ico_succ_bot (h.rd_pos u.1), if_pos rfl,
      Finset.sum_congr rfl (g := fun _ => z / (2 * M.r)) fun j hj => by rw [if_neg (by have := (mem_Ico.1 hj).1; omega)],
      Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    have : ((M.rd u.1 - (0 + 1) : ℕ) : ℝ) ≤ M.r := by exact_mod_cast (Nat.sub_le _ _).trans (h.rd_le u.1)
    calc _ ≤ z / 2 + M.r * (z / (2 * M.r)) := by gcongr
      _ = z := by field_simp; ring
  have b := sum_ite_le (Ico 0 (M.rd u.1)) (M.node u.1) (M.io u.1) (eta_nonneg h P.C)
  rw [Finset.sum_add_distrib]
  refine (add_le_add (a _ ?_) b).trans (le_of_eq ?_)
  · split_ifs; exacts [hΦ.ζ0', hΦ.ζ0]
  · split_ifs <;> ring
/-- The chain for one item, started on Π_u φ. -/
theorem item_bound (hΦ : Φ.Hyp P.ν) (u : M.Item) (φ : M.Hs) :
    ∑ ω, ev ((P.run u).V ω) (pj (M.hasI u) φ) ≤
      (whole hP h Φ u).pr (fun s => wit u s.1 s.2) (pj (M.hasI u) φ)
      + (whole hP h Φ u).ex (fun s y => ev ((P.run u).Vne s.1) y) (pj (M.hasI u) φ)
      + (P.α * ∑ j ∈ range (M.rd u.1), ev (P.Fu u j) (pj (M.hasI u) φ) + ev (P.Own u) (pj (M.hasI u) φ))
      + (if M.node u.1 then eta M.K P.C + Φ.ζ' else Φ.ζ) * ‖pj (M.hasI u) φ‖ ^ 2
      + 6 / 14.21 * ∑ a ∈ range M.r ×ˢ range Φ.Jmax, (P.run u).advT (fill hP h Φ u)
        (fun i' tb ms x => if i' = a.1 ∧ a.2 < Φ.J u i' then gap hP h Φ u a.2 i' tb ms x else 0)
          (M.rd u.1) 0 (fun _ _ => none) (ms0 h u) (pj (M.hasI u) φ) := by
  have c := Run.chain _ _ (hP.run_ok h u) (Φ.acc u) (fun i => (hΦ.par u i).ζ0.le)
    (fun i _ tb ms => fill_spec hP h Φ hΦ u i tb ms) (M.rd u.1) 0 (fun _ _ => none) (ms0 h u) (Nat.zero_add _)
    (pj (M.hasI u) φ) ⟨(pj_proj _).ap φ, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  rw [Run.advT_lin _ _ _ (range M.r ×ˢ range Φ.Jmax) (6 / 14.21)
    (fun a i' tb ms x => if i' = a.1 ∧ a.2 < Φ.J u i' then gap hP h Φ u a.2 i' tb ms x else 0) M.r
    (fun i hi tb ms x => by
      rw [Finset.sum_product, Finset.sum_eq_single (s := range M.r) i (fun i' _ ne => by simp [ne.symm]) (by simp [hi])]
      simp only [true_and, ← Finset.sum_filter]
      congr 2; ext j; have := hΦ.J u i; simp only [mem_filter, mem_range]; omega)
    _ _ _ _ _ (by simpa using h.rd_le u.1), if_pos (fun j hj => absurd hj (Nat.not_lt_zero j)), Prog.ex_plus,
    Run.H, ev_add, ev_sub, ev_one, ev_sum, ev_sum,
    show (P.run u).cov 0 (fun _ _ => none) = univ from by simp [Run.cov]] at c
  have g := hP.G_sum (u := u) (Ico 0 (M.rd u.1)) (pj (M.hasI u) φ)
  have e := mul_le_mul_of_nonneg_right (err_le h Φ hΦ u) (sq_nonneg ‖pj (M.hasI u) φ‖)
  rw [Finset.range_eq_Ico]
  exact le_trans (by simp only [whole, Prog.pr]; change _ ≤ _ + _ + ∑ j ∈ Ico 0 (P.run u).r, _ + (∑ j ∈ Ico 0 (P.run u).r, _) * _ + _; simp only [show (P.run u).wit = wit u from rfl] at c; linarith) (add_le_add (add_le_add (add_le_add le_rfl g) e) le_rfl)
theorem extractor_pr (φ : M.Hs) : (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ
    = ∑ u, (whole hP h Φ u).pr (fun s => wit u s.1 s.2) (pj (M.hasI u) φ) := by
  simp only [extractor, Prog.pr, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases n : M.node u.1
  · simp only [fun tb ms => eq_false fun w : wit u tb ms => w.1 n, if_false, Prog.ex_zero]
  · rw [if_neg n]
end Par

end QuantumRewinding
