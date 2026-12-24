import QuantumRewinding.DataExtraction
/-! The extractor, the games and the main theorem, for filters and reads given as data. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace APar
open Classical
variable {M : Data} {P : APar M} (hP : P.Hyp) (h : M.Hyp) (Φ : FP M)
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
include hP h in
theorem err_le (hΦ : Φ.Hyp P.ν) (u : M.Item) : ∑ j ∈ Ico 0 (M.rd u.1), (Φ.acc u j + (P.run u).η j)
    ≤ if M.node u.1 then P.η + Φ.ζ' else Φ.ζ := by
  have r1 : (0 : ℝ) < M.r := by exact_mod_cast (h.rd_pos u.1).trans_le (h.rd_le u.1)
  have a : ∀ z : ℝ, 0 ≤ z → ∑ j ∈ Ico 0 (M.rd u.1), z / (if j = 0 then 2 else 2 * M.r : ℝ) ≤ z := fun z hz => by
    rw [Finset.sum_eq_sum_Ico_succ_bot (h.rd_pos u.1), if_pos rfl,
      Finset.sum_congr rfl (g := fun _ => z / (2 * M.r)) fun j hj => by rw [if_neg (by have := (mem_Ico.1 hj).1; omega)],
      Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    have : ((M.rd u.1 - (0 + 1) : ℕ) : ℝ) ≤ M.r := by exact_mod_cast (Nat.sub_le _ _).trans (h.rd_le u.1)
    calc _ ≤ z / 2 + M.r * (z / (2 * M.r)) := by gcongr
      _ = z := by field_simp; ring
  have b := sum_ite_le (Ico 0 (M.rd u.1)) (M.node u.1) (M.io u.1) hP.η0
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
      + (if M.node u.1 then P.η + Φ.ζ' else Φ.ζ) * ‖pj (M.hasI u) φ‖ ^ 2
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
  have e := mul_le_mul_of_nonneg_right (err_le hP h Φ hΦ u) (sq_nonneg ‖pj (M.hasI u) φ‖)
  rw [Finset.range_eq_Ico]
  exact le_trans (by simp only [whole, Prog.pr]; change _ ≤ _ + _ + ∑ j ∈ Ico 0 (P.run u).r, _ + (∑ j ∈ Ico 0 (P.run u).r, _) * _ + _; simp only [show (P.run u).wit = wit u from rfl] at c; linarith) (add_le_add (add_le_add (add_le_add le_rfl g) e) le_rfl)
theorem extractor_pr (φ : M.Hs) : (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ
    = ∑ u, (whole hP h Φ u).pr (fun s => wit u s.1 s.2) (pj (M.hasI u) φ) := by
  simp only [extractor, Prog.pr, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases n : M.node u.1
  · simp only [fun tb ms => eq_false fun w : wit u tb ms => w.1 n, if_false, Prog.ex_zero]
  · rw [if_neg n]
end APar

namespace APar
open Classical
variable {M : Data} {P : APar M}
theorem Hyp.ev_V (hP : P.Hyp) (h : M.Hyp) (ω : Sup M) (φ : M.Hs) :
    ∑ u, ev ((P.run u).V ω) (pj (M.hasI u) φ) = ev ((P.rdP (labS ω)).pull (P.Q ω)) φ := by
  rw [Finset.sum_eq_single (M.child (labS ω)) (fun u _ ne => by rw [hP.Vc_eq, if_neg ne.symm, ev_zero]) (by simp),
    hP.Vc_eq, if_pos rfl, ← pull_sand _ (hP.Q_proj ω), ev_sandwich (pj_proj _).sym, ev_sandwich (pj_proj _).sym,
    ← Module.End.mul_apply, pj_mul_of fun b hb => (h.hasL_child hb).1]
theorem top_iff {t : M.Rec × M.Slot × M.Cont} {b : M.Bs} : M.hasL (.inr t) b ↔
    M.acc b ∧ (M.rc b.1 (M.dep b.1), M.sl b.1 (M.dep b.1), M.ct b.1 (M.dep b.1)) = t := by
  refine and_congr_right' ⟨fun ⟨j, hj, e⟩ => ?_, fun e => ⟨_, le_rfl, by rw [Data.lab, if_neg (lt_irrefl _), e]⟩⟩
  unfold Data.lab at e; split_ifs at e with l
  obtain rfl : j = M.dep b.1 := by omega
  exact Sum.inr.inj e
/-- Σ_u ⟨E↑_u⟩ = ⟨Π⟩ + Σ_λ ⟨E_λ⟩ over read labels. -/
theorem Hyp.cancel_up (hP : P.Hyp) (h : M.Hyp) (φ : M.Hs) :
    ∑ u, ∑ ω, ev ((P.run u).V ω) (pj (M.hasI u) φ) = ∑ l, ev (P.El l) φ + ‖pj M.acc φ‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp only [hP.ev_V h, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [El, Prog.ev_pull, ev_sum]
    refine (Prog.ex_sum univ (P.rdP (.inl l)) (fun Ω _ x => ev (P.Q (.inl (l, Ω))) x) φ).symm.trans ?_
    congr 1; funext _ x
    simp only [Q, apply_ite (ev · x), ev_zero, Finset.sum_ite_mem, univ_inter]
  · have e : ∀ x : (M.Rec × M.Slot × M.Cont) × M.Body, ev ((P.rdP (labS (.inr x))).pull (P.Q (.inr x))) φ
        = ‖pj (fun b => M.hasL (.inr x.1) b ∧ M.bd b.1 = x.2) φ‖ ^ 2 := fun x => by
      rw [Prog.ev_pull]
      refine (Prog.ex_one _ _ _ _).trans ?_
      rw [(hP.Q_proj _).ev_eq, Q, ← comp_apply, show P.rd (labS (.inr x)) = P.rd (.inr x.1) from rfl, hP.top, comp_apply, hP.rd_norm, ← Module.End.mul_apply,
        pj_mul_of' fun b hb => hb.1]
    have uq : ∀ (x x' : (M.Rec × M.Slot × M.Cont) × M.Body) b, (M.hasL (.inr x.1) b ∧ M.bd b.1 = x.2) →
        (M.hasL (.inr x'.1) b ∧ M.bd b.1 = x'.2) → x = x' := fun x x' b k k' =>
      Prod.ext ((top_iff.1 k.1).2.symm.trans (top_iff.1 k'.1).2) (k.2.symm.trans k'.2)
    simp only [e]
    rw [← (pj_orth uq).norm_sum, pj_sum _ fun x _ x' _ => uq x x', pj_congr (q := M.acc) fun b =>
      ⟨fun ⟨_, _, k⟩ => k.1.1, fun k => ⟨(_, _), mem_univ _, top_iff.2 ⟨k, rfl⟩, rfl⟩⟩]
theorem Hyp.cancel_own (hP : P.Hyp) (h : M.Hyp) (φ : M.Hs) : ∑ u, ev (P.Own u) (pj (M.hasI u) φ)
    = ∑ l, ev (P.El l) φ + ∑ l : M.RL, ev (P.FR l.1) (pj (M.hasL (.inl l)) φ) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_fiberwise univ M.owner]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Own, ev_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain rfl := (mem_filter.1 hl).2
  have e : pj (M.hasL (.inl l)) (pj (M.hasI (M.owner l)) φ) = pj (M.hasL (.inl l)) φ :=
    LinearMap.congr_fun (pj_mul_of fun b hb => (h.hasL_owner hb).1) φ
  rw [ev_add, El, ← pull_sand _ (hP.Y_proj l)]
  simp only [ev_sandwich (pj_proj (M.hasL (.inl l))).sym, e]

variable (P) in
/-- The test-site game, times r̄: Test after measuring the content, and Test without measuring it. -/
def nameT1 (φ : M.Hs) : ℝ := ∑ β : M.TS, ∑ R, ev (P.FT β) (pj (M.hasI (M.low β.1 0, β.2, R)) φ)
variable (P) in
def nameT2 (φ : M.Hs) : ℝ := ∑ β, ev (P.FT β) φ
variable (P) in
/-- The two games at read sites, times d: nothing, R, then R and R' measured. -/
def nameR0 (φ : M.Hs) : ℝ := ∑ β, ev (P.FR β) φ
variable (P) in
def nameR1 (φ : M.Hs) : ℝ := ∑ β : M.RS, ∑ R, ev (P.FR β) (pj (fun b => ∃ R', M.hasL (.inl (β, R, R')) b) φ)
variable (P) in
def nameR2 (φ : M.Hs) : ℝ := ∑ l : M.RL, ev (P.FR l.1) (pj (M.hasL (.inl l)) φ)
theorem Fu_sum (φ : M.Hs) : ∑ u, ∑ j ∈ range (M.rd u.1), ev (P.Fu u j) (pj (M.hasI u) φ) ≤ P.nameT1 φ := by
  have a : ∀ u : M.Item, ∑ j ∈ range (M.rd u.1), ev (P.Fu u j) (pj (M.hasI u) φ)
      ≤ ∑ z, if M.low z 0 = u.1 then ev (P.FT (z, u.2.1)) (pj (M.hasI u) φ) else 0 := fun u => by
    simp only [Fu, ev_sum, ev_sandwich (pj_proj (M.hasI u)).sym, (pj_proj (M.hasI u)).ap]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      ((sum_ite_le (range (M.rd u.1)) (M.low z 0 = u.1) (M.lvl z) ((P.FT_pos _).nonneg _)).trans (le_of_eq (by congr)))
    exact if_congr ⟨fun k => ⟨k.2, k.1.symm⟩, fun k => ⟨k.2.symm, k.1⟩⟩ rfl rfl
  refine (Finset.sum_le_sum fun u _ => a u).trans (le_of_eq ?_)
  rw [Finset.sum_comm, nameT1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (M.low z 0) (fun z' _ ne => by simp [ne.symm]) (by simp),
    Fintype.sum_prod_type]
  simp only [if_true]
/-- Leaf items weigh at most 1 and node items at most d. -/
theorem weight (h : M.Hyp) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (φ : M.Hs) :
    ∑ u : M.Item, (if M.node u.1 then a else b) * ‖pj (M.hasI u) φ‖ ^ 2 ≤ (M.d * a + b) * ‖φ‖ ^ 2 := by
  have n := pj_count (fun (u : M.Item) b => M.node u.1 ∧ M.hasI u b) (c := M.d) (fun b => by
    have : (univ.filter fun u : M.Item => M.node u.1 ∧ M.hasI u b) ⊆ (range M.d).image fun j => M.item b.1 (j + 1) :=
      fun u hu => by
        obtain ⟨nd, ac, j, hj, rfl⟩ := (mem_filter.1 hu).2
        cases j with
        | zero => exact absurd nd (h.ALeaf b ac)
        | succ j => exact mem_image.2 ⟨j, mem_range.2 (hj.trans (h.dep_le _)), rfl⟩
    have c := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_range] at c
    convert (Nat.cast_le (α := ℝ)).2 c) φ
  have z : ∀ (u : M.Item) b, (¬ M.node u.1 ∧ M.hasI u b) → u = M.item b.1 0 := by
    rintro u b ⟨nd, ac, j, hj, rfl⟩
    cases j with
    | zero => rfl
    | succ j => exact absurd (h.ANode b ac j hj) nd
  have l := (pj_orth fun u u' b k k' => (z u b k).trans (z u' b k').symm).sum_le univ φ
  refine le_trans (le_of_eq ?_) ((add_le_add (mul_le_mul_of_nonneg_left n ha) (mul_le_mul_of_nonneg_left l hb)).trans
    (le_of_eq (by ring)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases nd : M.node u.1 <;> simp [nd, pj_false fun _ => not_false]

/-- The cancelling sum, with every game left explicit. -/
theorem total (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (hΦ : Φ.Hyp P.ν) (φ : M.Hs) :
    ‖pj M.acc φ‖ ^ 2 - (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ ≤
      P.α * P.nameT1 φ + P.nameR2 φ + (M.d * (P.η + Φ.ζ') + Φ.ζ) * ‖φ‖ ^ 2
      + (M.d + 1) * (6 / 14.21 * ∑ a ∈ range M.r ×ˢ range Φ.Jmax, fillGame hP h Φ φ a.1 a.2 + colGame hP h Φ φ) := by
  have s := Finset.sum_le_sum fun u (_ : u ∈ univ) => item_bound hP h Φ hΦ u φ
  have w := weight h (add_nonneg hP.η0 hΦ.ζ0') hΦ.ζ0 φ
  have f := mul_le_mul_of_nonneg_left (Fu_sum (P := P) φ) hP.α_pos
  have d : (M.d + 1 : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s
  rw [hP.cancel_up h, hP.cancel_own h, ← extractor_pr, Finset.sum_comm (t := range M.r ×ˢ range Φ.Jmax)] at s
  simp only [fillGame, colGame, ← Finset.sum_div, nameR2]
  rw [← mul_div_assoc, ← add_div, mul_div_cancel₀ _ d]
  linarith
end APar

namespace APar
open Classical
variable {M : Data} (P : APar M)
variable {P}
/-- The hash terms: bounds on the advantages of the explicit games. -/
structure Games (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (φ : M.Hs) (lb Cdg Ctr Cnm Col : ℝ) : Prop where
  dg0 : 0 ≤ Cdg
  tr0 : 0 ≤ lb * Ctr
  nm0 : 0 ≤ Cnm
  nameT : P.nameT1 φ - P.nameT2 φ ≤ M.rb * Cnm
  nameR : P.nameR1 φ - P.nameR0 φ ≤ M.d * Cnm
  nameR' : P.nameR2 φ - P.nameR1 φ ≤ M.d * Cnm
  fill : ∀ i < M.r, ∀ j < Φ.Jmax, fillGame hP h Φ φ i j ≤ Cdg + if i = 0 then lb * Ctr else 0
  col : colGame hP h Φ φ ≤ Col

theorem Games.fills {hP : P.Hyp} {h : M.Hyp} {Φ : FP M} {φ : M.Hs} {lb Cdg Ctr Cnm Col : ℝ}
    (g : Games hP h Φ φ lb Cdg Ctr Cnm Col) :
    6 / 14.21 * ∑ a ∈ range M.r ×ˢ range Φ.Jmax, fillGame hP h Φ φ a.1 a.2 + colGame hP h Φ φ
      ≤ Φ.Jmax / 2 * (M.r * Cdg + lb * Ctr) + Col := by
  have c : ∑ a ∈ range M.r ×ˢ range Φ.Jmax, fillGame hP h Φ φ a.1 a.2 ≤ Φ.Jmax * (M.r * Cdg + lb * Ctr) := by
    rw [Finset.sum_product_right]
    refine (Finset.sum_le_card_nsmul _ _ (M.r * Cdg + lb * Ctr) fun j hj => ?_).trans (by rw [card_range, nsmul_eq_mul])
    refine (Finset.sum_le_sum fun i hi => g.fill i (mem_range.1 hi) j (mem_range.1 hj)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul, Finset.sum_ite_eq']
    split_ifs <;> linarith [g.tr0]
  have c0 : 0 ≤ Φ.Jmax * (M.r * Cdg + lb * Ctr) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) g.dg0) g.tr0)
  linarith [g.col]
/-- The main theorem for any filters and reads; B₁, B₂ bound Σ⟨F̃_β⟩ over test and read sites. -/
theorem main_reads (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (hΦ : Φ.Hyp P.ν) (φ : M.Hs) (hφ : ‖φ‖ ^ 2 = 1) {B₁ B₂ : ℝ}
    (k1 : P.nameT2 φ ≤ B₁) (k2 : P.nameR0 φ ≤ B₂) {lb Cdg Ctr Cnm Col : ℝ} (g : Games hP h Φ φ lb Cdg Ctr Cnm Col) :
    ‖pj M.acc φ‖ ^ 2 - (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ ≤
      P.α * B₁ + B₂ + Φ.ζ + M.d * (P.η + Φ.ζ')
        + (M.d + 1) * (Φ.Jmax / 2 * (M.r * Cdg + lb * Ctr) + Col + (3 + M.r * P.α) * Cnm) := by
  have t := total hP h Φ hΦ φ
  have a := mul_le_mul_of_nonneg_left (show P.nameT1 φ ≤ B₁ + M.rb * Cnm by linarith [g.nameT]) hP.α_pos
  have c2 := mul_le_mul_of_nonneg_left g.fills (show (0 : ℝ) ≤ M.d + 1 by positivity)
  have d0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) M.d) g.nm0
  rw [hφ] at t
  rw [Data.rb] at a
  linarith [g.nameR, g.nameR', g.nm0]
end APar

namespace APar
open Classical
variable {M : Data} (P : APar M)
/-- The test-site game: measure the test site, B is the content of the slot, then Test. -/
def nameG : Game M.Hs M.Hs M.Cont M.Dig :=
  diagG M.rb (fun (β : M.TS) b => M.acc b ∧ M.showT β b.1) (fun β => M.name (M.low β.1 0) β.2)
    (fun β R => M.hasI (M.low β.1 0, β.2, R)) P.FT
/-- The two games at read sites: B is R; then R is measured and B is R'. -/
def nameG1 : Game M.Hs M.Hs M.Cont M.Dig :=
  diagG M.d (fun (β : M.RS) b => M.acc b ∧ M.showR β b.1) (fun β => M.name (M.low β.1 0) β.2.1)
    (fun β R b => ∃ R', M.hasL (.inl (β, R, R')) b) P.FR
def nameG2 : Game M.Hs M.Hs M.Cont M.Dig :=
  diagG M.d (fun (x : M.RS × M.Cont) b => ∃ R', M.hasL (.inl (x.1, x.2, R')) b)
    (fun x => M.name (M.pt (M.ent x.2 x.1.2.2.1) 0) x.1.2.2.2) (fun x R' => M.hasL (.inl (x.1, x.2, R'))) fun x => P.FR x.1
variable {P}
theorem rb_nonneg : 0 ≤ M.rb := by rw [Data.rb]; positivity
theorem card_img {ι : Type} [Fintype ι] {p : ι → Prop} {n : ℕ} (g : ℕ → ι) (h : ∀ i, p i → ∃ j < n, g j = i) :
    ((univ.filter p).card : ℝ) ≤ n := by
  have : univ.filter p ⊆ (range n).image g := fun i hi => by
    obtain ⟨j, hj, e⟩ := h i (mem_filter.1 hi).2
    exact mem_image.2 ⟨j, mem_range.2 hj, e⟩
  have c := (Finset.card_le_card this).trans Finset.card_image_le
  rw [card_range] at c; exact_mod_cast c
theorem cntT (h : M.Hyp) (b : M.Bs) :
    ((@Finset.filter _ (fun β : M.TS => M.acc b ∧ M.showT β b.1) (fun _ => propDecidable _) univ).card : ℝ) ≤ M.rb :=
  le_trans (Nat.cast_le.2 (Finset.card_le_card fun β a => by
    simp only [mem_filter, mem_univ, true_and] at a ⊢; exact a.2)) (h.showT_card b.1)
theorem cnt1 (h : M.Hyp) (b : M.Bs) :
    ((@Finset.filter _ (fun β : M.RS => M.acc b ∧ M.showR β b.1) (fun _ => propDecidable _) univ).card : ℝ) ≤ M.d :=
  card_img (M.rs b.1) fun _ ⟨_, j, hj, e⟩ => ⟨j, hj.trans_le (h.dep_le _), e⟩
theorem cnt2 (h : M.Hyp) (b : M.Bs) : ((@Finset.filter _
    (fun x : M.RS × M.Cont => ∃ R', M.hasL (.inl (x.1, x.2, R')) b) (fun _ => propDecidable _) univ).card : ℝ) ≤ M.d :=
  card_img (fun j => (M.rs b.1 j, M.ct b.1 (j + 1))) fun x ⟨_, k⟩ => by
    obtain ⟨_, j, hj, e⟩ := Data.hasL_inl.1 k
    exact ⟨j, hj.trans_le (h.dep_le _), Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e)⟩
theorem first_uniq (h : M.Hyp) {u u' : M.Item} {b : M.Bs} (a : M.hasI u b) (a' : M.hasI u' b) (e : u.1 = u'.1) :
    u = u' := by
  obtain ⟨ac, j, hj, rfl⟩ := a
  obtain ⟨_, j', hj', rfl⟩ := a'
  rw [h.ADistinct b ac j hj j' hj' e]
theorem site_uniq (h : M.Hyp) {β : M.RS} {x x' : M.Cont × M.Cont} {b : M.Bs} (a : M.hasL (.inl (β, x)) b)
    (a' : M.hasL (.inl (β, x')) b) : x = x' :=
  congrArg (·.2) (h.owner_uniq a a' (first_uniq h (h.hasL_owner a).1 (h.hasL_owner a').1 rfl))
theorem Hyp.FT_le (hP : P.Hyp) (h : M.Hyp) (β : M.TS) : P.FT β ≼ 1 := fun x =>
  (hP.FT1 _ _).trans
    (ev_one x).ge
theorem Hyp.FR_le (hP : P.Hyp) (h : M.Hyp) (β : M.RS) : P.FR β ≼ 1 := fun x =>
  (hP.FR1 _ _).trans
    (ev_one x).ge
theorem nameG_valid (hP : P.Hyp) (h : M.Hyp) : P.nameG.Valid M.hnm :=
  diagG_valid rb_nonneg (cntT h) (fun β R R' b a a' => congrArg (·.2.2) (first_uniq h a a' rfl)) (by
    rintro β b ⟨ac, j, hj, i, hi, rfl⟩
    have k : M.hasI (M.low (M.pt (M.rc b.1 j) i) 0, M.sl b.1 j, M.ct b.1 j) b :=
      ⟨ac, j, hj, by rw [h.low_pt _ _ 0 (Nat.zero_le _) hi]; rfl⟩
    exact ⟨_, h.name_valid k, k⟩) (fun β => P.FT_pos _) (hP.FT_le h)
theorem nameG1_valid (hP : P.Hyp) (h : M.Hyp) : P.nameG1.Valid M.hnm :=
  diagG_valid (Nat.cast_nonneg _) (cnt1 h) (fun β R R' b ⟨_, a⟩ ⟨_, a'⟩ => congrArg (·.1) (site_uniq h a a')) (by
    rintro β b ⟨ac, j, hj, rfl⟩
    have k : M.hasL (.inl (M.rl b.1 j)) b := Data.hasL_inl.2 ⟨ac, j, hj, rfl⟩
    exact ⟨_, h.name_valid (h.hasL_owner k).1, _, k⟩) (fun β => P.FR_pos _) (hP.FR_le h)
theorem nameG2_valid (hP : P.Hyp) (h : M.Hyp) : P.nameG2.Valid M.hnm :=
  diagG_valid (Nat.cast_nonneg _) (cnt2 h) (fun β R R' b a a' => congrArg (·.2) (site_uniq h a a'))
    (fun x b ⟨R', k⟩ => ⟨R', h.name_valid (h.hasL_child k).1, k⟩) (fun β => P.FR_pos _) fun x => hP.FR_le h x.1
theorem nameG_le (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : P.nameG.adv φ ≤ C) : P.nameT1 φ - P.nameT2 φ ≤ M.rb * C := by
  have := diagG_le rb_nonneg (cntT h) φ a
  simpa only [nameT1, nameT2, P.FT_Pi] using this
theorem nameG1_le (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : P.nameG1.adv φ ≤ C) : P.nameR1 φ - P.nameR0 φ ≤ M.d * C := by
  have := diagG_le (Nat.cast_nonneg _) (cnt1 h) φ a
  simpa only [nameR1, nameR0, P.FR_Pi] using this
theorem nameG2_le (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : P.nameG2.adv φ ≤ C) : P.nameR2 φ - P.nameR1 φ ≤ M.d * C := by
  have := diagG_le (Nat.cast_nonneg _) (cnt2 h) φ a
  have e : ∀ (β : M.RS) R R', pj (fun b => ∃ R', M.hasL (.inl (β, R, R')) b) (pj (M.hasL (.inl (β, R, R'))) φ)
      = pj (M.hasL (.inl (β, R, R'))) φ := fun β R R' => LinearMap.congr_fun (pj_mul_of' fun b hb => ⟨R', hb⟩) φ
  simp only [e] at this
  simpa only [nameR1, nameR2, Fintype.sum_prod_type] using this
end APar

namespace APar
open Classical
variable {M : Data} [Fintype M.Msg] {P : APar M} (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (t : Tree M)
set_option synthInstance.maxSize 1024
theorem child_fst (l : M.Lab) : (M.child l).1 = M.pt (M.recL l) 0 := by cases l <;> rfl
theorem mem_opens {i : ℕ} {ω : Sup M} {p : M.Pos} (k : some p ∈ opens i ω) : i = 0 ∧ p ∈ M.pos (M.recL (labS ω)) := by
  unfold opens at k; split_ifs at k with c
  · exact ⟨c, by simpa using k⟩
  · simp at k
theorem isChains (ht : t.Hyp) (u : M.Item) {i : ℕ} (hi : i < M.rd u.1) (tb : ℕ → Tb M) (ms : ℕ → Ms M) :
    (supply hP h u i tb ms).IsChains (t.chains u.1 (cur u ms i)) t.hash (if i = 0 then t.lb + 1 else 1) := by
  have f : ∀ ω ∈ (supply hP h u i tb ms).s, M.pt (M.recL (labS ω)) 0 = u.1 ∧ M.Check (M.recL (labS ω)) (bodyS ω) ∧
      M.pt (M.recL (labS ω)) i = cur u ms i := fun ω a => by
    have c : (P.run u).cut i ms ω := (mem_filter.1 a).2
    exact ⟨by rw [← child_fst, c.1], c.2⟩
  refine ⟨fun p hp => ?_, fun ω a p o l hl => ?_, fun ω a ω' a' p o o' e => ?_⟩
  · cases p with
    | none => show 1 ≤ _; split_ifs <;> omega
    | some p =>
      have c : i = 0 := by
        by_contra c; simp [supply, places, c] at hp
      rw [if_pos c]; exact Nat.succ_le_succ (ht.len_le _ _)
  · obtain ⟨e0, ck, ei⟩ := f ω a
    have d := ht.dg _ _ ck i (by rwa [e0])
    rw [ei] at d
    cases p with
    | none =>
      obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
      exact (congrArg M.hdg (ht.lk0 _)).trans d
    | some p =>
      obtain ⟨rfl, o2⟩ := mem_opens o
      cases l with
      | zero => exact (congrArg M.hdg ((ht.lk0 _).trans (ht.head _ _ ck p o2))).trans d
      | succ l =>
        have := ht.tr _ _ ck p o2 l (by rw [e0]; exact Nat.lt_of_succ_lt_succ hl)
        rw [e0] at this; exact this
  · cases p with
    | none => exact ht.inj_msg _ _ _ ((ht.lk0 _).symm.trans ((e 0 Nat.one_pos).trans (ht.lk0 _)))
    | some p =>
      obtain ⟨rfl, o2⟩ := mem_opens o
      exact ht.inj_col _ _ _ _ (f ω a).2.1 (f ω' a').2.1 ((f ω a).1.trans (f ω' a').1.symm) p o2 (mem_opens o').2
        fun l hl => e l (Nat.lt_succ_of_le ((f ω a).1 ▸ hl))
/-- The experiment: the state is Π_u φ/√(d+1). -/
def exper (M : Data) : Prog M.Hs M.Hs M.Item := pick (M.d + 1) M.hasI
/-- The game for round i, epoch j and link l: the experiment, i rounds of the run, then the game of Fill. -/
def fillG (i j l : ℕ) : Game M.Hs (Reg (Tb M) P.F1) M.Msg M.Dig :=
  (exper M).bind fun u => if i < M.rd u.1 ∧ j < Φ.J u i then
    ((P.run u).prog (fill hP h Φ u) i 0 (fun _ _ => none) (ms0 h u)).bind fun s =>
      (supply hP h u i s.1 s.2).FGame (t.chains u.1 (cur u s.2 i)) ((P.run u).H i s.1) P.ν (Φ.acc u i) (FP.N M i)
        (Φ.N' i) (Φ.J u i) (Φ.n u i) (Φ.C u i) j l
  else Prog.stop
/-- The collision finder: the experiment, the whole run, then ι and a measurement of the supply. -/
def finder : Prog M.Hs P.F1 ((ℕ → Tb M) × Sup M) :=
  (exper M).bind fun u => (whole hP h Φ u).bind fun s => Prog.meas (fun ω => (s.1, ω)) fun ω => P.V ω ∘ₗ P.J u
/-- Link l of an entry and link l of the measured body are a collision of g. -/
def coll (g : M.Msg → M.Dig) (l : ℕ) (o : (ℕ → Tb M) × Sup M) : Prop :=
  ∃ i < M.r, ∃ p v, o.1 i p = some v ∧ t.lk v l ≠ t.lk (M.val i (bodyS o.2) p) l ∧
    g (t.lk v l) = g (t.lk (M.val i (bodyS o.2) p) l)

include h in
theorem exper_wt (x : M.Hs) : (exper M).wt x ≤ ‖x‖ ^ 2 := pick_wt (by positivity) (fun b => by
  exact_mod_cast card_img (p := fun u => M.hasI u b) (n := M.d + 1) (M.item b.1) fun u ⟨_, j, hj, e⟩ =>
    ⟨j, Nat.lt_succ_of_le (hj.trans (h.dep_le _)), e⟩) x
theorem exper_ex (f : M.Item → M.Hs → ℝ) (hf : ∀ u (c : ℝ) x, f u ((c : ℂ) • x) = c ^ 2 * f u x) (φ : M.Hs) :
    (exper M).ex f φ = (∑ u, f u (pj (M.hasI u) φ)) / (M.d + 1) := by
  simp only [exper, pick, Prog.ex_meas, LinearMap.smul_apply, hf,
    inv_sqrt_sq' (show (0 : ℝ) ≤ M.d + 1 by positivity), ← Finset.mul_sum, div_eq_inv_mul]
variable {Φ t} (hΦ : Φ.Hyp P.ν) (ht : t.Hyp)
include hΦ in
theorem upto_wt (u : M.Item) (i : ℕ) (x : M.Hs) :
    ((P.run u).prog (fill hP h Φ u) i 0 (fun _ _ => none) (ms0 h u)).wt x ≤ ‖x‖ ^ 2 :=
  Run.prog_wt (hP.run_ok h u) (fun i tb ms => (fill_spec hP h Φ hΦ u i tb ms).wt_le) _ _ _ _ x
include hΦ in
theorem finder_wt (x : M.Hs) : (finder hP h Φ).wt x ≤ ‖x‖ ^ 2 := by
  simp only [finder, Prog.wt, Prog.ex_bind, Prog.ex_meas, comp_apply]
  exact le_trans (Prog.ex_mono _ _ fun u => le_trans (Prog.ex_mono _ _ fun a =>
    (hP.V_orth.sum_le _ _).trans (hP.J_con h _ _)) (upto_wt hP h hΦ _ _ _)) (exper_wt h x)
include hΦ in
/-- The extractor is a program that runs only on Π. -/
theorem extractor_wt (x : M.Hs) : (extractor hP h Φ).wt x ≤ ‖pj M.acc x‖ ^ 2 := by
  simp only [extractor, Prog.wt, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply]
  refine le_trans (Finset.sum_le_sum fun u _ => (upto_wt hP h hΦ u _ _).trans (le_of_eq ?_))
    ((weight h le_rfl one_pos.le (pj M.acc x)).trans (by simp))
  split_ifs
  · simp
  · rw [one_mul, ← Module.End.mul_apply, pj_mul_of fun b hb => hb.1]
include hΦ ht
theorem fillG_valid (i j l : ℕ) : (fillG hP h Φ t i j l).Valid (t.hash l) :=
  Game.Valid.after _ (exper_wt h) fun u => by
    split_ifs with c
    · exact Game.Valid.after _ (upto_wt hP h hΦ u i) fun s => Supply.FGame_valid (isChains hP h t ht u c.1 _ _)
        ((hP.run_ok h u).H_pos i _) (hP.H_le h i _) (hΦ.par u i) j l
    · exact Game.valid_stop _
theorem fillGame_eq (φ : M.Hs) (i j : ℕ) : fillGame hP h Φ φ i j
    = ∑ l ∈ range (if i = 0 then t.lb + 1 else 1), (fillG hP h Φ t i j l).diff φ := by
  simp only [fillG, Game.diff_after, ← Prog.ex_sum]
  rw [exper_ex _ fun u c x => by simp only [Game.diff_smul, Finset.mul_sum], fillGame]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases c : i < M.rd u.1
  · rw [Run.advT_at (i := i) (fun j' ne _ _ _ => if_neg fun k => ne k.1) i _ _ _ _ _ (Nat.zero_add i) c]
    by_cases c' : j < Φ.J u i
    · simp only [c, c', and_self, if_true, Game.diff_after, ← Prog.ex_sum, gap,
        Supply.Gap_eq (isChains hP h t ht u c _ _) (hΦ.par u i)]
    · simp only [c', and_false, if_false, Game.diff_stop, Prog.ex_zero, Finset.sum_const_zero]
  · rw [Run.advT_zero (i := i) (fun j' ne _ _ _ => if_neg fun k => ne k.1) _ _ _ _ _ (by omega)]
    simp only [c, false_and, if_false, Game.diff_stop, Finset.sum_const_zero]
theorem colGame_le (φ : M.Hs) : colGame hP h Φ φ ≤ (finder hP h Φ).pr (coll t M.hdg 0) φ
    + (finder hP h Φ).pr (fun o => ∃ l < t.lb, coll t t.htr (l + 1) o) φ := by
  simp only [finder, Prog.pr, Prog.ex_bind, Prog.ex_meas, ← Prog.ex_plus, comp_apply]
  rw [exper_ex _ fun u c x => by
    simp only [Prog.ex, map_smul, nsmul, Finset.mul_sum, mul_add, mul_ite, mul_zero], colGame]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => Prog.ex_mono _ _ fun a => ?_) (by positivity)
  by_cases y0 : (whole hP h Φ u).K a (pj (M.hasI u) φ) = 0
  · simp [y0]
  have o := hP.run_ok h u
  obtain ⟨mem, q⟩ := Run.prog_inv o (fill_spec hP h Φ hΦ u) (fun k tb ms => ∀ p v, tb p = some v →
      ∃ ω, (P.run u).cut k ms ω ∧ p ∈ opens k ω ∧ M.val k (bodyS ω) p = v)
    (fun k i tb ms m ki a p v e => by simpa only [run, cur_update ms i m k ki] using a p v e)
    (fun i tb ms a x ne p v e => by
      obtain ⟨ω, k, k'⟩ := (supply hP h u i tb ms).Fill_ent (o.H_pos i tb) (hP.H_le h i tb) (hΦ.par u i) a x ne p v e
      exact ⟨ω, (mem_filter.1 k).2, k'⟩)
    (M.rd u.1) 0 (fun _ _ => none) (ms0 h u) (Nat.zero_add _) (pj (M.hasI u) φ)
    ⟨(pj_proj _).ap φ, fun k hk => absurd hk (Nat.not_lt_zero k)⟩ (fun k hk => absurd hk (Nat.not_lt_zero k)) a y0
  change (whole hP h Φ u).K a (pj (M.hasI u) φ) ∈ (P.run u).𝒦 _ ((whole hP h Φ u).out a).2 at mem
  change ∀ k < M.rd u.1, ∀ p v, ((whole hP h Φ u).out a).1 k p = some v →
      ∃ ω, (P.run u).cut k ((whole hP h Φ u).out a).2 ω ∧ p ∈ opens k ω ∧ M.val k (bodyS ω) p = v at q
  generalize (whole hP h Φ u).K a (pj (M.hasI u) φ) = y at *
  generalize (whole hP h Φ u).out a = s at *
  rw [Run.Vne, ev_sum, Run.cov, Finset.filter_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have e : ev ((P.run u).V ω) y = ‖P.V ω (P.J u y)‖ ^ 2 := (ev_conj _ _ _).trans ((hP.V_orth.proj ω).ev_eq _)
  have n := sq_nonneg ‖P.V ω (P.J u y)‖
  by_cases z : (P.run u).V ω y = 0
  · rw [← e, ev, z]; simp
  split_ifs with c c1 c2 c2 <;> try linarith
  exfalso
  refine c.2 fun k hk p op => ?_
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (c.1 k hk p op)
  obtain ⟨ω', cut', op', rfl⟩ := q k hk p v hv
  have cut : (P.run u).cut k s.2 ω := by
    by_contra n; exact z (o.cut0 k hk s.2 y ⟨mem.1, fun j hj => mem.2 j (hj.trans hk)⟩ ω n)
  have ms : ∀ ω, (P.run u).cut k s.2 ω → ω ∈ (supply hP h u k (fun _ _ => some M.dflt) s.2).s := fun ω c =>
    mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun _ _ _ _ => Option.some_ne_none _⟩, c⟩
  by_contra ne
  have ic := isChains hP h t ht u hk (fun _ _ => some M.dflt) s.2
  obtain ⟨l, hl, d1, d2⟩ := ic.collide (ms ω' cut') (ms ω cut) op' op fun e => ne (hv.trans (congrArg some e))
  have hl' := hl.trans_le (ic.len p ((supply hP h u k (fun _ _ => some M.dflt) s.2).sub ω op))
  have kr : k < M.r := hk.trans_le (h.rd_le _)
  cases l with
  | zero => exact c1 ⟨k, kr, p, _, hv, d1, d2⟩
  | succ l => exact c2 ⟨l, by split_ifs at hl' <;> omega, k, kr, p, _, hv, d1, d2⟩
omit hΦ ht

variable (Φ t) in
/-- Cdg, Ctr, Cnm, Xdg and Xtr bound the advantages of the explicit programs on the final state φ. -/
structure AdvFinal (φ : M.Hs) (Cdg Ctr Cnm Xdg Xtr : ℝ) : Prop where
  dg0 : 0 ≤ Cdg
  tr0 : 0 ≤ Ctr
  dg : ∀ i < M.r, ∀ j < Φ.Jmax, (fillG hP h Φ t i j 0).adv φ ≤ Cdg
  tr : ∀ j < Φ.Jmax, ∀ l < t.lb, (fillG hP h Φ t 0 j (l + 1)).adv φ ≤ Ctr
  nm : P.nameG.adv φ ≤ Cnm
  nm1 : P.nameG1.adv φ ≤ Cnm
  nm2 : P.nameG2.adv φ ≤ Cnm
  cdg : (finder hP h Φ).pr (coll t M.hdg 0) φ ≤ Xdg
  ctr : (finder hP h Φ).pr (fun o => ∃ l < t.lb, coll t t.htr (l + 1) o) φ ≤ Xtr
include hΦ ht in
theorem AdvFinal.games {φ : M.Hs} {Cdg Ctr Cnm Xdg Xtr : ℝ} (a : AdvFinal hP h Φ t φ Cdg Ctr Cnm Xdg Xtr) :
    Games hP h Φ φ t.lb Cdg Ctr Cnm (Xdg + Xtr) where
  dg0 := a.dg0
  tr0 := mul_nonneg (Nat.cast_nonneg _) a.tr0
  nm0 := (abs_nonneg _).trans a.nm
  nameT := nameG_le h a.nm
  nameR := nameG1_le h a.nm1
  nameR' := nameG2_le h a.nm2
  col := (colGame_le hP h hΦ ht φ).trans (add_le_add a.cdg a.ctr)
  fill i hi j hj := by
    have d := (le_abs_self _).trans (a.dg i hi j hj)
    rw [fillGame_eq hP h hΦ ht]
    split_ifs with c
    · subst c
      rw [Finset.sum_range_succ', add_comm]
      refine add_le_add d ((Finset.sum_le_card_nsmul _ _ Ctr fun l hl =>
        (le_abs_self _).trans (a.tr j hj l (mem_range.1 hl))).trans (by rw [card_range, nsmul_eq_mul]))
    · simpa using d
end APar

end QuantumRewinding
