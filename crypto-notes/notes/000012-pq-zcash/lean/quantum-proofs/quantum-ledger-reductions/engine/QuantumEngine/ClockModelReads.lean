import QuantumEngine.ClockDetector
import QuantumEngine.RunToHashGames
/-! The clock as filters and reads of the model. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

open Classical LayerBudget
variable {σ : Sig}
theorem dens_ctrl {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
    (z : Pt) {S : Finset Val} (hS : S.Nonempty) (D : (Pt → Val) → Finset Val)
    (own : ∀ g v, D (Function.update g z v) = D g) {ε : ℝ} (e0 : 0 ≤ ε) (h : ∀ g, ((S ∩ D g).card : ℝ) ≤ ε * S.card) :
    ∀ x : Sp A Pt Val, ‖cell z (avg S) (pj (fun b => b.2 z ∈ D b.2) x)‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
  refine swap_bound (pj_proj _) (avg_proj z hS) e0 fun x => ?_
  refine (pj_le_sumS univ (fun (s : Finset Val) (b : Bas A Pt Val) => b.2 z ∈ s ∧ D b.2 = s) _
    fun b k => ⟨_, mem_univ _, k, rfl⟩).trans (le_trans (Finset.sum_le_sum fun s _ => ?_) ((Finset.mul_sum _ _ _).ge.trans
      (mul_le_mul_of_nonneg_left ((pj_orth (p := fun s (b : Bas A Pt Val) => D b.2 = s)
        fun _ _ _ a b => a.symm.trans b).sum_le univ x) e0)))
  rw [← pj_mul, Module.End.mul_apply, ← Module.End.mul_apply _ (cell z _),
    pj_cell_comm (fun b => D b.2 = s) z _ fun a g v => by rw [own], Module.End.mul_apply]
  by_cases c : ∃ g, D g = s
  · obtain ⟨g, rfl⟩ := c
    exact dens_bound z hS _ (h g) _
  · rw [pj_false (p := fun b : Bas A Pt Val => D b.2 = s) fun b k => c ⟨_, k⟩]; simp

/-- A line over the run, a character, τ and Test, τ_β for each type and round, and whether words are read. -/
structure Clk (M : Data σ) (Q : ℕ) where
  sg : Seg Q
  ψ : AddChar σ.K ℂ
  (τ μ x : ℝ)
  n : ℕ
  τβ : M.Lab → ℕ → ℝ
  o : Prop
namespace Clk
variable {M : Data σ} {𝒜 : Lay σ.A σ.Pt σ.Val} {d : ℕ} (S : Clk M 𝒜.q) (L : Flags 𝒜 d) {R g : ℝ} (hR : Wts R g)
/-- c_ϰ. -/
def ca : ℝ := ((1 + S.x) / (1 - S.x)) ^ 2
def ops : Ops M where
  FT z Z := cft L S.sg hR (M.site z Z) z (M.ok Z (M.lvl z)) S.τ (S.τβ Z (M.lvl z)) S.μ S.n
  E u := if S.o then cE L S.sg hR S.ψ (fun b => M.sym u.2.2 (M.msg u.1 b 1)) (M.has u) u.1 (M.valid u) S.τ
    (S.τβ u.2.2 (M.lvl u.1)) S.μ S.n else 0
  a Z i := 1 + M.eps Z i / S.τβ Z i
  c Z i := 1 + M.eps Z i / S.τβ Z i + if i = 0 then (if S.o then 1 else 0) else 0
  x := if S.o then 1 else 0
  η := if S.o then 1 - S.ca⁻¹ + 5 / (Fintype.card σ.K - 1) + 3 * √(4.05 * S.τ * (S.sg.n + 1) ^ 2) else 0
/-- At most k layers of a vertex can be quantum; the weights hold; θ bounds c_β τ_β 2^(−b). -/
structure Hyp (k : ℕ) (θ : ℝ) (cm : ℕ → ℝ) : Prop where
  seg : Marks L S.sg k
  τ0 : 0 < S.τ
  τβ0 : ∀ Z i, 0 < S.τβ Z i
  test : TestA S.τ S.μ S.x S.n
  Wt : ∀ Z i, 200 * S.τ * (S.sg.n + 1) * (√R + k * g) ≤ LamG d R g * S.τβ Z i
  ε0 : ∀ Z i, 0 ≤ M.eps Z i
  θ0 : 0 ≤ θ
  θ : ∀ Z i, (S.ops L hR).c Z i * S.τβ Z i * dens (M.ok Z) i ≤ θ
  cm0 : ∀ i, 0 < cm i
  cm : ∀ Z i, (S.ops L hR).c Z i ≤ cm i
  read : S.o → S.ψ ≠ 1 ∧ 4 ≤ Fintype.card σ.K ∧ (∀ Z a a' x, (a, x) ∈ M.ok Z 0 → (a', x) ∈ M.ok Z 0) ∧ M.SY ∧
    4.05 * S.τ * (S.sg.n + 1) ^ 2 ≤ 1
  none : ¬ S.o → ∀ u, M.valid u = ∅
/-- Peek: pick one of n forms, measure u, apply ι, draw a mark by its weight, test its flag and measure the Q_Ω. -/
def peek (n : ℕ) : Prog σ.Hs (Reg (Nz σ.K × Unit) σ.Hs) (M.U × (Fin σ.k → σ.K)) :=
  (pick n M.occ).bind fun u => Prog.meas (fun y : Mx 𝒜.q × (Fin σ.k → σ.K) => (u, y.2)) fun y =>
    ((√((S.sg.line d hR).w y.1) : ℝ) : ℂ) • (Qop (Frames.one (uA 𝒜 (mT y.1))) S.ψ u.1 y.2 ∘ₗ (blk fun _ => mN L u.1 y.1)
      ∘ₗ iota0 S.ψ (fun b => M.sym u.2.2 (M.msg u.1 b 1)) (M.has u))
variable {S L hR} {k : ℕ} {θ : ℝ} {cm : ℕ → ℝ} (s : S.Hyp L hR k θ cm) {r n t lb : ℕ} (h : M.Hyp r n t lb)
include s
theorem Hyp.ca1 : 1 ≤ S.ca := by
  have := s.test.small
  have := pow_pos s.test.pos S.n
  exact one_le_pow₀ ((one_le_div (sub_pos.2 s.test.x1)).2 (by linarith))
theorem Hyp.sy (u : M.U) (v : M.valid u ≠ ∅) : M.SY := (s.read (by by_contra c; exact v (s.none c u))).2.2.2.1
theorem Hyp.Epos (u : M.U) : Pos ((S.ops L hR).E u) := by
  simp only [ops]; split_ifs with c
  exacts [cE_pos L S.sg hR _ _ _ _ (s.read c).1 s.seg s.τ0 (s.τβ0 _ _) (s.Wt _ _) s.test, Pos.zero]
include h
theorem Hyp.bounds (z : σ.Pt) (Z : M.Lab) (y : σ.Hs) :
    ev (cfilt L S.sg hR (M.site z Z) z (M.ok Z (M.lvl z)) S.τ (S.τβ Z (M.lvl z))) y ≤ ev ((S.ops L hR).FT z Z) y ∧
    ev ((S.ops L hR).FT z Z) y ≤ S.ca * ev (cfilt L S.sg hR (M.site z Z) z (M.ok Z (M.lvl z)) S.τ (S.τβ Z (M.lvl z))) y ∧
    ev ((S.ops L hR).FT z Z) y ≤ ‖pj (M.site z Z) y‖ ^ 2 :=
  cft_ok L S.sg hR s.seg s.τ0 (s.τβ0 _ _) (s.Wt _ _) _ z (h.ok_ne _ _) s.test y
theorem Hyp.ok : (S.ops L hR).Ok cm where
  pos z Z := (S.sg.line d hR).ft_pos
  le z Z y := ((s.bounds h z Z y).2.2.trans ((pj_proj _).le y)).trans_eq (ev_one y).symm
  F2 z Z D own d y := by
    have := bad_event_bound L S.sg hR (M.site z Z) z (M.ok Z (M.lvl z)) (fun g => g z ∈ D g) (s.ε0 Z (M.lvl z)) s.τ0
      (s.τβ0 Z (M.lvl z)) (dens_ctrl z (h.ok_ne Z _) D own (s.ε0 _ _) d) y
    rw [pj_mul, (pj_proj _).ev_eq, ev_smul] at this
    exact this.trans (mul_le_mul_of_nonneg_left (s.bounds h z Z y).1
      (add_nonneg one_pos.le (div_nonneg (s.ε0 _ _) (s.τβ0 _ _).le)))
  Epos := s.Epos
  Ele u y := by
    simp only [ops]; split_ifs with c
    · rw [one_mul]; exact (cE_le L S.sg hR _ _ _ _ _ _ _ _ y).trans ((pj_proj _).le y)
    · simp
  Ecomm u := by
    have e : pj (M.has u) * (S.ops L hR).E u * pj (M.has u) = (S.ops L hR).E u :=
      sandwich_of_ev (s.Epos u) (pj_proj _) fun y => by
        simp only [ops]; split_ifs
        exacts [cE_pj L S.sg hR _ _ _ _ _ _ _ _ y, by simp]
    show _ = _
    rw [← e, ← mul_assoc, ← mul_assoc, (pj_proj _).idem, mul_assoc _ (pj _) (pj _), (pj_proj _).idem]
  Ezero u y v := by
    simp only [ops]; split_ifs with c
    · rw [v, cE_empty L S.sg hR _ _ _ (s.read c).1 s.seg s.τ0 (s.τβ0 _ _) (s.Wt _ _) s.test, ev_zero]
    · simp
  read u Ω v y0 y hy := by
    have c : S.o := by
      by_contra c; rw [s.none c u] at v; exact Finset.notMem_empty _ v
    by_cases y0' : y = 0
    · simp [y0']
    obtain ⟨b, -, hb⟩ := pj_support (p := M.has u) (x := y) (by rwa [hy])
    have l : M.lvl u.1 = 0 := by rw [← h.pt0 _ _ _ hb.1]; exact (h.shown _ _ _ hb.1 0 (h.rd_pos _)).2.2
    have k := detector_bound L S.sg hR (fun b => M.sym u.2.2 (M.msg u.1 b 1)) u.1 (s.read c).1 s.seg s.τ0 (s.τβ0 u.2.2 (M.lvl u.1))
      (s.Wt _ _) s.test (s.read c).2.1 (s.read c).2.2.2.2
      (p := M.has u) (p' := M.site u.1 u.2.2) (fun b k => h.pt0 _ _ _ k.1 ▸ h.site_pt k.1 (h.rd_pos _))
      (fun g => y0 (g u.1).2) (fun g a => by simp) (h.ok_ne u.2.2 (M.lvl u.1)) (by rw [l]; exact (s.read c).2.2.1 _) v y
    rw [((pj_proj _).mul (pj_proj _) (pj_comm _ _)).ev_eq, Module.End.mul_apply, ev_add, ev_add, ev_smul, ev_smul,
      ev_sandwich (pj_proj (M.has u)).sym, (pj_proj _).ev_eq, hy] at k
    have a := (s.bounds h u.1 u.2.2 y).1
    have e := mul_le_of_le_one_left ((s.Epos u).nonneg y) (inv_le_one_of_one_le₀ s.ca1)
    simp only [ops, if_pos c, one_mul, ca] at a e ⊢
    linarith
  a0 Z i := add_nonneg one_pos.le (div_nonneg (s.ε0 _ _) (s.τβ0 _ _).le)
  x0 := by simp only [ops]; split_ifs <;> norm_num
  η0 := by
    simp only [ops]; split_ifs with c
    · exact add_nonneg (add_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ s.ca1)) (div_nonneg (by norm_num) kappa_pos.le))
        (by positivity)
    · exact le_rfl
  ac Z i := le_rfl
  cm0 := s.cm0
  cm := s.cm
theorem Hyp.peek_wt (c : S.o) (x : σ.Hs) : (S.peek L hR n).wt x ≤ ‖x‖ ^ 2 := by
  refine le_trans ?_ (pick_wt (Nat.cast_nonneg n) (p := M.occ) (fun b => by convert Ops.occ_count h b) x)
  simp only [peek, Prog.wt, Prog.ex_bind, Prog.ex_meas, comp_apply, LinearMap.smul_apply, nsmul,
    fun x => Real.sq_sqrt ((S.sg.line d hR).pos x).le, Fintype.sum_prod_type (α₁ := Mx 𝒜.q), ← Finset.mul_sum]
  refine Prog.ex_mono _ _ fun u => (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
    ((Qop_orth (At_diag _) (s.read c).1 _).sum_le _ _) ((S.sg.line d hR).pos m).le).trans
    (le_trans ?_ ((iota0_norm (ψ := S.ψ) (fun b => M.sym u.2.2 (M.msg u.1 b 1)) (M.has u) _).trans_le ((pj_proj _).le _)))
  simp only [reg_norm (ι := Nz σ.K × Unit), Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun γ _ => load L S.sg hR _ _
/-- e_Θ ≤ n Pr[Peek meets a hit]/τ₁ if all valid words of labels in Θ are hits. -/
theorem Hyp.eT_le (c : S.o) (n0 : 0 < n) {τ1 : ℝ} (t0 : 0 < τ1) (t1 : ∀ Z, τ1 ≤ S.τβ Z 0) (Θ : M.U → Prop)
    (hit : M.U × (Fin σ.k → σ.K) → Prop) (hh : ∀ u, Θ u → ∀ Ω ∈ M.valid u, hit (u, Ω)) (φ : σ.Hs) :
    (S.ops L hR).eT φ Θ ≤ n * (S.peek L hR n).pr hit φ / τ1 := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  simp only [peek, pick, Prog.pr, Prog.ex_bind, Prog.ex_meas, LinearMap.smul_apply, map_smul, nsmul, inv_sqrt_sq' n1.le,
    Finset.mul_sum, mul_ite, mul_zero, show ∀ w a : ℝ, n * (w * ((n : ℝ)⁻¹ * a)) = w * a from fun w a => by field_simp, comp_apply,
    fun x => Real.sq_sqrt ((S.sg.line d hR).pos x).le]
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun u _ => ?_
  have z : ∀ y : Mx 𝒜.q × (Fin σ.k → σ.K), 0 ≤ if hit (u, y.2) then (S.sg.line d hR).w y.1 *
      ‖Qop (Frames.one (uA 𝒜 (mT y.1))) S.ψ u.1 y.2 ((blk fun _ => mN L u.1 y.1) (iota0 S.ψ
      (fun b => M.sym u.2.2 (M.msg u.1 b 1)) (M.has u) (pj (M.occ u) φ)))‖ ^ 2 else 0 := fun y => by
    split_ifs; exacts [mul_nonneg ((S.sg.line d hR).pos _).le (sq_nonneg _), le_rfl]
  have z' := div_nonneg (Finset.sum_nonneg fun y (_ : y ∈ univ) => z y) t0.le
  split_ifs with k
  swap; · exact z'
  by_cases y0 : pj (M.occ u) φ = 0
  · rw [y0, ev_zero', ← y0]; exact z'
  obtain ⟨b, hb⟩ := pj_ne_zero y0
  have l : M.lvl u.1 = 0 := by rw [← h.pt0 _ _ _ hb.1.1]; exact (h.shown _ _ _ hb.1.1 0 (h.rd_pos _)).2.2
  have a := cE_peek L S.sg hR (fun b => M.sym u.2.2 (M.msg u.1 b 1)) (M.has u) u.1 (M.valid u) (s.read c).1 s.seg s.τ0
    (s.τβ0 u.2.2 0) (s.Wt _ _) s.test (pj (M.occ u) φ)
  simp only [ops, if_pos c, l]
  refine a.trans (div_le_div₀ (Finset.sum_nonneg fun y _ => z y) ?_ t0 (t1 u.2.2))
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [markQ, Module.End.mul_apply, (Qop_orth (At_diag _) (s.read c).1 _).norm_sum, Finset.mul_sum]
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun Ω v => (if_pos (hh u k Ω v)).symm))
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ (M.valid u)) fun Ω _ _ => z (m, Ω))
end Clk

/-- F1 with the clock: c_ϰ times the bound of clock_forks_core.  Sr i holds the values with the least zero bits of round i;
at most n' points a round are shown. -/
theorem Clk.Hyp.F1 {M : Data σ} {𝒜 : Lay σ.A σ.Pt σ.Val} {d q qc Q : ℕ} {ϖ : ℕ → ℕ} {S : Clk M 𝒜.q} {L : Flags 𝒜 d} {rb g : ℝ}
    {hR : Wts (qc + rb) g} {k : ℕ} {θ : ℝ} {cm : ℕ → ℝ} (s : S.Hyp L hR k θ cm) {r n t lb : ℕ} (h : M.Hyp r n t lb)
    [Nonempty σ.Val] {c : ℕ → ℝ} (Λ : Labels 𝒜 M.Lab c) (hl : Λ.lab = M.lab) {𝒵 : Finset σ.Pt} (few : L.Bud 𝒵 q qc Q)
    (hw : ∀ t a, (𝒵 ∩ 𝒜.asks t a).card ≤ ϖ t) (hd : q ≤ d * g ^ 2) {kn : ℕ}
    (hk : ∀ j, (univ.filter fun s => S.sg.v s = j).card ≤ kn)
    (hz : ∀ z a, M.shows z a → z ∈ 𝒵) (zr : ∀ z ∈ 𝒵, M.lvl z < r)
    (hs : ∀ a, ((univ.filter fun z => M.shows z a).card : ℝ) ≤ rb) {n' : ℕ}
    (hs' : ∀ a i, (univ.filter fun z => M.shows z a ∧ M.lvl z = i).card ≤ n')
    (Sr : ℕ → Finset σ.Val) (sub : ∀ Z i, M.ok Z i ⊆ Sr i) (S8 : ∀ i < r, dens Sr i ≤ 1 / 8) {A1 A2 qh μ : ℝ}
    (n1 : 0 ≤ A1) (n2 : 0 ≤ A2) (h1 : ∀ i < r, cm i * √(dens Sr i) ≤ A1) (h2 : ∀ i < r, cm i * dens Sr i ≤ A2)
    (hq : ∑ j, ((min q (∑ s ∈ range (S.sg.tj j), ϖ s) : ℕ) : ℝ) ≤ (S.sg.n + 1) * qh) (hq2 : q ≤ 2 * qh)
    (hμ : √(2 * qh * A1) + √(qc * A2) + √(n' * ∑ i ∈ range r, cm i) ≤ μ) :
    (S.ops L hR).F1 𝒜.φ ≤ S.ca * (θ * (2 * d * g + √(qc + rb)) ^ 2 + 4.05 * S.τ * (S.sg.n + 1) ^ 2 * μ ^ 2
      + (S.sg.n + 1) * kn * (∑ t ∈ range 𝒜.q, c (t + 1) ^ 2) * (2 * μ ^ 2)) := by
  have o := s.ok h
  have kk := clock_forks_core L S.sg Λ few hw hR hd (fun z Z => M.ok Z (M.lvl z)) (fun _ _ => h.ok_ne _ _) (fun z => Sr (M.lvl z))
    (fun _ _ => sub _ _) (fun z a => S8 _ (zr z a)) M.site M.shows (fun z Z b k => ⟨k.2, by
      have q := h.only _ _ _ k.1 k.2
      have := h.zero _ _ _ k.1 _ q.1
      rwa [Data.coin, q.2] at this⟩)
    (fun a => le_trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn Subtype.val (fun β h => by simpa using h)
      Subtype.val_injective.injOn)) (hs a))
    (fun z Z => (S.ops L hR).c Z (M.lvl z)) (fun z Z => S.τβ Z (M.lvl z)) (fun z => cm (M.lvl z)) (fun _ _ => o.c0 _ _)
    (fun _ _ => s.cm _ _) (fun _ => (s.cm0 _).le) (fun _ _ => s.τβ0 _ _) n1 n2
    (mul_nonneg (Nat.cast_nonneg n') (Finset.sum_nonneg fun i _ => (s.cm0 i).le)) s.θ0 s.τ0
    (fun z a => h1 _ (zr z a)) (fun z a => h2 _ (zr z a)) (fun a => by
      rw [Finset.sum_coe_sort 𝒵 fun z => if M.shows z a then cm (M.lvl z) else 0, ← Finset.sum_filter, Finset.mul_sum,
        ← Finset.sum_fiberwise_of_maps_to (g := M.lvl) (t := range r) fun z k => mem_range.2 (zr z (mem_filter.1 k).1)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => cm i) fun z k => by rw [(mem_filter.1 k).2], Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_le_card fun z k => ?_).trans (hs' a i))) (s.cm0 i).le
      simp only [mem_filter, mem_univ, true_and] at k ⊢
      exact ⟨k.1.2, k.2⟩) (fun z _ Z => s.θ _ _) hk hq hq2 hμ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left kk (zero_le_one.trans s.ca1))
  rw [Ops.F1, ← Finset.sum_subset (subset_univ 𝒵) fun z _ n => Finset.sum_eq_zero fun Z _ => by
    rw [pj_false fun b k => n (hz _ _ k.1.2)]; simp, ← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [mul_left_comm, ← pj_mul, Module.End.mul_apply, Labels.M, hl]
  refine mul_le_mul_of_nonneg_left ((s.bounds h β Z _).2.1.trans_eq ?_) (o.c0 _ _)
  rw [cfilt, Line.ev_filt, Line.ev_filt, (pj_proj _).ap]

section two
variable {W X Y Pt K Rs : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt] [DecidableEq Pt]
  [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y] [Nonempty Y]
  [LinearOrder X] [Nonempty Rs] {Pl : Type}
/-- One use of the engine on the clock. -/
structure UseC (𝒯 : Two W X Y Pt (Vl K k Rs)) (pl : X → Pl) (Γ : ℕ) (β : Bg) where
  f : 𝒯.Fl β.d
  M : Data (sig2 W X Y Pt K Rs k)
  R : Reading pl Y Pt (Vl K k Rs) M.Lab Γ
  𝒵 : Finset Pt
  S : Clk M 𝒯.comp.q
/-- The numbers of the clock: W vertices of ks steps (one name query each), km of them with a quantum layer,
n' points a round, the widths ϖ of the layers, c_ϰ, ε̄, δ_c, μ. -/
structure CNum where
  (Wv ks km n' : ℕ)
  ϖ : ℕ → ℕ
  (ca e δc μ : ℝ)
/-- c_ϰ(Λ²ε̄ + δ_c + 2p̄(Wkμ)²), p̄ = 16Γ/N. -/
def CNum.F1 (c : CNum) (β : Bg) (Γ N : ℕ) : ℝ :=
  c.ca * (β.Lam ^ 2 * c.e + c.δc + 2 * (16 * Γ / N) * (c.Wv * c.ks * c.μ) ^ 2)
variable {𝒯 : Two W X Y Pt (Vl K k Rs)} {pl : X → Pl} {Γ : ℕ} {β : Bg} (U : UseC 𝒯 pl Γ β)
def UseC.inst : Inst (sig2 W X Y Pt K Rs k) := ⟨U.M, Clk.ops (𝒜 := 𝒯.comp) U.S U.f.flags ⟨β.hr, β.hg⟩, 𝒯.comp.φ⟩
structure UseC.Ok (c : CNum) (η : ℝ) (cm : ℕ → ℝ) (Φ : FPar) (r n t lb : ℕ) : Prop where
  hyp : U.M.Hyp r n t lb
  lab : U.R.val = U.M.lab
  pay : ∀ z a, U.M.shows z a → z ∈ U.𝒵
  lvl : ∀ z ∈ U.𝒵, U.M.lvl z < r
  bud : U.f.Bud U.𝒵 β.q β.qc β.Q
  width : ∀ t a, (U.𝒵 ∩ 𝒯.comp.asks t a).card ≤ c.ϖ t
  shown : ∀ a, ((univ.filter fun z => U.M.shows z a).card : ℝ) ≤ β.rb
  round : ∀ a i, (univ.filter fun z => U.M.shows z a ∧ U.M.lvl z = i).card ≤ c.n'
  clk : Clk.Hyp (M := U.M) (𝒜 := 𝒯.comp) U.S U.f.flags ⟨β.hr, β.hg⟩ c.km c.e cm
  seg : ∀ j, (univ.filter fun s => U.S.sg.v s = j).card ≤ c.ks
  Wv : U.S.sg.n + 1 = c.Wv
  steps : 𝒯.comp.q ≤ c.Wv * c.ks
  ca : Clk.ca (M := U.M) (𝒜 := 𝒯.comp) U.S ≤ c.ca
  δc : 4.05 * U.S.τ * c.Wv ^ 2 * c.μ ^ 2 ≤ c.δc
  μ : ∃ (Sr : ℕ → Finset (Vl K k Rs)) (A1 A2 qh : ℝ), (∀ Z i, U.M.ok Z i ⊆ Sr i) ∧ 0 ≤ A1 ∧ 0 ≤ A2 ∧
    (∀ i < r, dens Sr i ≤ 1 / 8 ∧ cm i * √(dens Sr i) ≤ A1 ∧ cm i * dens Sr i ≤ A2) ∧
    ∑ j, ((min β.q (∑ s ∈ range (U.S.sg.tj j), c.ϖ s) : ℕ) : ℝ) ≤ c.Wv * qh ∧ β.q ≤ 2 * qh ∧
    √(2 * qh * A1) + √(β.qc * A2) + √(c.n' * ∑ i ∈ range r, cm i) ≤ c.μ
  η : U.inst.P.η ≤ η
  fit : U.inst.P.Fit Φ cm r t
variable {U} {c : CNum} {η : ℝ} {cm : ℕ → ℝ} {Φ : FPar} {r n t lb : ℕ} (o : U.Ok c η cm Φ r n t lb)
include o
theorem UseC.Ok.inst : U.inst.Ok cm Φ r n t lb η := ⟨o.hyp, o.clk.ok o.hyp, o.fit, 𝒯.comp.φ_norm, o.η, o.clk.sy⟩
theorem UseC.Ok.F1 : U.inst.P.F1 U.inst.φ ≤ c.F1 β Γ (Fintype.card Y) := by
  obtain ⟨Sr, A1, A2, qh, s, n1, n2, h, hq, hq2, hμ⟩ := o.μ
  have w : (U.S.sg.n : ℝ) + 1 = c.Wv := by exact_mod_cast o.Wv
  have a := Clk.Hyp.F1 (σ := sig2 W X Y Pt K Rs k) (𝒜 := 𝒯.comp) o.clk o.hyp (U.R.labels 𝒯) o.lab o.bud.bud o.width β.hq o.seg o.pay
    o.lvl o.shown o.round Sr s (fun i hi => (h i hi).1) n1 n2 (fun i hi => (h i hi).2.1) (fun i hi => (h i hi).2.2)
    (w ▸ hq) hq2 hμ
  have st : (𝒯.comp.q : ℝ) ≤ c.Wv * c.ks := by exact_mod_cast o.steps
  have e0 := o.clk.θ0
  have t0 := o.clk.τ0
  rw [w, sum_const, card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt (by positivity)] at a
  refine a.trans (mul_le_mul o.ca (add_le_add (add_le_add (mul_comm _ _).le o.δc) ?_) (by positivity)
    ((zero_le_one.trans o.clk.ca1).trans o.ca))
  refine le_of_le_of_eq (b := c.Wv * c.ks * (c.Wv * c.ks * (4 ^ 2 * (Γ / Fintype.card Y))) * (2 * c.μ ^ 2)) (by gcongr) (by ring)
end two

end QueryEngine
