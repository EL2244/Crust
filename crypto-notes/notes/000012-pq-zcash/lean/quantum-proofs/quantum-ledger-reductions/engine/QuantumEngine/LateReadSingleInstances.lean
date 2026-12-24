import QuantumEngine.LateReadLocal
/-! The bound for single instances and its charged corollary, with the read at round i°. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

open Classical
set_option synthInstance.maxSize 1024
attribute [local irreducible] Nest.prj Nest.H Nest.J Nest.j Nest.form Eng.keptV
variable {σ : Sig}
namespace Late
variable {I : One σ} (L : Late I.M) (r : ℕ)
/-- ι₀†Y₀ι₀, block by block of round i°. -/
def X0 (u : I.M.U) : σ.Hs →ₗ[ℂ] σ.Hs := ∑ x, (iota (I.S.f x.1) I.S.ψ (L.y u) (I.M.blk u (L.io u.2.2) x))† ∘ₗ
  (∑ Ω ∈ L.valid u, Qop (I.S.f x.1) I.S.ψ x.1 Ω) ∘ₗ iota (I.S.f x.1) I.S.ψ (L.y u) (I.M.blk u (L.io u.2.2) x)
def nest (u : I.M.U) : Nest σ.Hs (Reg (I.M.Bk r × I.S.T) σ.Hs) (Fin r) := { I.nest r u with X0 := L.X0 u }
def eng : Eng (I.Big r) σ.Hs I.M.U σ.Bs I.M.Pl I.M.Vv I.M.Msg I.M.Dg σ.Bs where
  s u := ⟨{ I.M.supply u with J := (L.nest r u).J, con := Nest.J_le }, I.M.ch u.2.1 u.2.2, (L.nest r u).H, 0, 0, 0, 0, 0, 0, 0⟩
  ψ u := (L.nest r u).j (pj (I.M.occ u) I.φ)
  𝒦 u := (L.nest r u).sp
  Fd ω := pfst† ∘ₗ (pj fun b => b = ω) ∘ₗ pfst
  Co u tb b := I.M.CoT u tb b ∨ I.M.CoB u tb b
def sig (P : UP) (Q : EU) (n : ℕ) : ℝ := ‖(L.eng r).keptV P Q n‖ ^ 2
/-- The conditions with no read, G with [i = i°]/α, the condition SY, and 4/|K| ≤ e₀. -/
structure OkU (n t lb : ℕ) (cm : ℕ → ℝ) (P : UP) : Prop where
  ok : I.Ok r n t lb cm P
  G : ∀ Z i, 1 + I.ν * I.M.eps Z i / (I.α Z i - 1) + (if i = L.io Z then 1 / I.α Z i else 0) ≤ I.G Z i
  sy : L.SY
  ψ : I.S.ψ ≠ 1
  e0 : 4 / Fintype.card σ.K ≤ I.e0
variable {L r} {n t lb : ℕ} {cm : ℕ → ℝ} {P : UP} (o : L.OkU r n t lb cm P)
include o
theorem c_sq (u : I.M.U) (i : Fin r) :
    (L.nest r u).c i ^ 2 * (L.nest r u).ν = if i < I.M.rd u.2.2 then I.α u.2.2 i else 0 := o.ok.c_sq u i
theorem OkU.nest (u : I.M.U) : (L.nest r u).Hyp (P.ν - 2 - I.ν - I.e0) :=
  have y := fun z => (Qop_orth (o.ok.diag z) o.ψ z).sum (L.valid u)
  { o.ok.nest u with
    pos := Pos.sum _ fun x _ => X_pos (y _)
    le := fun v => ((ev_sum _ _ _).le.trans ((sum_le_sum fun x _ => (ev_conj _ _ _).trans_le (((y _).ev_eq _).trans_le
      (((y _).le _).trans_eq (iota_norm _ _ _)))).trans ((I.M.blk_orth u _).sum_le _ _))).trans_eq (ev_one v).symm }
theorem OkU.tru (u : I.M.U) {i : Fin r} (hi : i.1 = L.io u.2.2) (f : I.M.Pl → I.M.Col) (y : σ.Hs) :
    ‖(I.nest r u).P i ((I.nest r u).ι i (pj (fun b => L.V u f b ∧ L.Eqn u f b) y
      - ((1 / Fintype.card σ.K : ℝ) : ℂ) • pj (L.V u f) y))‖ ≤ √(ev (L.X0 u) y) := by
  have h := o.ok.hyp
  obtain ⟨i, p⟩ := i
  obtain rfl : i = L.io u.2.2 := hi
  refine Real.le_sqrt_of_sq_le ?_
  rw [o.ok.site u (o.sy.lt _), X0, ev_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases c : I.M.lvl x.1 = L.io u.2.2
  · obtain ⟨Ω, y0, a1, a2, a3⟩ := o.sy.block h u f x c
    refine le_trans (le_of_eq ?_) (tru_late (o.ok.diag x.1) o.ψ (L.y u) (p := I.M.blk u _ x) (q := I.M.site x.1 u.2.2)
      (fun b k => k.2.1 ▸ h.site_pt k.1.1 (o.sy.lt _)) x.1 (L.valid u) Ω a1 y0 a2 (h.ok_ne u.2.2 (I.M.lvl x.1))
      (by rw [c]; exact o.sy.raw _) y)
    simp only [map_sub (pj _), map_smul (pj _), ← Module.End.mul_apply (pj _), pj_mul]
    rw [pj_congr fun b => and_congr_right fun k => and_congr (a3 b k).1 (a3 b k).2,
      pj_congr fun b => and_congr_right fun k => (a3 b k).1]
  · refine le_trans (le_of_eq ?_) ((X_pos ((Qop_orth (o.ok.diag _) o.ψ _).sum _)).nonneg _)
    rw [pj_false (p := I.M.blk u _ x) fun b k => c (k.2.1 ▸ (h.shown _ _ _ k.1.1 _ (o.sy.lt _)).2.2)]; simp
theorem OkU.cover {u : I.M.U} (w : L.W u) : (L.eng r).Cover 0 u := fun tb ent x m => by
  have h := o.ok.hyp
  set f : I.M.Pl → I.M.Col := fun p => I.M.col (tb p)
  have a := fun low => (o.nest u).cover' m (univ.filter fun i : Fin r => i < I.M.rd u.2.2) (fun i => i.1 = L.io u.2.2)
    (fun i j a b => Fin.ext (a.trans b.symm))
    (R := fun i => pj fun b => I.M.Dp u f i b ∨ i.1 = L.io u.2.2 ∧ L.V u f b ∧ L.Eqn u f b) (fun _ => pj_proj _)
    (ε := fun i => I.M.eps u.2.2 i) (fun _ => o.ok.ε0 _ _) (κ := 1 / Fintype.card σ.K) (by positivity)
    ((mul_one_div _ _).trans_le o.e0) (y := ((1 / Fintype.card σ.K : ℝ) : ℂ) • pj (L.V u f) x.fst) (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((pj_proj _).le' _) (by positivity)) low
    (fun i k => by rw [c_sq o, if_pos (mem_filter.1 k).2]; exact o.ok.α1 _ _)
    (fun i k => by rw [c_sq o, if_pos (mem_filter.1 k).2]; convert o.G u.2.2 i using 3 <;> rfl) fun i k => by
      have k := (mem_filter.1 k).2
      by_cases c : i.1 = L.io u.2.2
      · rw [if_pos c, if_pos c]
        nth_rw 1 [pj_split _ fun b => L.V u f b ∧ L.Eqn u f b]
        rw [LinearMap.add_apply, add_comm, add_sub_assoc, map_add, map_add, pj_congr (p := fun b => (_ ∨ _) ∧ L.V u f b ∧ L.Eqn u f b)
          (q := fun b => L.V u f b ∧ L.Eqn u f b) fun b => ⟨fun a => a.2, fun a => ⟨Or.inr ⟨c, a⟩, a⟩⟩]
        refine (norm_add_le _ _).trans (add_le_add ((o.ok.bad u k f (fun b a => a.1.resolve_right fun d => a.2 d.2) _).trans
          (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))) (o.tru u c f _))
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b a => a.1) _)
      · rw [if_neg c, if_neg c, add_zero, sub_zero]; exact o.ok.bad u k f (fun b a => a.resolve_right fun d => c d.1) _
  have v : ∀ s : Finset σ.Bs, ev (∑ ω ∈ s, ((L.eng r).s u).S.Vc ω) x = ‖pj (fun b => b ∈ s) x.fst‖ ^ 2 := fun s => by
    rw [← (pj_proj _).ev_eq, ← Data.Vc_sum u, ev_sum, ev_sum]
    exact sum_congr rfl fun ω _ => (ev_conj _ _ _).trans (by rw [Data.Vc_eq, ← Nest.J_mem m]; rfl)
  have k1 := pj_le_or (p := fun b => b ∈ (I.M.supply u).s.filter ((I.M.supply u).full tb))
    (fun b k => o.sy.core h w ent k) x.fst
  have k2 := pj_le_sumS (univ.filter fun i : Fin r => i < I.M.rd u.2.2)
    (p := fun b => (∃ i < I.M.rd u.2.2, I.M.Dp u f i b) ∨ L.V u f b ∧ L.Eqn u f b)
    (fun i b => I.M.Dp u f i b ∨ i.1 = L.io u.2.2 ∧ L.V u f b ∧ L.Eqn u f b) x.fst fun b k => by
      rcases k with ⟨i, hi, k⟩ | k
      · exact ⟨⟨i, hi.trans_le (h.rd_le _)⟩, mem_filter.2 ⟨mem_univ _, hi⟩, Or.inl k⟩
      · exact ⟨⟨_, (o.sy.lt _).trans_le (h.rd_le u.2.2)⟩, mem_filter.2 ⟨mem_univ _, o.sy.lt _⟩, Or.inr ⟨rfl, k⟩⟩
  have k3 := pj_le_sumS (univ.filter ((L.eng r).Co u tb)) (p := fun b => I.M.CoT u tb b ∨ I.M.CoB u tb b)
    (fun ω b => b = ω) x.fst fun b k => ⟨b, mem_filter.2 ⟨mem_univ _, k⟩, rfl⟩
  have k4 : pj (fun b => b ∈ ((L.eng r).s u).S.s) x.fst = x.fst :=
    (LinearMap.congr_fun (pj_congr fun b => by simp [eng, Data.supply]) _).trans m.1
  rw [FillIn.after, ev_sub, ev_add, v, v, k4, ← sum_filter, zero_mul, add_zero, pr_sq]
  simp only [show ∀ ω, ‖(L.eng r).Fd ω x‖ ^ 2 = _ from fun ω => One.Fd_norm ω x]
  change _ ≤ ev (L.nest r u).H x + _ - ‖pj (fun b => b ∈ (I.M.supply u).s.filter ((I.M.supply u).full tb)) x.fst‖ ^ 2 + _
  rcases le_total (ev (L.nest r u).H x) (‖x‖ ^ 2) with low | low
  · linarith [a low]
  · rw [pr_sq] at low
    linarith [(pj_proj fun b => b ∈ (I.M.supply u).s.filter ((I.M.supply u).full tb)).le x.fst, (sq_nonneg _).trans k3]
theorem OkU.start (u : I.M.U) : (L.eng r).Start P I.lam
    (1.002 * ev (I.ops.Fs u) (pj (I.M.occ u) I.φ) + I.ν * ev (L.X0 u) (pj (I.M.occ u) I.φ)) u := by
  obtain ⟨Ξ, a, b⟩ := (o.nest u).start (One.occ_has (r := r) u) (lam := I.lam) (τ := fun i => I.S.τ u.2.2 i) (fun _ => o.ok.τ0 _ _)
    (fun _ => o.ok.τ1 _ _) fun _ => o.ok.τ _ _
  refine ⟨Ξ, a, ?_⟩
  rw [o.ok.floor, add_comm (1.002 * _)]
  refine b.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))))
  have hχ := One.occ_has (r := r) u
  generalize pj (I.M.occ u) I.φ = χ at *
  refine (sum_le_sum (g := fun i : Fin r => if i.1 < I.M.rd u.2.2 then I.α u.2.2 i * ev (I.ops.F u i) χ else 0)
    fun i _ => ?_).trans_eq ?_
  swap
  · rw [QueryEngine.LayerBudget.sum_min r _ fun i => I.α u.2.2 i * ev (I.ops.F u i) χ, min_eq_left (o.ok.hyp.rd_le _), Ops.Fs, ev_sum]
    exact sum_congr rfl fun i _ => (ev_smul _ _ _).symm
  rw [c_sq o]
  split_ifs with hi
  swap; · rw [zero_mul]
  refine mul_le_mul_of_nonneg_left (ridge_up _ (o.ok.τ0 _ _) _ fun η => ?_) (by linarith [o.ok.α1 u.2.2 i])
  have e : (⟪η, χ⟫_ℂ).re = ∑ x, (⟪pj (I.M.blk u i x) η, pj (I.M.blk u i x) χ⟫_ℂ).re := by
    simp only [fun x => (pj_proj (I.M.blk u i x)).sym η, fun x => (pj_proj (I.M.blk u i x)).ap]
    rw [← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, Data.blk_sum]
    exact congrArg (fun y => (⟪η, y⟫_ℂ).re) hχ.symm
  rw [comp_apply, show ‖(L.nest r u).P i ((L.nest r u).ι i η)‖ ^ 2 = _ from o.ok.site u hi η, e, Ops.ev_F]
  refine (sub_le_sub_right (sub_le_sub_left ((I.M.blk_orth u i).sum_le univ η) _) _).trans ?_
  rw [mul_sum, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases c : I.M.lvl x.1 = i
  swap
  · have z := pj_false (p := I.M.blk u i x) fun b k => c (k.2.1 ▸ (o.ok.hyp.shown _ _ _ k.1.1 i hi).2.2)
    refine le_trans (le_of_eq ?_) ((o.ok.ops.pos _ _).nonneg _)
    rw [z]; simp
  have pb := avg_proj (A := σ.A) x.1 (o.ok.hyp.ok_ne u.2.2 (I.M.lvl x.1))
  have t0 := o.ok.τ0 u.2.2 (I.M.lvl x.1)
  refine le_trans ?_ ((I.S.f x.1).ft_bounds (pj_proj (I.M.site x.1 u.2.2)) pb t0 (tpar_spec t0) (pj (I.M.blk u i x) χ)).1
  rw [Frames.ev_filt _ (pj_proj _) pb t0, ← Module.End.mul_apply (pj _) (pj _),
    pj_mul_of' fun b k => k.2.1 ▸ o.ok.hyp.site_pt k.1.1 hi, ← ev_gram, show I.S.τ u.2.2 i = I.S.τ u.2.2 (I.M.lvl x.1) by rw [c]]
  exact ridge_dual (Pos.gram _) t0 _ _
theorem OkU.eng : (L.eng r).OkU P (fun _ => I.M.h) lb t where
  par := o.ok.par
  fill u := ⟨o.ok.par, (o.nest u).H_range.1, o.ok.floor ▸ (o.nest u).H_range.2.1, fun x => ((o.nest u).H_range.2.2 x).trans_eq
    (by show (I.ν + _ + I.e0) * _ = _; ring), o.ok.places⟩
  chains u := ⟨(o.ok.hyp.chains u).len, (o.ok.hyp.chains u).link, (o.ok.hyp.chains u).inj⟩
  t0 := Nat.cast_nonneg t
  opens u ω a := Nat.cast_le.2 (o.ok.hyp.opens_le _ _ _ (mem_filter.1 a).2.1)
  mem u := (o.nest u).j_mem (One.occ_has (r := r) u)
  invH u v hv := Nest.H_mem hv
  invV u ω _ v _ := Nest.J_adj _
  orth := orth_fst (pj_orth fun _ _ _ a b => a.symm.trans b)
theorem OkU.ψ_norm (u : I.M.U) : ‖(L.eng r).ψ u‖ ^ 2 = ‖pj (I.M.occ u) I.φ‖ ^ 2 := (o.nest u).j_norm (One.occ_has (r := r) u)
theorem OkU.b_eq (Θ : I.M.U → Prop) : (L.eng r).b Θ = I.inst.b Θ := sum_congr rfl fun u _ => by rw [o.ψ_norm]
theorem OkU.wt : ∑ u, ‖(L.eng r).ψ u‖ ^ 2 ≤ n := by
  simpa only [o.ψ_norm, o.ok.unit, mul_one] using pj_count I.M.occ (fun b => by convert Ops.occ_count o.ok.hyp b) I.φ
theorem OkU.occurs {u : I.M.U} (ne : (L.eng r).ψ u ≠ 0) : pj (I.M.occ u) I.φ ≠ 0 := fun z => ne (by
  have := o.ψ_norm u
  rw [z] at this
  simpa using this)
theorem OkU.programs {Q : EU} (hQ : Q.Hyp P) (n0 : 0 < n) :
    (grid P.J lb ((L.eng r).gameV P ((L.eng r).priorV P Q n))).Valid I.M.h ∧
    ∀ c, ((L.eng r).findV P ((L.eng r).priorV P Q n)).wt c ≤ ‖c‖ ^ 2 :=
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have w := (o.eng.prior hQ n1 o.wt (by positivity) fun s => gain_le hQ.m0 s (o.eng.kept_le hQ n1 o.wt) _).1
  ⟨grid_valid (o.eng.valid w), fun c => (o.eng.find_wt c).trans (w c)⟩
theorem OkU.key {Q : EU} (hQ : Q.Hyp P) (n0 : 0 < n) (δ1 : Q.δ < 1)
    {y : ℝ} (hy : n * (1 + Q.e / Q.lam) ≤ y) (Θ : I.M.U → Prop) (γ : I.M.U → ℝ) (γ0 : ∀ u, 0 ≤ γ u)
    (st : ∀ u, (L.eng r).Start P Q.lam (γ u) u) :
    I.inst.p Θ ≤ (∑ u, if Θ u then γ u else 0) / Q.e + min 1 (y * L.sig r P Q n) / (1 - Q.δ) := by
  rw [sig]
  have d0 : 0 ≤ Q.δ := le_trans (by positivity) hQ.err
  have d1 := sub_pos.2 δ1
  have k := o.eng.low hQ (n := n) (by exact_mod_cast n0) Θ _ fun u _ => st u
  have := hQ.e0; have := hQ.lam
  rw [← mul_div_assoc, div_le_iff₀' (by positivity), o.b_eq] at k
  rw [← sub_le_iff_le_add', le_div_iff₀' d1]
  have e0 : 0 ≤ (∑ u, if Θ u then γ u else 0) / Q.e :=
    div_nonneg (sum_nonneg fun u _ => by split_ifs; exacts [γ0 u, le_rfl]) hQ.e0.le
  have p1 : I.inst.p Θ ≤ 1 := ((pj_proj _).le _).trans_eq o.ok.unit
  have pb : I.inst.p Θ ≤ I.inst.b Θ := Ops.p_le (P := I.inst.P) (Φ := ⟨0, 0, 0, 0, 0, 0, 0⟩) _ _
  exact le_min ((mul_le_mul_of_nonneg_left ((sub_le_self _ e0).trans p1) d1.le).trans (by linarith))
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right pb _) d1.le).trans (k.trans (mul_le_mul_of_nonneg_right hy (sq_nonneg _))))
end Late

variable {Key : Type} [Fintype Key]
/-- SecondU for the late read. -/
structure SecondLt (π : Key → ℝ) (ν : NumU) {I : Key → One σ} (L : ∀ κ, Late (I κ).M) (bad : ∀ κ, (I κ).M.U → Prop) : Prop where
  ok : ∀ κ, (L κ).OkU ν.r ν.n ν.t ν.lb ν.cm ν.P
  lam : ∀ κ, (I κ).lam = ν.Q.lam
  W : ∀ κ u, pj ((I κ).M.occ u) (I κ).φ ≠ 0 → ¬ bad κ u → (L κ).W u
  hb : ∑ κ, π κ * ((I κ).inst.b (bad κ) / ν.n) ≤ ν.Xb
  n0 : 0 < ν.n
  par : ν.Q.Hyp ν.P
  δ1 : ν.Q.δ < 1
  c0 : 0 < ν.Q.c0 ν.P ν.t
  fill : |∑ κ, π κ * (grid ν.P.J ν.lb (((L κ).eng ν.r).gameV ν.P (((L κ).eng ν.r).priorV ν.P ν.Q ν.n))).diff 1| ≤ ν.Cf
  find : ∑ κ, π κ * (((L κ).eng ν.r).findV ν.P (((L κ).eng ν.r).priorV ν.P ν.Q ν.n)).pr
    (fun o => (I κ).M.CoT o.1 o.2.1 o.2.2 ∨ (I κ).M.CoB o.1 o.2.1 o.2.2) 1 ≤ ν.Xc
namespace SecondLt
variable {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : NumU} {I : Key → One σ} {L : ∀ κ, Late (I κ).M}
  {bad : ∀ κ, (I κ).M.U → Prop} (h : SecondLt π ν L bad) {y T : ℝ}
include h
theorem n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
theorem cov (κ u) (ne : ((L κ).eng ν.r).ψ u ≠ 0) (d : ¬ bad κ u) : ((L κ).eng ν.r).Cover 0 u :=
  (h.ok κ).cover (h.W κ u ((h.ok κ).occurs ne) d)
include π0 π1
theorem mean {W : Key → ℝ} {cap : ℝ} (c0 : 0 ≤ cap) (a : ∀ κ, ν.Q.c0 ν.P ν.t * W κ
    ≤ ((L κ).eng ν.r).hashV ν.P (((L κ).eng ν.r).priorV ν.P ν.Q ν.n) ν.lb 1 + cap * (((L κ).eng ν.r).b (bad κ) / ν.n + ν.Q.δ)) :
    ν.Q.c0 ν.P ν.t * ∑ κ, π κ * W κ ≤ ν.hash + cap * (ν.Xb + ν.Q.δ) := by
  obtain ⟨b1, b2⟩ := mean_grid (J := ν.P.J) (lb := ν.lb) h.fill
  have c : ∑ κ, π κ * (((L κ).eng ν.r).findV ν.P (((L κ).eng ν.r).priorV ν.P ν.Q ν.n)).pr (fun o => ((L κ).eng ν.r).Co o.1 o.2.1 o.2.2) 1 ≤ ν.Xc := h.find
  have d := mul_le_mul_of_nonneg_left h.hb c0
  have k := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (a κ) (π0 κ)
  simp only [fun κ => (h.ok κ).b_eq, Eng.hashV, grid_diff, mul_add (π _), sum_add_distrib, mul_left_comm (π _), ← mul_sum,
    ← sum_mul, π1, one_mul] at k
  rw [NumU.hash]
  linarith
theorem core (hC : 1 ≤ ν.Q.C) (hy : ν.n * (1 + ν.Q.e / ν.Q.lam) ≤ y) (a1 : ν.a y ≤ 1 / 4) :
    ∑ κ, π κ * min 1 (y * ‖((L κ).eng ν.r).keptV ν.P ν.Q ν.n‖ ^ 2) ≤ ν.ph y := by
  have := h.n1; have := h.par.e0; have := h.par.lam
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have m1 : (1 : ℝ) ≤ ν.Q.m := by exact_mod_cast h.par.m0
  have a0 : 0 < ν.a y := div_pos (by nlinarith) (by positivity)
  have e : ν.a y * y = (4 * ν.Q.m ^ 2 - 1) / 3 := by rw [NumU.a]; field_simp
  have l := fun κ => (h.ok κ).eng.kept_le h.par h.n1 (h.ok κ).wt
  rw [NumU.ph, le_div_iff₀' (mul_pos h.c0 (sub_pos.2 (pow_lt_one₀ (by nlinarith) (by nlinarith) (by omega)))), mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.c0.le) (h.mean π0 π1 (by positivity) fun κ =>
    ((h.ok κ).eng.prior h.par h.n1 (h.ok κ).wt (by positivity) (gain_lin h.par.m0 (l κ) e _)).2 _ (h.cov κ))
  rw [mul_sum]
  refine sum_le_sum fun κ _ => ?_
  rw [mul_left_comm, (h.ok κ).eng.amp_wt h.par h.n1 (h.ok κ).wt]
  exact mul_le_mul_of_nonneg_left (gain_conc h.par.m0 (l κ) e _ (sq_nonneg _) y0 a1) (π0 κ)
theorem tail (t : ν.Tail Key y T) (Θ : ∀ κ, (I κ).M.U → Prop)
    (γ : ∀ κ, (I κ).M.U → ℝ) (γ0 : ∀ κ u, 0 ≤ γ κ u) (st : ∀ κ u, ((L κ).eng ν.r).Start ν.P ν.Q.lam (γ κ u) u) :
    ∑ κ, π κ * (I κ).inst.p (Θ κ) ≤ ∑ κ, π κ * ((∑ u, if Θ κ u then γ κ u else 0) / ν.Q.e) + T := by
  obtain ⟨hC, hy, a1, t⟩ := t
  have d1 := (sub_pos.2 h.δ1).le
  have c : ∑ κ, π κ * min 1 (y * (L κ).sig ν.r ν.P ν.Q ν.n) ≤ ν.ph y := by
    simp only [Late.sig]; exact h.core π0 π1 hC hy a1
  obtain rfl | ⟨u, small, rfl⟩ := t
  · refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right c d1))
    rw [sum_div univ _ (1 - ν.Q.δ), ← sum_add_distrib]
    refine sum_le_sum fun κ _ => ?_
    rw [mul_div_assoc (π κ), ← mul_add]
    exact mul_le_mul_of_nonneg_left ((h.ok κ).key h.par h.n0 h.δ1 hy (Θ κ) (γ κ) (γ0 κ) (st κ)) (π0 κ)
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 u
  have := h.n0; have := h.par.e0; have := h.par.lam
  simp only [Fintype.sum_unique] at π1 c ⊢
  simp only [π1, one_mul] at c ⊢
  refine ((h.ok default).key h.par h.n0 h.δ1 le_rfl (Θ default) (γ default) (γ0 _) (st _)).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    ((min_le_right _ _).trans ?_) d1))
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀' (lt_of_lt_of_le (by positivity) hy)]
  exact (min_le_iff.1 c).resolve_left (not_le.2 small)
/-- If Ψ bounds the mean of Γ and Θ holds only where no read is valid, the mean of p(Θ) is at most 1.002·Ψ/e + T; for a charged SecondU instance with tail T' and e ≤ e', adding its mean of p(¬Θ) gives at most 1.002·Ψ/e + T + T'. -/
theorem bound {Θ : ∀ κ, (I κ).M.U → Prop} (nv : ∀ κ u, Θ κ u → (L κ).valid u = ∅) {Ψ : ℝ}
    (g : ∑ κ, π κ * (I κ).inst.P.Gam (I κ).φ ≤ Ψ) (t : ν.Tail Key y T) :
    ∑ κ, π κ * (I κ).inst.p (Θ κ) ≤ 1.002 * Ψ / ν.Q.e + T ∧ ∀ {ν' : NumU} {y' T' : ℝ} (C : ∀ κ, ChargeU (I κ)) bad',
      SecondU π ν' (fun κ => (C κ).one) bad' → ν'.Tail Key y' T' → ν.Q.e ≤ ν'.Q.e →
      ∑ κ, π κ * (I κ).inst.p (Θ κ) + ∑ κ, π κ * (C κ).one.inst.p (fun u => ¬ Θ κ u) ≤ 1.002 * Ψ / ν.Q.e + T + T' := by
  have g0 : ∀ κ u, 0 ≤ 1.002 * ev ((I κ).ops.Fs u) (pj ((I κ).M.occ u) (I κ).φ) := fun κ u =>
    mul_nonneg (by norm_num) (((h.ok κ).ok.ops.Fs_pos u).nonneg _)
  have k := h.tail π0 π1 t Θ _
    (fun κ u => add_nonneg (g0 κ u) (mul_nonneg (h.ok κ).ok.ν0.le (((h.ok κ).nest u).pos.nonneg _)))
    fun κ u => h.lam κ ▸ (h.ok κ).start u
  have z : ∀ κ, 0 ≤ ∑ u, if ¬ Θ κ u then 1.002 * ev ((I κ).ops.Fs u) (pj ((I κ).M.occ u) (I κ).φ) else 0 := fun κ =>
    sum_nonneg fun u _ => by split_ifs; exacts [le_rfl, g0 κ u]
  have e : ∑ κ, π κ * (I κ).inst.p (Θ κ) + ∑ κ, π κ * ((∑ u, if ¬ Θ κ u then 1.002 * ev ((I κ).ops.Fs u)
      (pj ((I κ).M.occ u) (I κ).φ) else 0) / ν.Q.e) ≤ 1.002 * Ψ / ν.Q.e + T := by
    refine (add_le_add k le_rfl).trans ?_
    rw [add_right_comm, ← sum_add_distrib]
    refine add_le_add (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g (by norm_num))
      h.par.e0.le)) le_rfl
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun κ _ => ?_
    rw [← mul_add, ← add_div, mul_left_comm, mul_div_assoc, Ops.Gam, mul_sum]
    congr 2
    refine sum_add_distrib.symm.trans (sum_congr rfl fun u _ => ?_)
    by_cases d : Θ κ u
    · rw [if_pos d, if_neg (not_not.2 d), add_zero]; simp [Late.nest, Late.X0, nv κ u d]
    · rw [if_neg d, if_pos d, zero_add]
  refine ⟨le_trans (le_add_of_nonneg_right (sum_nonneg fun κ _ => mul_nonneg (π0 κ) (div_nonneg (z κ) h.par.e0.le))) e,
    fun C bad' h' t' he => (add_le_add le_rfl (h'.tail π0 π1 t' (fun κ u => ¬ Θ κ u) _ g0
      fun κ u => h'.lam κ ▸ ChargeU.start (h.ok κ).ok (h'.ok κ) u)).trans ?_⟩
  rw [← add_assoc]
  refine add_le_add (le_trans (add_le_add le_rfl (sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left ?_ (π0 κ))) e) le_rfl
  convert div_le_div_of_nonneg_left (z κ) h.par.e0 he
end SecondLt

end QueryEngine
