import QuantumEngine.LateReadLocal
/-! The main bound and its charged corollary with the read at round i°. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig}
/-- What the main bound uses of an instance after the entry. -/
structure Inst.Run (I : Inst σ) (Φ : FPar) (n lb : ℕ) (η : ℝ) : Prop where
  eng : (I.P.eng Φ I.φ).Ok (fun _ => I.M.h) lb Φ.J Φ.ν Φ.ζ
  wt : ∑ u, ‖(I.P.eng Φ I.φ).ψ u‖ ^ 2 ≤ n
  ν0 : 0 < Φ.ν
  η0 : 0 ≤ η
  unit : ‖I.φ‖ ^ 2 = 1
  cover : ∀ u, I.M.W u → (I.P.eng Φ I.φ).Cover η u
section run
variable {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : Num} {y : ℝ} {I : Key → Inst σ}
  {bad : ∀ κ, (I κ).M.U → Prop} (o : ∀ κ, (I κ).Run ν.Φ ν.n ν.lb ν.η)
include π0 π1 o
theorem SecondL.core' (h : SecondL π ν y I bad) (Θ : ∀ κ, (I κ).M.U → Prop) : ∃ s : Key → ℝ, (∀ κ, 0 ≤ s κ ∧
    (1 - ν.P.δ) ^ 2 * ((I κ).b (Θ κ) - ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ) / ν.P.e1) ≤ ν.n * s κ) ∧
    ∑ κ, π κ * min 1 (y * s κ) ≤ ν.ph y := by
  have n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
  have y0 := n1.trans_le h.hy
  have m1 : (1 : ℝ) ≤ ν.P.m := by exact_mod_cast h.par.m0
  have a0 : 0 < ν.a y := div_pos (by nlinarith) (by positivity)
  have a1 := h.a1
  choose s s0 s1 s2 using fun κ => Eng.lin h.par (h.hν ▸ (o κ).ν0) (h.hν ▸ (o κ).eng)
    n1 (o κ).wt (α := ν.a y) (by rw [Num.a]; field_simp) y0 a1 (o κ).η0 h.c0.le (Θ κ) (bad κ)
    fun u c d => (o κ).cover _ (h.W κ u c d)
  refine ⟨s, fun κ => ⟨s0 κ, s1 κ⟩, ?_⟩
  rw [Num.ph, le_div_iff₀' (mul_pos h.c0 (sub_pos.2 (pow_lt_one₀ (by nlinarith) (by nlinarith) (by have := h.hC; omega))))]
  have k := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (s2 κ) (π0 κ)
  have b : ν.P.C * (ν.a y * y) * ∑ κ, π κ * (((I κ).P.eng ν.Φ (I κ).φ).b (bad κ) / ν.n) ≤ _ :=
    mul_le_mul_of_nonneg_left h.hb (by positivity)
  have c := h.run.hash
  generalize ν.P.C * (ν.a y * y) = G at *
  generalize (1 - ν.P.e2 - (ν.η + ν.Φ.ζ)) * (1 - (1 - ν.a y * (1 - 1.1 * ν.a y)) ^ ν.P.C) = Z at *
  simp only [mul_add (π _), mul_left_comm (π _) G, mul_left_comm (π _) Z, sum_add_distrib, ← mul_sum, ← sum_mul, π1,
    one_mul] at k
  simp only [Inst.amp] at c
  linarith
theorem SecondL.en' (h : SecondL π ν y I bad) (Θ : ∀ κ, (I κ).M.U → Prop) : ∑ κ, π κ * (I κ).p (Θ κ)
    ≤ (∑ κ, π κ * ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ)) / ν.P.e1 + ν.ph y / (1 - ν.P.δ) ^ 2 := by
  obtain ⟨s, a, b⟩ := h.core' π0 π1 o Θ
  have d0 : 0 ≤ ν.P.δ := le_trans (by positivity) h.par.err
  have d1 := sub_pos.2 h.δ1
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right b (sq_nonneg _)))
  rw [sum_div, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun κ _ => ?_
  rw [mul_div_assoc, mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (π0 κ)
  rw [← sub_le_iff_le_add', le_div_iff₀' (by positivity)]
  have e0 : 0 ≤ ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ) / ν.P.e1 := div_nonneg (sum_nonneg fun u _ => by
    split_ifs; exacts [((o κ).eng.fill u).pos.nonneg _, le_rfl]) h.par.e0.le
  have p1 : (I κ).p (Θ κ) ≤ 1 := ((pj_proj _).le _).trans_eq (o κ).unit
  have pb : (I κ).p (Θ κ) ≤ (I κ).b (Θ κ) := Ops.p_le (P := (I κ).P) (Φ := ν.Φ) _ _
  refine le_min ((mul_le_mul_of_nonneg_left ((sub_le_self _ e0).trans p1) (sq_nonneg _)).trans (by nlinarith))
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right pb _) (sq_nonneg _)).trans ((a κ).2.trans
      (mul_le_mul_of_nonneg_right h.hy (a κ).1)))
theorem SecondL.tail' (h : SecondL π ν y I bad) (Θ : ∀ κ, (I κ).M.U → Prop) {T : ℝ} (t : ν.Tail Key y T) :
    ∑ κ, π κ * (I κ).p (Θ κ) ≤ (∑ κ, π κ * ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ)) / ν.P.e1 + T := by
  obtain rfl | ⟨u, small, rfl⟩ := t
  · exact h.en' π0 π1 o Θ
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 u
  obtain ⟨s, a, b⟩ := h.core' π0 π1 o Θ
  have n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
  have d1 := sub_pos.2 h.δ1
  simp only [Fintype.sum_unique] at π1 b ⊢
  simp only [π1, one_mul] at b ⊢
  refine le_trans (Ops.p_le (P := (I default).P) (Φ := ν.Φ) _ _) ?_
  rw [← sub_le_iff_le_add', le_div_iff₀' (by positivity), mul_div_assoc]
  refine (a default).2.trans (mul_le_mul_of_nonneg_left ?_ n1.le)
  rw [le_div_iff₀' (n1.trans_le h.hy)]
  exact (min_le_iff.1 b).resolve_left (not_le.2 small)
end run
namespace Late
variable {M : Data σ} (L : Late M) (S : Std M)
/-- The filters with c = 1 + [i = i°] + ε/τ, written as ε + [i = i°]τ for ε and no read. -/
abbrev up : Data σ := { M with eps := fun Z i => M.eps Z i + if i = L.io Z then S.τ Z i else 0 }
@[reducible] def std : Std (L.up S) := ⟨S.T, S.f, S.ψ, S.τ, False⟩
def E (u : M.U) : σ.Hs →ₗ[ℂ] σ.Hs := ∑ x, Erd (S.f x.1) S.ψ (L.y u) (M.blk u (L.io u.2.2) x) x.1 (L.valid u)
  (tpar (S.τ u.2.2 (M.lvl x.1))).1 (tpar (S.τ u.2.2 (M.lvl x.1))).2
/-- The instance with the read E, which sums the reads on the blocks of round i°, the raised c and the error 0.03 + 2/(|K| − 2). -/
@[reducible] def inst (φ : σ.Hs) : Inst σ := ⟨{ M with valid := L.valid },
  ⟨S.ops.FT, L.E S, S.ops.a, (L.std S).ops.c, 1, 0.03 + 2 / (Fintype.card σ.K - 2)⟩, φ⟩
structure Ok (φ : σ.Hs) (e : ℝ) (cm : ℕ → ℝ) (Φ : FPar) (r n t lb : ℕ) (η : ℝ) : Prop where
  hyp : M.Hyp r n t lb
  no : ¬ S.o
  ε0 : ∀ Z i, 0 ≤ M.eps Z i
  std : (L.std S).Hyp e cm
  sy : L.SY
  ψ : S.ψ ≠ 1
  big : 3 ≤ Fintype.card σ.K
  fit : (L.inst S φ).P.Fit Φ cm r t
  unit : ‖φ‖ ^ 2 = 1
  η : 0.03 + 2 / (Fintype.card σ.K - 2) ≤ η
variable {L S} {φ : σ.Hs} {e η : ℝ} {cm : ℕ → ℝ} {Φ : FPar} {r n t lb : ℕ} (o : L.Ok S φ e cm Φ r n t lb η)
include o
theorem Ok.c_eq (Z i) : (L.std S).ops.c Z i = S.ops.c Z i + if i = L.io Z then 1 else 0 := by
  have := (o.std.τ0 Z i).ne'
  show 1 + (M.eps Z i + if i = L.io Z then S.τ Z i else 0) / S.τ Z i + (if i = 0 then (L.std S).ops.x else 0)
    = 1 + M.eps Z i / S.τ Z i + (if i = 0 then S.ops.x else 0) + _
  rw [show (L.std S).ops.x = 0 from if_neg not_false, show S.ops.x = 0 from if_neg o.no, ite_self, add_div]
  split_ifs
  exacts [by rw [div_self (a := S.τ Z i) this]; ring, by ring]
theorem Ok.c_le (Z i) : S.ops.c Z i ≤ (L.std S).ops.c Z i := by rw [o.c_eq]; split_ifs <;> simp
theorem Ok.low : S.Hyp e cm :=
  ⟨o.std.diag, o.std.τ0, o.ε0, o.std.e0, fun Z i => (mul_le_mul_of_nonneg_right (o.c_le Z i)
    (mul_nonneg (o.std.τ0 Z i).le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).trans (o.std.e Z i), o.std.cm0,
    fun Z i => (o.c_le Z i).trans (o.std.cm Z i), fun c => absurd c o.no, fun _ => o.std.none not_false⟩
theorem Ok.up : (L.up S).Hyp r n t lb := { o.hyp with
  B_dens := fun Z i f m ρ => (o.hyp.B_dens Z i f m ρ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by
    split_ifs; exacts [(o.std.τ0 Z i).le, le_rfl])) (Nat.cast_nonneg _)) }
/-- The instance with raised errors and no read meets Inst.Ok. -/
theorem Ok.base : Inst.Ok ⟨L.up S, (L.std S).ops, φ⟩ cm Φ r n t lb 0 :=
  ⟨o.up, o.std.ok o.up, ⟨o.fit.par, le_trans (add_le_add ((if_neg not_false).trans_le one_pos.le) le_rfl) o.fit.ν, o.fit.N,
    o.fit.N'⟩, o.unit, (if_neg not_false).le, o.std.sy⟩
theorem Ok.E_pos (u : M.U) : Pos (L.E S u) :=
  Pos.sum _ fun x _ => Erd_pos (o.low.diag _) o.ψ _ _ _ _ (tpar_spec (o.low.τ0 _ _)).pos.le
theorem Ok.E_zero {u : M.U} (v : L.valid u = ∅) : L.E S u = 0 := sum_eq_zero fun x _ => by
  rw [v]; exact Erd_empty (o.low.diag _) o.ψ _ _ _ (o.low.τ0 _ _) (tpar_spec (o.low.τ0 _ _))
theorem Ok.run : (L.inst S φ).Run Φ n lb η := by
  have b := o.base
  have a := b.ops.eng φ b.hyp b.fit
  have h := o.hyp
  have k3 : (3 : ℝ) ≤ Fintype.card σ.K := by exact_mod_cast o.big
  have η0 : (0 : ℝ) ≤ 0.03 + 2 / (Fintype.card σ.K - 2) := add_nonneg (by norm_num) (div_nonneg two_pos.le (by linarith))
  have ν1 : 1 + ∑ i ∈ range r, cm i ≤ Φ.ν := o.fit.ν
  refine ⟨⟨fun u => { a.fill u with pos := (o.E_pos u).add (b.ops.Fs_pos u), le := fun y => ?_ }, a.J, a.ζ, a.ν, a.mem,
    fun u v hv => (LinearMap.congr_fun (Commute.add_right (a := pj (M.has u)) ?_ (Commute.sum_right _ _ _
      fun i _ => (Ops.F_comm (P := S.ops) u i).smul_right _)) v).trans (congrArg ((L.inst S φ).P.H u) hv), a.invV, a.orth⟩,
    b.wt, lt_of_lt_of_le (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => (o.std.cm0 i).le)) ν1, η0.trans o.η, o.unit,
    fun u w tb ent y hy => ?_⟩
  · have c := b.ops.H_le b.hyp u y
    rw [Ops.H, ev_add, b.ops.Ezero u y (o.std.none not_false u), show (L.std S).ops.x = 0 from if_neg not_false] at c
    have d : ev (L.E S u) y ≤ ‖y‖ ^ 2 := (ev_sum _ _ _).le.trans ((sum_le_sum fun x _ => Erd_le _ _ _ _ y).trans
      ((M.blk_orth u _).sum_le _ _))
    refine (ev_add _ _ _).le.trans ?_
    change ev (L.E S u) y + ev ((L.std S).ops.Fs u) y ≤ Φ.ν * _
    linarith [mul_le_mul_of_nonneg_right ν1 (sq_nonneg ‖y‖)]
  · have s : pj (M.has u) * L.E S u * pj (M.has u) = L.E S u :=
      eq_of_ev ((o.E_pos u).sandwich (pj_proj _).sym).sym (o.E_pos u).sym fun x => by
        rw [ev_sandwich (pj_proj _).sym, E, ev_sum, ev_sum]
        exact sum_congr rfl fun z _ => by rw [← Erd_pj, ← Module.End.mul_apply, pj_mul_of fun b k => k.1, Erd_pj]
    show pj _ * L.E S u = L.E S u * pj _
    rw [← s, ← mul_assoc, ← mul_assoc, (pj_proj _).idem, mul_assoc _ (pj _) (pj _), (pj_proj _).idem]
  change pj (M.has u) y = y at hy
  change _ ≤ ev (L.E S u + (L.std S).ops.Fs u + ∑ ω ∈ (M.supply u).s, (M.supply u).Vc ω
    - ∑ ω ∈ (M.supply u).s.filter ((M.supply u).full tb), (M.supply u).Vc ω) y + _ + _
  rw [← Finset.sum_filter]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (pj_le_sumS (p := fun b => M.CoT u tb b ∨ M.CoB u tb b) _
    (fun ω b => b = ω) y fun b k => ⟨b, mem_filter.2 ⟨mem_univ _, k⟩, rfl⟩)) (mul_le_mul_of_nonneg_right o.η (sq_nonneg _)))
  set f : M.Pl → M.Col := fun p => M.col (tb p) with hf
  have e1 : ev (∑ ω ∈ (M.supply u).s, (M.supply u).Vc ω) y = ‖y‖ ^ 2 := by
    rw [Data.Vc_sum, (pj_proj _).ev_eq, pj_congr (q := M.has u) fun b => by simp [Data.supply], hy]
  rw [ev_sub, ev_add, e1, Data.Vc_sum, (pj_proj _).ev_eq]
  have k1 := pj_le_or (p := fun b => b ∈ (M.supply u).s.filter ((M.supply u).full tb))
    (fun b k => o.sy.core h w ent k) y
  have k2 := (pj_le_or (r := fun b => L.V u f b ∧ L.Eqn u f b) (fun b k => k) y).trans (add_le_add
    ((pj_le_sumS (range (M.rd u.2.2)) (p := fun b => ∃ i < M.rd u.2.2, M.Dp u f i b) (M.Dp u f) y fun b ⟨i, hi, k⟩ =>
      ⟨i, mem_range.2 hi, k⟩).trans (sum_le_sum fun i hi => (o.low.ok h).bad h u (mem_range.1 hi) f y)) le_rfl)
  have k4 : ‖pj (fun b => L.V u f b ∧ L.Eqn u f b) y‖ ^ 2 ≤ ev (L.E S u) y + ev (S.ops.F u (L.io u.2.2)) y
      + (0.03 + 2 / (Fintype.card σ.K - 2)) * ‖y‖ ^ 2 := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((M.blk_orth u (L.io u.2.2)).sum_le univ y) η0))
    nth_rw 1 [← hy]
    rw [← Module.End.mul_apply, pj_mul, E, ev_sum, Ops.ev_F, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine (pj_le_sumS univ (fun x b => (L.V u f b ∧ L.Eqn u f b) ∧ M.blk u (L.io u.2.2) x b) y fun b k =>
      ⟨(_, _), mem_univ _, k.1, k.2, rfl, rfl⟩).trans (sum_le_sum fun x _ => ?_)
    by_cases c : M.lvl x.1 = L.io u.2.2
    · obtain ⟨Ω, y0, a1, a2, a3⟩ := o.sy.block h u f x c
      refine le_trans (le_of_eq ?_) (read_late (o.low.diag x.1) o.ψ (L.y u) (p := M.blk u _ x) (q := M.site x.1 u.2.2)
        (fun b k => k.2.1 ▸ h.site_pt k.1.1 (o.sy.lt _)) x.1 (L.valid u) Ω a1 y0 a2 (h.ok_ne u.2.2 (M.lvl x.1))
        (by rw [c]; exact o.sy.raw _) o.big
        (o.low.τ0 _ _) y)
      rw [← Module.End.mul_apply, pj_mul, pj_congr fun b => and_congr_left fun k => and_congr (a3 b k).1 (a3 b k).2]
    · rw [pj_false (p := fun b => (L.V u f b ∧ L.Eqn u f b) ∧ M.blk u _ x b) fun b k =>
        c (k.2.2.1 ▸ (h.shown _ _ _ k.2.1.1 _ (o.sy.lt _)).2.2), LinearMap.zero_apply, norm_zero,
        zero_pow two_ne_zero]
      exact add_nonneg (add_nonneg ((Erd_pos (o.low.diag _) o.ψ _ _ _ _ (tpar_spec (o.low.τ0 _ _)).pos.le).nonneg _)
        (((o.low.ok h).pos _ _).nonneg _)) (by positivity)
  have k5 : ev ((L.std S).ops.Fs u) y = ∑ i ∈ range (M.rd u.2.2), S.ops.a u.2.2 i * ev (S.ops.F u i) y
      + ev (S.ops.F u (L.io u.2.2)) y := by
    refine (ev_sum _ _ _).trans ((sum_congr rfl fun i _ => (ev_smul _ _ _).trans (congrArg (· * ev (S.ops.F u i) y)
      (o.c_eq u.2.2 i))).trans ?_)
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range, o.sy.lt, if_true]
    simp only [Std.ops, o.no, if_false, ite_self, add_zero]
  rw [ev_add]
  linarith
end Late

/-- Ψ bounds the mean of Γ.  The first claim is the main bound; the corollary adds any charge. -/
theorem key_mean_bound_late {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : Num} {y Ψ T : ℝ}
    {M : Key → Data σ} (L : ∀ κ, Late (M κ)) (S : ∀ κ, Std (M κ)) (φ : Key → σ.Hs) {Θ bad : ∀ κ, (M κ).U → Prop}
    (o : ∀ κ, (L κ).Ok (S κ) (φ κ) ν.e ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) (nv : ∀ κ u, Θ κ u → (L κ).valid u = ∅)
    (g : ∑ κ, π κ * ((L κ).std (S κ)).ops.Gam (φ κ) ≤ Ψ) (h : SecondL π ν y (fun κ => (L κ).inst (S κ) (φ κ)) bad)
    (t : ν.Tail Key y T) :
    ∑ κ, π κ * ‖pj (fun b => ∃ u, Θ κ u ∧ (M κ).occ u b) (φ κ)‖ ^ 2 ≤ Ψ / ν.P.e1 + T ∧
    ∀ {ν' : Num} {y' T' : ℝ} (N : ∀ κ, σ.Pt → (M κ).Lab → σ.Bs → Prop) (hw : ∀ κ, (M κ).Msg → (M κ).Dg)
      (Brk : ∀ κ, (M κ).U → σ.Bs → (M κ).Wit → (M κ).Msg × (M κ).Msg) (bad' : ∀ κ, (M κ).U → Prop),
      (∀ κ, Inst.Ok ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩ ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) →
      SecondL π ν' y' (fun κ => ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩) bad' → ν'.Tail Key y' T' →
      1.03 * ν.P.e1 ≤ ν'.P.e1 → ∑ κ, π κ * ‖pj (fun b => ∃ u, Θ κ u ∧ (M κ).occ u b) (φ κ)‖ ^ 2
        + ∑ κ, π κ * ‖pj (fun b => ∃ u, ¬ Θ κ u ∧ ((M κ).charge (N κ) (hw κ) (Brk κ)).occ u b) (φ κ)‖ ^ 2
        ≤ Ψ / ν.P.e1 + T + T' := by
  have a := h.tail' π0 π1 (fun κ => (o κ).run) Θ t
  have e0 := h.par.e0
  let R := fun κ => ∑ u, if ¬ Θ κ u then ev (((L κ).std (S κ)).ops.Fs u) (pj ((M κ).occ u) (φ κ)) else 0
  have R0 : 0 ≤ ∑ κ, π κ * R κ := sum_nonneg fun κ _ => mul_nonneg (π0 κ) (sum_nonneg fun u _ => by
    split_ifs; exacts [le_rfl, ((o κ).base.ops.Fs_pos u).nonneg _])
  have e : ∑ κ, π κ * (((L κ).inst (S κ) (φ κ)).P.eng ν.Φ ((L κ).inst (S κ) (φ κ)).φ).en (Θ κ) ≤ Ψ - ∑ κ, π κ * R κ := by
    rw [le_sub_iff_add_le, ← sum_add_distrib]
    refine le_trans (le_of_eq (sum_congr rfl fun κ _ => (mul_add _ _ _).symm.trans (congrArg _
      (sum_add_distrib.symm.trans (sum_congr rfl fun u _ => ?_))))) g
    by_cases d : Θ κ u
    · rw [if_pos d, if_neg (not_not.2 d), add_zero]
      exact congrArg (ev · _) ((congrArg (· + _) ((o κ).E_zero (nv κ u d))).trans (zero_add _))
    · rw [if_neg d, if_pos d, zero_add]; rfl
  replace a := a.trans (add_le_add (div_le_div_of_nonneg_right e e0.le) le_rfl)
  rw [sub_div] at a
  refine ⟨a.trans (by linarith [div_nonneg R0 e0.le]), fun {ν' y' T'} N hw Brk bad' o' h' t' he => ?_⟩
  have b := (h'.tail π0 π1 o' (fun κ u => ¬ Θ κ u) t').trans (add_le_add (div_le_div_of_nonneg_right (b := 1.03 * ∑ κ, π κ * R κ) (by
    rw [mul_sum]
    refine sum_le_sum fun κ _ => ?_
    rw [mul_left_comm, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (π0 κ)
    by_cases d : Θ κ u
    · rw [if_neg (not_not.2 d), if_neg (not_not.2 d), mul_zero]
    rw [if_pos d, if_pos d]
    refine ((o κ).low.once_le (o κ).hyp u _).trans (mul_le_mul_of_nonneg_left ((ev_sum _ _ _).trans_le
      ((sum_le_sum fun i _ => ?_).trans (ev_sum _ _ _).ge)) (by norm_num))
    rw [ev_smul, ev_smul]
    exact mul_le_mul_of_nonneg_right ((o κ).c_le _ _) ((((o κ).low.ok (o κ).hyp).F_pos u i).nonneg _)) h'.par.e0.le) le_rfl)
  have c : (1.03 * ∑ κ, π κ * R κ) / ν'.P.e1 ≤ (∑ κ, π κ * R κ) / ν.P.e1 := by
    rw [div_le_div_iff₀ h'.par.e0 e0]; nlinarith [mul_le_mul_of_nonneg_left he R0]
  exact (add_le_add a b).trans (by linarith)

end QueryEngine
