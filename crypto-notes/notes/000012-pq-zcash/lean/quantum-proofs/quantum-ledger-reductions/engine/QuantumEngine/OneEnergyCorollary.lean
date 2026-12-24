import QuantumEngine.OneEnergyKeyMean
import QuantumEngine.CentredParameters
/-! The corollary for the one energy, and instances. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

open Classical
set_option synthInstance.maxSize 1024
attribute [local irreducible] Nest.prj Nest.H Nest.J Nest.j Nest.form Eng.keptV
variable {σ : Sig} {Key : Type} [Fintype Key]
/-- A charge: the predicate N, h_* and Brk of the second use, and its numbers. -/
structure ChargeU (I : One σ) where
  N : σ.Pt → I.M.Lab → σ.Bs → Prop
  hw : I.M.Msg → I.M.Dg
  Brk : I.M.U → σ.Bs → I.M.Wit → I.M.Msg × I.M.Msg
  (ν e0 lam : ℝ)
  (α G : I.M.Lab → ℕ → ℝ)
  le : ∀ Z i, α Z i ≤ I.α Z i
/-- 𝓔 built on N Π_(β,m), the same frames and τ, no read. -/
@[reducible] def ChargeU.one {I : One σ} (C : ChargeU I) : One σ :=
  ⟨I.M.charge C.N C.hw C.Brk, ⟨I.S.T, I.S.f, I.S.ψ, I.S.τ, False⟩, I.φ, C.ν, C.e0, C.lam, C.α, C.G⟩
theorem ChargeU.start {I : One σ} {C : ChargeU I} {r n t lb cm P r' n' t' lb' cm' P'} (o : I.Ok r n t lb cm P)
    (o' : C.one.Ok r' n' t' lb' cm' P') (u : I.M.U) :
    (C.one.eng r').Start P' C.lam (1.002 * ev (I.ops.Fs u) (pj (I.M.occ u) I.φ)) u := by
  obtain ⟨Ξ, a, b⟩ := (o'.nest u).start (One.occ_has (I := C.one) u) (lam := C.lam) (τ := fun i => I.S.τ u.2.2 i) (fun _ => o.τ0 _ _)
    (fun _ => o.τ1 _ _) fun _ => o'.τ _ _
  refine ⟨Ξ, a, ?_⟩
  rw [o'.floor]
  refine b.trans (add_le_add le_rfl (add_le_of_nonpos_of_le (le_of_eq (by simp [One.nest, One.X0]))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))))
  refine (sum_le_sum (g := fun i : Fin r' => if i.1 < I.M.rd u.2.2 then
    I.α u.2.2 i * ev (I.ops.F u i) (pj (I.M.occ u) I.φ) else 0) fun i _ => ?_).trans_eq ?_
  swap
  · rw [QueryEngine.LayerBudget.sum_min r' _ fun i => I.α u.2.2 i * ev (I.ops.F u i) (pj (I.M.occ u) I.φ), min_eq_left (o'.hyp.rd_le _), Ops.Fs, ev_sum]
    exact sum_congr rfl fun i _ => (ev_smul _ _ _).symm
  rw [o'.c_sq]
  split_ifs with hi
  swap; · rw [zero_mul]
  refine mul_le_mul (C.le _ _) (ridge_up _ (o.τ0 _ _) _ fun η => ?_) ((ridge_pos (pos_gram' _) (o.τ0 _ _)).nonneg _)
    (by linarith [o.α1 u.2.2 i])
  have e : (⟪η, pj (C.one.M.occ u) I.φ⟫_ℂ).re
      = ∑ x, (⟪pj (C.one.M.blk u i x) η, pj (I.M.blk u i x) (pj (I.M.occ u) I.φ)⟫_ℂ).re := by
    have z : ∀ x y, pj (C.one.M.blk u i x) (pj (I.M.blk u i x) y) = pj (C.one.M.blk u i x) y := fun x =>
      LinearMap.congr_fun (pj_mul_of fun b k => ⟨⟨k.1.1.1, k.1.2⟩, k.2⟩)
    simp only [fun x => (pj_proj (C.one.M.blk u i x)).sym η, z]
    rw [← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, Data.blk_sum (M := C.one.M) u i,
      ← Module.End.mul_apply, pj_mul, pj_congr (p := C.one.M.occ u) fun b =>
        ⟨fun k => (⟨k.1, ⟨k.1.1.1, k.1.2⟩, k.2⟩ : C.one.M.has u b ∧ I.M.occ u b), fun k => ⟨k.1, k.2.2⟩⟩]
  rw [comp_apply, o'.site u hi, e, Ops.ev_F]
  refine (sub_le_sub_right (sub_le_sub_left ((C.one.M.blk_orth u i).sum_le univ η) _) _).trans ?_
  rw [mul_sum, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases c : I.M.lvl x.1 = i
  swap
  · have z := pj_false (p := C.one.M.blk u i x) fun b k => c (k.2.1 ▸ (o'.hyp.shown _ _ _ k.1.1 i hi).2.2)
    refine le_trans (le_of_eq ?_) ((o.ops.pos _ _).nonneg _)
    rw [z]; simp
  have pb := avg_proj (A := σ.A) x.1 (o.hyp.ok_ne u.2.2 (I.M.lvl x.1))
  have t0 := o.τ0 u.2.2 (I.M.lvl x.1)
  refine le_trans ?_ ((I.S.f x.1).ft_bounds (pj_proj (I.M.site x.1 u.2.2)) pb t0 (tpar_spec t0) _).1
  rw [Frames.ev_filt _ (pj_proj _) pb t0, ← Module.End.mul_apply (pj (I.M.site x.1 u.2.2)) (pj _),
    pj_mul_of' fun b k => k.2.1 ▸ o.hyp.site_pt k.1.1 hi, show I.S.τ u.2.2 i = I.S.τ u.2.2 (I.M.lvl x.1) by rw [c]]
  refine le_trans (le_of_eq ?_) (ridge_dual (Pos.gram _) t0 _ (pj (C.one.M.blk u i x) η))
  rw [ev_gram, Frames.adjS_norm _ (pj_proj _) pb, Frames.adjS_norm _ (pj_proj _) pb,
    ← Module.End.mul_apply (pj (I.M.site x.1 u.2.2)) (pj _), ← Module.End.mul_apply (pj (C.one.M.site x.1 u.2.2)) (pj _),
    pj_mul_of' (p := C.one.M.blk u i x) (q := I.M.site x.1 u.2.2) fun b k => k.2.1 ▸ o.hyp.site_pt k.1.1.1 hi,
    pj_mul_of' (p := C.one.M.blk u i x) (q := C.one.M.site x.1 u.2.2) fun b k => k.2.1 ▸ o'.hyp.site_pt k.1.1 hi]
def One.sig (I : One σ) (r : ℕ) (P : UP) (Q : EU) (n : ℕ) : ℝ := ‖(I.eng r).keptV P Q n‖ ^ 2
theorem RestU.core' {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : NumU} {I : Key → One σ}
    {Θ bad : ∀ κ, (I κ).M.U → Prop} (h : RestU π ν I Θ bad fun κ => ((I κ).eng ν.r).priorV ν.P ν.Q ν.n) (hC : 1 ≤ ν.Q.C) {y : ℝ}
    (hy : ν.n * (1 + ν.Q.e / ν.Q.lam) ≤ y) (a1 : ν.a y ≤ 1 / 4) :
    ∑ κ, π κ * min 1 (y * (I κ).sig ν.r ν.P ν.Q ν.n) ≤ ν.ph y := by
  simp only [One.sig]; exact h.core π0 π1 hC hy a1
theorem One.Ok.key {I : One σ} {r n t lb cm P} (o : I.Ok r n t lb cm P) {Q : EU} (hQ : Q.Hyp P) (n0 : 0 < n) (δ1 : Q.δ < 1)
    {y : ℝ} (hy : n * (1 + Q.e / Q.lam) ≤ y) (Θ : I.M.U → Prop) (γ : I.M.U → ℝ) (γ0 : ∀ u, 0 ≤ γ u)
    (st : ∀ u, (I.eng r).Start P Q.lam (γ u) u) :
    I.inst.p Θ ≤ (∑ u, if Θ u then γ u else 0) / Q.e + min 1 (y * I.sig r P Q n) / (1 - Q.δ) := by
  rw [One.sig]
  have d0 : 0 ≤ Q.δ := le_trans (by positivity) hQ.err
  have d1 := sub_pos.2 δ1
  have k := o.eng.low hQ (n := n) (by exact_mod_cast n0) Θ _ fun u _ => st u
  have := hQ.e0; have := hQ.lam
  rw [← mul_div_assoc, div_le_iff₀' (by positivity), o.b_eq] at k
  rw [← sub_le_iff_le_add', le_div_iff₀' d1]
  have e0 : 0 ≤ (∑ u, if Θ u then γ u else 0) / Q.e :=
    div_nonneg (sum_nonneg fun u _ => by split_ifs; exacts [γ0 u, le_rfl]) hQ.e0.le
  have p1 : I.inst.p Θ ≤ 1 := ((pj_proj _).le _).trans_eq o.unit
  have pb : I.inst.p Θ ≤ I.inst.b Θ := Ops.p_le (P := I.inst.P) (Φ := ⟨0, 0, 0, 0, 0, 0, 0⟩) _ _
  exact le_min ((mul_le_mul_of_nonneg_left ((sub_le_self _ e0).trans p1) d1.le).trans (by linarith))
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right pb _) d1.le).trans (k.trans (mul_le_mul_of_nonneg_right hy (sq_nonneg _))))
/-- RestU less the entry games and x_Θ. -/
structure SecondU (π : Key → ℝ) (ν : NumU) (I : Key → One σ) (bad : ∀ κ, (I κ).M.U → Prop) : Prop where
  ok : ∀ κ, (I κ).Ok ν.r ν.n ν.t ν.lb ν.cm ν.P
  lam : ∀ κ, (I κ).lam = ν.Q.lam
  W : ∀ κ u, pj ((I κ).M.occ u) (I κ).φ ≠ 0 → ¬ bad κ u → (I κ).M.W u
  hb : ∑ κ, π κ * ((I κ).inst.b (bad κ) / ν.n) ≤ ν.Xb
  n0 : 0 < ν.n
  par : ν.Q.Hyp ν.P
  δ1 : ν.Q.δ < 1
  c0 : 0 < ν.Q.c0 ν.P ν.t
  fill : |∑ κ, π κ * (grid ν.P.J ν.lb (((I κ).eng ν.r).gameV ν.P (((I κ).eng ν.r).priorV ν.P ν.Q ν.n))).diff 1| ≤ ν.Cf
  find : ∑ κ, π κ * (((I κ).eng ν.r).findV ν.P (((I κ).eng ν.r).priorV ν.P ν.Q ν.n)).pr
    (fun o => (I κ).M.CoT o.1 o.2.1 o.2.2 ∨ (I κ).M.CoB o.1 o.2.1 o.2.2) 1 ≤ ν.Xc
variable (Key) in
/-- The last term: p_h/(1−δ), or, with no key and p_h < 1, n(1 + e/λ₀) p_h/y(1−δ); with the conditions on Amp. -/
def NumU.Tail (ν : NumU) (y T : ℝ) : Prop := 1 ≤ ν.Q.C ∧ ν.n * (1 + ν.Q.e / ν.Q.lam) ≤ y ∧ ν.a y ≤ 1 / 4 ∧
  (T = ν.ph y / (1 - ν.Q.δ) ∨ Fintype.card Key = 1 ∧ ν.ph y < 1 ∧ T = ν.n * (1 + ν.Q.e / ν.Q.lam) * ν.ph y / y / (1 - ν.Q.δ))
section tail
variable {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν ν' : NumU} {I : Key → One σ} {y y' T T' : ℝ}
include π0 π1
theorem SecondU.tail {bad : ∀ κ, (I κ).M.U → Prop} (h : SecondU π ν I bad) (t : ν.Tail Key y T) (Θ : ∀ κ, (I κ).M.U → Prop)
    (γ : ∀ κ, (I κ).M.U → ℝ) (γ0 : ∀ κ u, 0 ≤ γ κ u) (st : ∀ κ u, ((I κ).eng ν.r).Start ν.P ν.Q.lam (γ κ u) u) :
    ∑ κ, π κ * (I κ).inst.p (Θ κ) ≤ ∑ κ, π κ * ((∑ u, if Θ κ u then γ κ u else 0) / ν.Q.e) + T := by
  obtain ⟨hC, hy, a1, t⟩ := t
  have d1 := (sub_pos.2 h.δ1).le
  obtain ⟨Cd, Ch, ad⟩ : ∃ Cd Ch, AdvIn π (fun κ => (I κ).inst) ν.cm ν.r ν.n Cd Ch := ⟨_, _, le_rfl, le_rfl⟩
  obtain ⟨xT, hx⟩ : ∃ x, ∑ κ, π κ * ((I κ).ν * (I κ).xT (bad κ)) ≤ x := ⟨_, le_rfl⟩
  have g : RestU π { ν with Cd := Cd, Ch := Ch, xT := xT } I bad bad fun κ => ((I κ).eng ν.r).priorV ν.P ν.Q ν.n :=
    ⟨h.ok, h.lam, h.W, h.hb, h.n0, h.par, h.δ1, h.c0, hx, ad, h.fill, h.find⟩
  have c := (g.core' π0 π1 hC hy a1).trans_eq (show _ = ν.ph y by simp only [NumU.ph, NumU.hash, NumU.a])
  dsimp only at c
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
theorem onceU {Θ bad bad' : ∀ κ, (I κ).M.U → Prop} {B : ℝ} (f1 : ∀ κ, (I κ).inst.P.F1 (I κ).φ ≤ B)
    (h : RestU π ν I Θ bad fun κ => ((I κ).eng ν.r).priorV ν.P ν.Q ν.n) (t : ν.Tail Key y T) {C : ∀ κ, ChargeU (I κ)}
    (h' : SecondU π ν' (fun κ => (C κ).one) bad') (t' : ν'.Tail Key y' T') (he : ν.Q.e ≤ ν'.Q.e) :
    ∑ κ, π κ * (I κ).inst.p (Θ κ) + ∑ κ, π κ * (C κ).one.inst.p (fun u => ¬ Θ κ u) ≤ ν.main B + T + T' := by
  have g0 : ∀ κ u, 0 ≤ 1.002 * ev ((I κ).ops.Fs u) (pj ((I κ).M.occ u) (I κ).φ) := fun κ u =>
    mul_nonneg (by norm_num) (((h.ok κ).ops.Fs_pos u).nonneg _)
  have k := SecondU.tail π0 π1 ⟨h.ok, h.lam, h.W, h.hb, h.n0, h.par, h.δ1, h.c0, h.fill, h.find⟩ t Θ _
    (fun κ u => add_nonneg (g0 κ u) (mul_nonneg (h.ok κ).ν0.le (((h.ok κ).nest u).pos.nonneg _)))
    fun κ u => h.lam κ ▸ (h.ok κ).start u
  have k' := h'.tail π0 π1 t' (fun κ u => ¬ Θ κ u) _ g0 fun κ u => h'.lam κ ▸ ChargeU.start (h.ok κ) (h'.ok κ) u
  refine (add_le_add k k').trans ?_
  rw [add_add_add_comm, add_assoc (ν.main B), ← sum_add_distrib]
  refine add_le_add (le_trans ?_ (h.main π0 π1 f1)) le_rfl
  rw [sum_div]
  refine sum_le_sum fun κ _ => ?_
  rw [← mul_add, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add le_rfl (div_le_div_of_nonneg_left (sum_nonneg fun u _ => by
    split_ifs; exacts [le_rfl, g0 κ u]) h.par.e0 he)).trans_eq ?_) (π0 κ)
  rw [← add_div, One.Gam, Ops.Gam, One.xT, mul_sum, mul_sum]
  congr 1
  refine sum_add_distrib.symm.trans ((sum_congr rfl fun u _ => ?_).trans sum_add_distrib)
  by_cases d : Θ κ u
  · rw [if_pos d, if_pos d, if_neg (not_not.2 d), add_zero]; rfl
  · rw [if_neg d, if_neg d, if_pos d, zero_add, mul_zero, add_zero]
end tail

/-- Numbers for the instances. -/
theorem num_toy {ν : ℝ} (hν : 2 ≤ ν) : ∃ (P : UP) (Q : EU), P.Hyp ∧ Q.Hyp P ∧ P.ν = ν ∧ P.e0 = 1 / 2 ^ 10 ∧ P.ℓ = 200 ∧
    Q.e = 1 / 2 ∧ Q.lam = 1 ∧ Q.δ = 1 / 1000 ∧ Q.m = 1 ∧ Q.C = 1 ∧ 0.3 ≤ Q.c0 P (1 : ℕ) := by
  obtain ⟨n, a⟩ := exists_nat_ge (Real.pi * √ν * 10 ^ 6)
  obtain ⟨n', b⟩ := exists_nat_ge (2 ^ 10 * ν)
  have t : (3 / 4 : ℝ) ^ 100 ≤ 0.001 := by norm_num
  have h : UP.Hyp ⟨ν, 1 / 2 ^ 10, 1 / 10 ^ 6, 200, 1 / 16, 6, n + 2, n', 100⟩ :=
    ⟨⟨hν, Nat.le_add_left _ _, by dsimp only; rw [div_le_iff₀ (by positivity)]; push_cast; linarith, by norm_num,
      by dsimp only; nlinarith⟩, by norm_num, le_rfl, by norm_num, by norm_num, t, by norm_num⟩
  obtain ⟨Q, hQ, q1, q2, q3, q4, q5, q6, q7, -⟩ := eu_choice h (e := 1 / 2) (e2 := 3 / 5) (lam := 1) (δ := 1 / 1000)
    (by norm_num) (by norm_num) one_pos (by norm_num) (by dsimp only; linarith) (by norm_num) (by norm_num) one_pos 1
  refine ⟨_, Q, h, hQ, rfl, rfl, rfl, q1, q3, q4, q5, q6, ?_⟩
  simp only [EU.c0, UP.acc, q2, q7]
  push_cast; linarith
/-- With injective hashes all advantages are 0. -/
theorem rest_toy {I : One σ} {r : ℕ} {cm : ℕ → ℝ} {ν : ℝ} (hν : 2 ≤ ν) (l : I.lam = 1)
    (o : ∀ P : UP, P.Hyp → P.ν = ν → P.e0 = 1 / 2 ^ 10 → P.ℓ = 200 → I.Ok r 1 1 1 cm P) (w : ∀ u, I.M.W u)
    (i1 : Function.Injective I.M.h) (i2 : Function.Injective I.M.hd) (i3 : Function.Injective I.M.hw) :
    ∃ N : NumU, RestU (fun _ : Unit => 1) N (fun _ => I) (fun _ u => I.M.valid u = ∅) (fun _ _ => False)
      (fun _ => (I.eng N.r).priorV N.P N.Q N.n) ∧ 1 ≤ N.Q.C ∧ N.n * (1 + N.Q.e / N.Q.lam) ≤ 4 ∧ N.a 4 ≤ 1 / 4 ∧
      ∀ B, N.main B + N.ph 4 / (1 - N.Q.δ) ≤ 2.004 * B + 1 / 50 := by
  obtain ⟨P, Q, hP, hQ, p1, p2, p3, q1, q2, q3, q4, q5, c⟩ := num_toy hν
  have o := o P hP p1 p2 p3
  obtain ⟨Φ, f⟩ := One.fit (σ := σ) (r := r) (t := 1) o.cm0 hP
  refine ⟨⟨r, 1, 1, 1, cm, P, Q, 0, 0, 0, 0, 0, 0⟩, ⟨fun _ => o, fun _ => l.trans q2.symm, fun _ u _ _ => w u,
    by simp [Inst.b], one_pos, hQ, by simp only [q3]; norm_num, lt_of_lt_of_le (by norm_num) c, ?_, (f _ _ _ o).advIn0 i2 i1, ?_, ?_⟩,
    q5.ge, by simp only [q1, q2]; norm_num, by simp only [NumU.a, q4]; norm_num, fun B => ?_⟩
  · rw [Fintype.sum_unique, o.xT_zero fun _ h => h, mul_zero, mul_zero]
  · rw [Fintype.sum_unique, one_mul]; exact (((o.programs hQ one_pos).2 _ (Or.inl rfl)).1.adv_inj i1 _).le
  · rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 (i1 c.2)) fun c => c.1 (i3 c.2)).le
  · simp only [NumU.main, NumU.ph, NumU.hash, NumU.a, q1, q3, q4, q5]
    refine add_le_add (le_of_eq (by simp; ring)) ?_
    rw [div_div, div_le_iff₀ (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num) c) (by norm_num)) (by norm_num))]
    generalize Q.c0 P (1 : ℕ) = z at c
    norm_num; linarith
theorem toyU1 {K : Type} [Fintype K] [Field K] [CharP K 2] [DecidableEq K] (Ω : Fin 1 → K) (hK : 2 ^ 21 ≤ Fintype.card K) :
    ∃ (U : Use (Toy.T Ω) (fun _ => ()) 0 Toy.β) (I : One _) (N : NumU), I = U.one (2 ^ 22) (1 / 2 ^ 10) 1 (fun _ _ => 2) (fun _ _ => 2) ∧
      U.o ∧ U.M = Toy.M Ω ∧ U.Pay (fun _ _ => 2) (1 / 2 ^ 19) 2 ∧
      RestU (fun _ : Unit => 1) N (fun _ => I) (fun _ u => I.M.valid u = ∅) (fun _ _ => False)
        (fun _ => (I.eng N.r).priorV N.P N.Q N.n) ∧ 1 ≤ N.Q.C ∧ N.n * (1 + N.Q.e / N.Q.lam) ≤ 4 ∧ N.a 4 ≤ 1 / 4 ∧
      ∀ B, N.main B + N.ph 4 / (1 - N.Q.δ) ≤ 2.004 * B + 1 / 50 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  obtain ⟨ψ, -, hψ⟩ := trace_char K
  have k : (2 : ℝ) ^ 21 ≤ Fintype.card K := by exact_mod_cast hK
  let U : Use (Toy.T Ω) (fun _ => ()) 0 Toy.β := { Toy.U Ω ψ with τ := fun _ _ => 1 / 2 ^ 20 }
  obtain ⟨N, h⟩ := rest_toy (I := U.one (2 ^ 22) (1 / 2 ^ 10) 1 (fun _ _ => 2) fun _ _ => 2) (r := 2) (cm := fun _ => 2)
    (ν := 2 ^ 22 + 5) (by norm_num) rfl (fun P hP p1 p2 p3 =>
    { hyp := Toy.hyp Ω
      unit := (Toy.T Ω).comp.φ_norm
      diag := QueryEngine.LayerBudget.fw_diag _ Toy.β.hr Toy.β.hg
      ε0 := fun _ _ => le_rfl
      ν0 := by show (0 : ℝ) < 2 ^ 22; norm_num
      e0 := by show (0 : ℝ) ≤ 1 / 2 ^ 10; norm_num
      lam := one_pos.le
      α1 := fun _ _ => one_lt_two
      G := fun _ _ => by
        split_ifs
        · show (1 : ℝ) + 2 ^ 22 * 0 / (2 - 1) + 1 / 2 ≤ 2; norm_num
        · show (1 : ℝ) + 2 ^ 22 * 0 / (2 - 1) + 0 ≤ 2; norm_num
      τ := fun _ _ => by show (2 : ℝ) + 1 ≤ 2 ^ 22 * (1 / 2 ^ 20); norm_num
      τ1 := fun _ _ => le_rfl
      cm0 := fun _ => two_pos
      cm := fun _ _ => le_rfl
      read := fun _ => ⟨hψ, fun _ _ _ _ _ => mem_univ _, fun _ _ _ _ g => ⟨rfl, g.1.trans (add_zero _).symm⟩, by
        show √(2 ^ 22) / (Fintype.card K : ℝ) ≤ 1 / 2 ^ 10
        rw [div_le_iff₀ (by linarith), show (2 : ℝ) ^ 22 = (2 ^ 11) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; linarith⟩
      none := fun h => absurd trivial h
      par := hP
      floor := p2
      top := fun _ _ => by rw [p1]; show (2 : ℝ) ^ 22 + 2 + 1 / 2 ^ 10 + 2 ≤ _; norm_num
      places := by rw [p3]; show ((Fintype.card Unit : ℕ) : ℝ) ≤ 200; simp })
    (fun u b w _ _ v => absurd (mem_singleton_self Ω) v) Function.injective_id Function.injective_id Function.injective_id
  refine ⟨U, _, N, rfl, trivial, rfl, ⟨rfl, fun _ _ _ => mem_univ _, (Toy.T Ω).plain_bud univ (k := 1) fun _ _ => le_rfl,
    fun a => ?_, le_rfl, ⟨univ, fun _ _ => Subset.rfl, by simp [Toy.β]⟩, by norm_num, fun Z i => ?_, two_pos.le,
    fun _ _ => le_rfl⟩, h⟩
  · refine le_trans (Nat.cast_le.2 ((card_le_card (t := {none, some a.1}) fun z hz => ?_).trans card_le_two)) (by simp [Toy.β])
    simpa [U, Toy.U, Toy.M] using hz
  · have : dens (U.M.ok Z) i = 1 := div_self (by exact_mod_cast Fintype.card_ne_zero)
    rw [this, show U.τ Z i = 1 / 2 ^ 20 from rfl]; norm_num
theorem toyU2 {X Y K Rs : Type} {k : ℕ} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] (x : X)
    {S : Option X → Finset (Vl K k Rs)} {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2 ^ 20)
    (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Vl K k Rs)) :
    ∃ (I : One _) (N : NumU), I = (NamedToy.U Y x S ε).one (4 / ε) (1 / 2 ^ 10) 1 (fun _ _ => 3) (fun _ _ => 3) ∧
      (NamedToy.U Y x S ε).Pay (fun _ _ => 3) (3 * ε) 3 ∧ (∀ u, I.M.valid u = ∅) ∧
      (S (some x)).card / Fintype.card (Vl K k Rs) - 31 / Fintype.card Y ≤ I.inst.p (fun _ => True) ∧
      RestU (fun _ : Unit => 1) N (fun _ => I) (fun _ u => I.M.valid u = ∅) (fun _ _ => False)
        (fun _ => (I.eng N.r).priorV N.P N.Q N.n) ∧ 1 ≤ N.Q.C ∧ N.n * (1 + N.Q.e / N.Q.lam) ≤ 4 ∧ N.a 4 ≤ 1 / 4 ∧
      ∀ B, N.main B + N.ph 4 / (1 - N.Q.δ) ≤ 2.004 * B + 1 / 50 := by
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 2) (ζ := 1 / 10) (N := 1) (N' := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl
  have o := NamedToy.ok (Y := Y) x ε0 hS fp
  have v : 0 < 4 / ε := by positivity
  obtain ⟨N, h⟩ := rest_toy (I := (NamedToy.U Y x S ε).one (4 / ε) (1 / 2 ^ 10) 1 (fun _ _ => 3) fun _ _ => 3) (r := 1)
    (cm := fun _ => 3) (ν := 4 / ε + 6) (by linarith) rfl (fun P hP p1 p2 p3 =>
    { hyp := o.hyp
      unit := (toy x).comp.φ_norm
      diag := o.std.diag
      ε0 := fun _ _ => ε0.le
      ν0 := v
      e0 := by show (0 : ℝ) ≤ 1 / 2 ^ 10; norm_num
      lam := one_pos.le
      α1 := fun _ _ => by show (1 : ℝ) < 3; norm_num
      G := fun _ _ => by
        rw [if_neg fun h => h.2]
        show 1 + 4 / ε * ε / (3 - 1) + 0 ≤ 3
        rw [div_mul_cancel₀ _ ε0.ne']; norm_num
      τ := fun _ _ => by show (3 : ℝ) + 1 ≤ 4 / ε * ε; rw [div_mul_cancel₀ _ ε0.ne']; norm_num
      τ1 := fun _ _ => ε1
      cm0 := fun _ => three_pos
      cm := fun _ _ => le_rfl
      read := False.elim
      none := fun _ _ => rfl
      par := hP
      floor := p2
      top := fun _ _ => by rw [p1]; show 4 / ε + 3 + 1 / 2 ^ 10 + 2 ≤ _; linarith
      places := by rw [p3]; show ((Fintype.card Unit : ℕ) : ℝ) ≤ 200; simp })
    (fun u b w _ v => v.elim) Function.injective_id Function.injective_id Function.injective_id
  refine ⟨_, N, rfl, ⟨o.lab, o.pay, o.bud, o.shown, o.steps, o.zero, by positivity, fun Z i => ?_, three_pos.le,
    fun _ _ => le_rfl⟩, fun _ => rfl, NamedToy.named (ε := ε) x, h⟩
  have : dens ((NamedToy.U Y x S ε).M.ok Z) i = 1 := div_self (by exact_mod_cast Fintype.card_ne_zero)
  rw [this, mul_one]; rfl

end QueryEngine
