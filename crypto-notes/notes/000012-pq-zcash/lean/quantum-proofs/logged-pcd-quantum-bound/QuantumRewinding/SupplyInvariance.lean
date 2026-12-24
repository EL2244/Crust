import QuantumRewinding.ItemRun
/-! The supply and the invariance claims. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace Par
open Classical
variable {M : Data} {P : Par M}
theorem Hyp.npos (hP : P.Hyp) (z : M.Pt) : 0 < P.n z := by
  rcases Nat.eq_zero_or_pos (P.n z) with e | e
  · have := hP.srch z; rw [e] at this; norm_num at this
  · exact e
theorem Hyp.τT_pos (hP : P.Hyp) (h : M.Hyp) (z : M.Pt) : 0 < P.τT z :=
  div_pos hP.τ0 (mul_pos (dens_pos (h.ok_ne z)) (hP.sT z))
theorem Hyp.τR_pos (hP : P.Hyp) (h : M.Hyp) (z : M.Pt) : 0 < P.τR z :=
  div_pos hP.τ0 (mul_pos (dens_pos (h.ok_ne z)) (hP.sR z))
theorem Hyp.α_pos (hP : P.Hyp) : 0 ≤ P.α := add_nonneg one_pos.le (div_nonneg hP.εh0 hP.τ0.le)
theorem rdP_pj (l : M.Lab) (a : (P.rdP l).H) : (P.rdP l).K a ∘ₗ pj (M.hasL l) = (P.rdP l).K a := by
  cases l with
  | inl l => exact readP_pj _ _ _ _ a
  | inr t => exact iota_pj _ _
theorem Hyp.rdP_wt (hP : P.Hyp) (l : M.Lab) (χ : M.Hs) : (P.rdP l).wt χ = ‖pj (M.hasL l) χ‖ ^ 2 := by
  cases l with
  | inl l => exact readP_wt _ _ _ _ (hP.diag _) hP.char (hP.npos _) χ
  | inr t => rw [rdP, Prog.wt, Prog.ex_one, iota_norm]
theorem Hyp.rdP_inter (hP : P.Hyp) (l : M.Lab) {z : M.Pt} (hz : ∀ l', l = .inl l' → z ≠ l'.1.1) (v : M.Val)
    (a : (P.rdP l).H) : blk (fun _ => cv z v) ∘ₗ (P.rdP l).K a = (P.rdP l).K a ∘ₗ cv z v := by
  cases l with
  | inl l => exact readP_inter _ _ _ _ (hP.diag _) (hz l rfl) v a
  | inr t => exact iota_inter _ _ _
theorem Hyp.Q_proj (hP : P.Hyp) (ω : Sup M) : Proj (P.Q ω) := by
  cases ω with
  | inl x => exact ((Qop_orth (hP.diag _) hP.char _).proj _).ite _
  | inr x => exact blk_proj fun _ => pj_proj _
theorem Hyp.Q_orth (hP : P.Hyp) {ω ω' : Sup M} (e : labS ω = labS ω') (ne : ω ≠ ω') : P.Q ω * P.Q ω' = 0 := by
  rcases ω with ⟨l, x⟩ | ⟨l, x⟩ <;> rcases ω' with ⟨l', x'⟩ | ⟨l', x'⟩ <;> simp only [labS, Sum.map_inl, Sum.map_inr,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · subst e
    simp only [Q]
    split_ifs
    · exact (Qop_orth (hP.diag _) hP.char _).orth _ _ fun e => ne (by rw [e])
    all_goals simp
  · subst e
    simp only [Q]
    rw [blk_mul, pj_mul, pj_false fun b hb => ne (by rw [← hb.1.2, ← hb.2.2]), blk_zero]
theorem Hyp.Q_comm (hP : P.Hyp) (ω : Sup M) {z : M.Pt} (hz : ∀ l', labS ω = .inl l' → z ≠ l'.1.1) (v : M.Val) :
    blk (fun _ => cv z v) * P.Q ω = P.Q ω * blk (fun _ => cv z v) := by
  cases ω with
  | inl x =>
    simp only [Q]
    split_ifs
    · exact Qop_comm (hP.diag _) (hz x.1 rfl) v _
    · simp
  | inr x => exact blk_comm fun _ => pj_comm _ _
theorem Hyp.V_orth (hP : P.Hyp) : Orth P.V := by
  refine ⟨fun ω => blk_proj fun x => (hP.Q_proj ω).ite _, fun ω ω' ne => ?_⟩
  rw [V, V, blk_mul]
  refine (congrArg blk (funext fun x => ?_)).trans blk_zero
  split_ifs with a b
  · exact hP.Q_orth (a.symm.trans b) ne
  all_goals simp
theorem Hyp.J_con (hP : P.Hyp) (h : M.Hyp) (u : M.Item) (x : M.Hs) : ‖P.J u x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) ((pj_orth (p := fun l b => M.child l = u ∧ M.hasL l b)
    fun l l' b a a' => h.hasL_uniq a.2 a'.2 (a.1.trans a'.1.symm)).sum_le univ x)
  rw [J, col_norm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases c : M.child l = u
  · simp only [c, if_true, true_and]; exact hP.rdP_wt l x
  · simp only [c, if_false, false_and, pj_false fun _ => not_false]; simp
theorem Hyp.Vc_eq (hP : P.Hyp) (u : M.Item) (ω : Sup M) : (P.run u).V ω
    = if M.child (labS ω) = u then (P.rdP (labS ω)).pull (P.Q ω) else 0 := by
  refine eq_of_ev (X_pos (hP.V_orth.proj ω)).sym (by
    split_ifs; exacts [(Prog.pull_pos _ (hP.Q_proj ω)).sym, IsSymmetric.zero]) fun x => ?_
  show ev ((P.J u)† ∘ₗ P.V ω ∘ₗ P.J u) x = _
  rw [ev_conj, V, ev_blk, Fintype.sum_sigma, Finset.sum_eq_single (labS ω)
    (fun l _ ne => by simp only [ne, if_false, ev_zero, Finset.sum_const_zero]) (by simp)]
  simp only [if_true, J, col_ap]
  split_ifs
  · rw [Prog.ev_pull]; rfl
  · simp
theorem pull_sand (l : M.Lab) {Y : P.F0 →ₗ[ℂ] P.F0} (hY : Proj Y) :
    pj (M.hasL l) * (P.rdP l).pull Y * pj (M.hasL l) = (P.rdP l).pull Y :=
  sandwich_of_ev (Prog.pull_pos _ hY) (pj_proj _) fun x => by
    simp only [Prog.ev_pull, Prog.ex, ← comp_apply _ (pj (M.hasL l)), rdP_pj]
theorem Hyp.pull_cv (hP : P.Hyp) (l : M.Lab) {z : M.Pt} (hz : ∀ l', l = .inl l' → z ≠ l'.1.1) (v : M.Val)
    {Y : P.F0 →ₗ[ℂ] P.F0} (c : blk (fun _ => cv z v) * Y = Y * blk (fun _ => cv z v)) :
    cv z v * (P.rdP l).pull Y = (P.rdP l).pull Y * cv z v :=
  Prog.pull_comm _ (pj_proj _).sym (blk_sym fun _ => (pj_proj _).sym) (hP.rdP_inter l hz v) c
theorem Hyp.Y_proj (hP : P.Hyp) (l : M.RL) : Proj (∑ Ω ∈ M.valid l.1.1 l.1.2.1 l.2.1, Qop (P.f l.1.1) P.ψ l.1.1 Ω) :=
  (Qop_orth (hP.diag _) hP.char _).sum _
theorem Hyp.El_pos (hP : P.Hyp) (l : M.RL) : Pos (P.El l) := Prog.pull_pos _ (hP.Y_proj l)
theorem Hyp.El_cv (hP : P.Hyp) (l : M.RL) {z : M.Pt} (hz : z ≠ l.1.1) (v : M.Val) :
    cv z v * P.El l = P.El l * cv z v :=
  hP.pull_cv _ (fun l' e => Sum.inl.inj e ▸ hz) v (by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun Ω _ => Qop_comm (hP.diag _) hz v Ω)
theorem Hyp.FT_cv (hP : P.Hyp) (β : M.TS) {z : M.Pt} (hz : z ≠ β.1) (v : M.Val) : cv z v * P.FT β = P.FT β * cv z v :=
  (P.f _).ft_comm (pj_proj _).sym (pj_comm _ _) ((hP.diag _).cv z v) (cv_cell hz v _) _ _
theorem Hyp.FR_cv (hP : P.Hyp) (β : M.RS) {z : M.Pt} (hz : z ≠ β.1) (v : M.Val) : cv z v * P.FR β = P.FR β * cv z v :=
  (P.f _).ft_comm (pj_proj _).sym (pj_comm _ _) ((hP.diag _).cv z v) (cv_cell hz v _) _ _
theorem FT_sand (u : M.Item) (β : M.TS) : pj (M.hasI u) * P.FT β * pj (M.hasI u)
    = pj (fun b => M.hasI u b ∧ M.acc b ∧ M.showT β b.1) * P.FT β * pj fun b => M.hasI u b ∧ M.acc b ∧ M.showT β b.1 := by
  have s : pj (fun b : M.Bs => M.acc b ∧ M.showT β b.1) * P.FT β * pj (fun b => M.acc b ∧ M.showT β b.1) = P.FT β :=
    sandwich_of_ev ((P.f _).ft_pos _ _) (pj_proj _) ((P.f _).ft_Pi (pj_proj _) _ _)
  rw [← pj_mul]
  nth_rw 2 [pj_comm]
  nth_rw 1 [← s]
  simp only [mul_assoc]
theorem Fu_pos (u : M.Item) (i : ℕ) : Pos (P.Fu u i) :=
  Pos.sum _ fun _ _ => ((P.f _).ft_pos _ _).sandwich (pj_proj _).sym
theorem Hyp.Own_pos (hP : P.Hyp) (u : M.Item) : Pos (P.Own u) :=
  Pos.sum _ fun l _ => (hP.El_pos l).add (((P.f _).ft_pos _ _).sandwich (pj_proj _).sym)
theorem Hyp.G_pos (hP : P.Hyp) (u : M.Item) (i : ℕ) : Pos ((P.run u).G i) :=
  ((Fu_pos u i).smul hP.α_pos).add (by split_ifs; exacts [hP.Own_pos u, Pos.zero])

/-- A test site of round j above the item u is the j-th point of v. -/
theorem site_pt (h : M.Hyp) {u : M.Item} {z : M.Pt} {b : M.Bs} (hu : M.hasI u b) (s : M.showT (z, u.2.1) b.1)
    (l : M.low z 0 = u.1) : M.pt (M.ru u b.1) (M.lvl z) = z := by
  obtain ⟨j, hj, e, r, p⟩ := h.hasI_ru hu
  obtain ⟨j', hj', i, hi, e'⟩ := s
  obtain rfl : M.pt (M.rc b.1 j') i = z := congrArg Prod.fst e'
  rw [h.low_pt _ _ 0 (Nat.zero_le _) hi, ← p, r] at l
  rw [r, ← h.ADistinct b hu.1 _ hj' _ hj l, h.lvl_pt _ _ hi]
/-- An operator that is block diagonal in z_j and diagonal in the other cells commutes with earlier measurements. -/
theorem N_block (h : M.Hyp) {u : M.Item} {i j : ℕ} (ij : i < j) (jr : j < M.rd u.1) (m : Ms M) {p : M.Bs → Prop}
    {z : M.Pt} (hp : ∀ b, p b → M.hasI u b ∧ M.pt (M.ru u b.1) j = z) {X : M.Hs →ₗ[ℂ] M.Hs}
    (c : ∀ z', z' ≠ z → ∀ v, cv z' v * X = X * cv z' v) :
    pj (nP u i m) * (pj p * X * pj p) = (pj p * X * pj p) * pj (nP u i m) := by
  have k : ∀ b, p b → (∀ l ≤ j, M.low z l = M.pt (M.ru u b.1) l) ∧ ∀ l ≤ j, M.lvl (M.pt (M.ru u b.1) l) = l :=
    fun b hb => by
      obtain ⟨_, _, _, _, e⟩ := h.hasI_ru (hp b hb).1
      exact ⟨fun l hl => by rw [← (hp b hb).2, h.low_pt _ _ _ hl (by rwa [e])],
        fun l hl => h.lvl_pt _ _ (by rw [e]; omega)⟩
  refine block_comm (C := .inl (M.low z (i + 1)) = m.1) (q := fun b : M.Bs => b.2 (M.low z i) = m.2) (fun b hb => ?_)
    fun ⟨b, hb⟩ => c (M.low z i) (fun e => ?_) m.2
  · rw [nP, nxt, if_pos (by omega), (k b hb).1 _ ij, (k b hb).1 _ ij.le]
    exact and_iff_right (hp b hb).1
  · have a := (k b hb).2 i ij.le
    rw [← (k b hb).1 _ ij.le, e, ← (hp b hb).2, (k b hb).2 j le_rfl] at a
    omega
theorem P_block {u : M.Item} {p : M.Bs → Prop} (hp : ∀ b, p b → M.hasI u b) (X : M.Hs →ₗ[ℂ] M.Hs) :
    pj (M.hasI u) * (pj p * X * pj p) = (pj p * X * pj p) * pj (M.hasI u) :=
  block_comm (C := True) (q := fun _ => True) (fun b hb => by simp [hp b hb])
    fun _ => by rw [pj_true fun _ => trivial]; simp
theorem Hyp.G_comm (hP : P.Hyp) (h : M.Hyp) (u : M.Item) (j : ℕ) {D : M.Hs →ₗ[ℂ] M.Hs}
    (c : ∀ (p : M.Bs → Prop) z X, (∀ b, p b → M.hasI u b ∧ M.pt (M.ru u b.1) j = z) →
      (∀ z', z' ≠ z → ∀ v, cv z' v * X = X * cv z' v) → D * (pj p * X * pj p) = (pj p * X * pj p) * D) :
    D * (P.run u).G j = (P.run u).G j * D := by
  refine Commute.add_right (Commute.smul_right (Commute.sum_right _ _ _ fun z hz => ?_) _) ?_
  · have hz := (mem_filter.1 hz).2
    rw [FT_sand]
    exact c _ z _ (fun b hb => ⟨hb.1, hz.1 ▸ site_pt h hb.1 hb.2.2 hz.2⟩) fun z' ne v => hP.FT_cv _ ne v
  · split_ifs with k
    · refine Commute.sum_right _ _ _ fun l hl => ?_
      obtain rfl := (mem_filter.1 hl).2
      have hp : ∀ b, M.hasL (.inl l) b → M.hasI (M.owner l) b ∧ M.pt (M.ru (M.owner l) b.1) j = l.1.1 :=
        fun b hb => ⟨(h.hasL_owner hb).1, k.2 ▸ (h.hasL_owner hb).2.1⟩
      refine Commute.add_right ?_ (c _ _ _ hp fun z' ne v => hP.FR_cv _ ne v)
      have := c _ _ _ hp fun z' ne v => hP.El_cv l ne v
      rwa [El, pull_sand _ (hP.Y_proj l)] at this
    · exact Commute.zero_right D
end Par

end QuantumRewinding
