import QuantumRewinding.NodeExtractor
/-! The chain extractor for items that determine their level and the path below them. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding.WideBottomModel

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem pinch {ι : Type} [Fintype ι] {N : ι → E →ₗ[ℂ] E} (o : Orth N) {X : E →ₗ[ℂ] E} (hX : Pos X)
    (c : ∀ i, Commute (N i) X) (y : E) : ∑ i, ev X (N i y) ≤ ev X y := by
  have s : Commute (∑ i, N i) X := Commute.sum_left _ _ _ fun i _ => c i
  have k := hX.nonneg ((1 - ∑ i, N i) y)
  rw [ev_comm (o.sum univ).compl ((Commute.one_left X).sub_left s), sub_mul, one_mul, ev_sub, Finset.sum_mul, ev_sum] at k
  simp only [fun i => ev_comm (o.proj i) (c i)]
  linarith

/-- An item determines its level and the items and records below it. -/
def Data.Lev (M : Data) : Prop := ∀ b b', M.acc b → M.acc b' → ∀ j ≤ M.dep b.1, ∀ j' ≤ M.dep b'.1,
  M.item b.1 j = M.item b'.1 j' → j = j' ∧ ∀ k < j, M.item b.1 k = M.item b'.1 k ∧ M.rc b.1 k = M.rc b'.1 k
/-- The extractor Ext of nodes and the predicate of (z_r, c, R, ports, Ω). -/
structure NExt (M : Data) where
  Ext : M.Pt → M.Slot → M.Cont → (ℕ → M.Pos → M.Col) → (ℕ → M.Msg) → (ℕ → M.Val) → (Fin M.k → M.K)
  Pred : M.Pt → M.Slot → M.Cont → M.Msg → (Fin M.k → M.K) → Prop
def NExt.Hyp {M : Data} (e : NExt M) : Prop := ∀ ρ c R f m ch, M.node (M.pt ρ 0) → M.good ρ c R f m ch →
  e.Ext (M.pt ρ (M.rd (M.pt ρ 0) - 1)) c R f m ch ∈ M.valid (M.pt ρ (M.io (M.pt ρ 0))) c R ∧
  e.Pred (M.pt ρ (M.rd (M.pt ρ 0) - 1)) c R (m 0) (e.Ext (M.pt ρ (M.rd (M.pt ρ 0) - 1)) c R f m ch)

namespace Par
open Classical
variable {M : Data} {P : Par M}
/-- Accepted, d' ≥ j, and the item of v_j is u. -/
def atL (j : ℕ) (u : M.Item) (b : M.Bs) : Prop := M.acc b ∧ j ≤ M.dep b.1 ∧ M.item b.1 j = u
def isLev (j : ℕ) (u : M.Item) : Prop := ∃ b, atL j u b
/-- Measure Π̄_j and the item of level j. -/
def pickL (M : Data) (j : ℕ) : Prog M.Hs M.Hs M.Item := Prog.meas (fun u => u) fun u => pj (atL j u)
variable (P) in
/-- F̄_j and Σ_(j' ≥ j) F̄_j'. -/
def Fl (j : ℕ) : M.Hs →ₗ[ℂ] M.Hs := ∑ u ∈ univ.filter (isLev j), P.Fb u
variable (P) in
def Fge (j : ℕ) : M.Hs →ₗ[ℂ] M.Hs := ∑ k ∈ Ico j (M.d + 1), P.Fl k
variable (P) in
/-- The run of level j: H_i = (V̌_(<1) − V̌_(<i)) + α Σ F_(u,i') + F̄_(>j). -/
def md2 (j : ℕ) : Mode M := ⟨False, fun u => if isLev j u then P.Up u - 1 + P.Fge (j + 1) else 0⟩
variable (P) in
/-- ⟨Π̄_j − Ē_j⟩. -/
def Aj (j : ℕ) (y : M.Hs) : ℝ := ∑ u, (‖pj (atL j u) y‖ ^ 2 - ev (P.Up u) (pj (atL j u) y))
theorem atL_has {j : ℕ} {u : M.Item} {b : M.Bs} (a : atL j u b) : M.hasI u b := ⟨a.1, j, a.2.1, a.2.2⟩
theorem atL_of (lv : M.Lev) {j : ℕ} {u : M.Item} (l : isLev j u) {b : M.Bs} (a : M.hasI u b) : atL j u b := by
  obtain ⟨b', a'⟩ := l
  obtain ⟨ac, k, hk, e⟩ := a
  obtain rfl := (lv b b' ac a'.1 k hk j a'.2.1 (e.trans a'.2.2.symm)).1
  exact ⟨ac, hk, e⟩
theorem atL_eq (lv : M.Lev) {j : ℕ} {u : M.Item} (l : isLev j u) : pj (atL j u) = pj (M.hasI u) :=
  pj_congr fun _ => ⟨atL_has, atL_of lv l⟩
theorem atL_zero {j : ℕ} {u : M.Item} (l : ¬ isLev j u) : pj (atL j u) = 0 := pj_false (not_exists.1 l)
theorem atL_orth (j : ℕ) : Orth fun u : M.Item => pj (atL j u) := pj_orth fun _ _ _ a a' => a.2.2.symm.trans a'.2.2
theorem atL_wt (j : ℕ) (y : M.Hs) : ∑ u, ‖pj (atL j u) y‖ ^ 2 = ‖pj (fun b => M.acc b ∧ j ≤ M.dep b.1) y‖ ^ 2 := by
  rw [← (atL_orth j).norm_sum, pj_sum _ (p := atL j) fun _ _ _ _ _ a a' => a.2.2.symm.trans a'.2.2,
    pj_congr (q := fun b => M.acc b ∧ j ≤ M.dep b.1) fun b =>
      ⟨fun ⟨_, _, a⟩ => ⟨a.1, a.2.1⟩, fun a => ⟨_, mem_univ _, a.1, a.2, rfl⟩⟩]
theorem sumL (lv : M.Lev) (j : ℕ) (X : M.Item → M.Hs →ₗ[ℂ] M.Hs) (y : M.Hs) :
    ∑ u, ev (X u) (pj (atL j u) y) = ∑ u, if isLev j u then ev (X u) (pj (M.hasI u) y) else 0 :=
  Finset.sum_congr rfl fun u _ => by
    split_ifs with c
    · rw [atL_eq lv c]
    · simp [atL_zero c]
theorem prior_pick {α : Type} {p : Prog M.Hs M.Hs α} (w : ∀ x, p.wt x ≤ ‖x‖ ^ 2) (j : ℕ) :
    Prior (p.bind fun _ => pickL M j) :=
  ⟨fun x => by
    simp only [Prog.wt, Prog.ex_bind, pickL, Prog.ex_meas]
    exact le_trans (Prog.ex_mono _ _ fun a => (atL_orth j).sum_le _ _) (w x),
   fun ⟨a, u⟩ x => LinearMap.congr_fun (pj_mul_of' (p := atL j u) fun _ => atL_has) (p.K a x)⟩
theorem norm_split (p q : M.Bs → Prop) (y : M.Hs) :
    ‖pj p y‖ ^ 2 = ‖pj (fun b => p b ∧ q b) y‖ ^ 2 + ‖pj (fun b => p b ∧ ¬ q b) y‖ ^ 2 := by
  simp only [← (pj_proj _).ev_eq]; rw [pj_split p q, ev_add]

variable (hP : P.Hyp) (h : M.Hyp) (lv : M.Lev)
section ops
include hP
theorem Fb_pos (u : M.Item) : Pos (P.Fb u) := ((Pos.sum _ fun i _ => Fu_pos u i).smul hP.α_pos).add (Fo_pos u)
theorem Fge_pos (j : ℕ) : Pos (P.Fge j) := Pos.sum _ fun _ _ => Pos.sum _ fun u _ => Fb_pos hP u
include h
theorem Fb_pj (u : M.Item) (y : M.Hs) : ev (P.Fb u) (pj (M.hasI u) y) = ev (P.Fb u) y := by
  simp only [Fb, Fu, Fo, ev_add, ev_smul, ev_sum, ev_sandwich (pj_proj (M.hasI u)).sym, (pj_proj (M.hasI u)).ap]
  refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
  obtain rfl := (mem_filter.1 hl).2
  rw [ev_sandwich (pj_proj _).sym, ev_sandwich (pj_proj _).sym, own_pj h]
include lv
theorem ev_Fl (j : ℕ) (y : M.Hs) : ev (P.Fl j) y = ∑ u, ev (P.Fb u) (pj (atL j u) y) := by
  simp only [sumL lv, Fb_pj hP h]; rw [Fl, ev_sum, Finset.sum_filter]
theorem Fge_le (j : ℕ) (y : M.Hs) : ev (P.Fge (j + 1)) y ≤ M.d * ((M.r * P.α + 1) * ‖y‖ ^ 2) := by
  have a := hP.α_pos
  rw [Fge, ev_sum]
  refine (Finset.sum_le_card_nsmul _ _ ((M.r * P.α + 1) * ‖y‖ ^ 2) fun k _ => ?_).trans ?_
  · rw [ev_Fl hP h lv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((atL_orth k).sum_le univ y) (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have b := mul_le_mul_of_nonneg_left (hP.Fu_sum_le (u := u) h 0 (pj (atL k u) y)) a
    rw [Fb, ev_add, ev_smul, ev_sum, Finset.range_eq_Ico]
    linarith [hP.Fo_le (u := u) h (pj (atL k u) y)]
  · rw [nsmul_eq_mul, Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
theorem Fge_zero (φ : M.Hs) : ev (P.Fge 0) (pj M.acc φ) ≤ P.α * P.nameT1 φ + P.nameR2 φ := by
  refine le_trans ?_ (hP.Fb_sum h φ)
  simp only [Fge, ev_sum, ev_Fl hP h lv, sumL lv]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Module.End.mul_apply, pj_mul_of fun b hb => hb.1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left ((Fb_pos hP u).nonneg _) (Nat.cast_le_one.2 (Finset.card_le_one.2 fun j a j' a' => ?_))
  obtain ⟨b, a⟩ := (mem_filter.1 a).2
  obtain ⟨b', a'⟩ := (mem_filter.1 a').2
  exact (lv b b' a.1 a'.1 j a.2.1 j' a'.2.1 (a.2.2.trans a'.2.2.symm)).1
omit hP in
theorem blk_above {j j' : ℕ} (lt : j < j') {u u' : M.Item} (l : isLev j u) (l' : isLev j' u') {i : ℕ} (hi : i < M.rd u.1)
    (m : Ms M) (k : ℕ) : Blk u' k (pj (nP u i m)) := by
  intro p z X hz hp c
  by_cases e : ∃ b0, p b0
  swap; · rw [pj_false (not_exists.1 e)]; simp
  obtain ⟨b0, p0⟩ := e
  have a0 := atL_of lv l' (hp b0 p0).1
  have f : ∀ b, p b → atL j (M.item b0.1 j) b ∧ M.rc b.1 j = M.rc b0.1 j := fun b hb => by
    have a := atL_of lv l' (hp b hb).1
    have := (lv b b0 a.1 a0.1 j' a.2.1 j' a0.2.1 (a.2.2.trans a0.2.2.symm)).2 j lt
    exact ⟨⟨a.1, lt.le.trans a.2.1, this.1⟩, this.2⟩
  by_cases eu : M.item b0.1 j = u
  · refine block_comm (C := nxt u i (M.rc b0.1 j) = m.1) (q := fun b : M.Bs => b.2 (M.pt (M.rc b0.1 j) i) = m.2)
      (fun b hb => ?_) fun _ => c _ (fun e => ?_) m.2
    · obtain ⟨a, r⟩ := f b hb
      rw [eu] at a
      rw [nP, show M.ru u b.1 = M.rc b0.1 j by rw [← a.2.2, h.ru_item a.1 a.2.1, r]]
      exact and_iff_right (atL_has a)
    · rw [← e, h.low_pt _ _ 0 (Nat.zero_le _) (by rwa [← eu] at hi), ← a0.2.2] at hz
      have := h.ADistinct b0 a0.1 j (lt.le.trans a0.2.1) j' a0.2.1 hz
      omega
  · exact block_comm (C := False) (q := fun _ => True)
      (fun b hb => ⟨fun n => (eu ((f b hb).1.2.2.symm.trans (atL_of lv l n.1).2.2)).elim, fun k => k.1.elim⟩)
      fun _ => by rw [pj_true fun _ => trivial]; simp
theorem Fge_N {j : ℕ} {u : M.Item} (l : isLev j u) {i : ℕ} (hi : i < M.rd u.1) (m : Ms M) :
    Commute (pj (nP u i m)) (P.Fge (j + 1)) :=
  Commute.sum_right _ _ _ fun j' hj => Commute.sum_right _ _ _ fun u' hu =>
    have b := blk_above h lv (mem_Ico.1 hj).1 l (mem_filter.1 hu).2 hi m
    Commute.add_right (Commute.smul_right (Commute.sum_right _ _ _ fun k _ => hP.Fu_comm h (b k)) _) (hP.Fo_comm h (b _))
theorem Fge_P {j : ℕ} {u : M.Item} (l : isLev j u) : Commute (pj (M.hasI u)) (P.Fge (j + 1)) := by
  rw [show pj (M.hasI u) = ∑ m, pj (nP u 0 m) from ((hP.run_ok h True u).Nsum 0).symm]
  exact Commute.sum_left _ _ _ fun m _ => Fge_N hP h lv l (h.rd_pos _) m
omit lv in
theorem H_Up (o : Prop) (u : M.Item) (i : ℕ) (tb : ℕ → Tb M) (x : M.Hs) :
    ‖x‖ ^ 2 - ev (P.Up u) x ≤ ev ((P.run o u).H i tb) x := by
  have k := hP.run_ok h o u
  have a : ev (∑ ω ∈ (P.run o u).cov i tb, (P.run o u).V ω) x ≤ ev (P.Up u) x := by
    rw [Up, ev_sum, ev_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => (k.Vpos ω).nonneg x
  rw [Run.H, ev_add, ev_sub, ev_one]
  linarith [(Pos.sum (Ico i (P.run o u).r) fun j _ => k.Gpos j).nonneg x]
theorem md2_ok {ν : ℝ} (hν : 2 + (M.d + 1) * (M.r * P.α + 1) ≤ ν) (j : ℕ) : (P.md2 j).Ok P ν := by
  refine ⟨fun u i tb => ?_, fun u i tb x => ?_, fun u => ?_, fun u i hi m => ?_⟩ <;>
    have k := hP.run_ok h False u <;> simp only [md2] <;> split_ifs with c
  · refine ⟨(k.H_pos i tb).sym.add (((Pos.sum _ fun ω _ => k.Vpos ω).sym.sub sym_one).add (Fge_pos hP _).sym), fun x => ?_⟩
    simp only [ev_add, ev_sub, ev_one]
    linarith [H_Up hP h False u i tb x, (Fge_pos hP (j + 1)).nonneg x]
  · exact (k.H_pos i tb).add Pos.zero
  · have a : ev (P.Up u) x ≤ ‖x‖ ^ 2 := k.Vsub univ x
    have b := hP.H_le (u := u) (o := False) h i tb x
    simp only [ev_add, ev_sub, ev_one, Par.ν] at b ⊢
    linarith [Fge_le hP h lv j x, mul_le_mul_of_nonneg_right hν (sq_nonneg ‖x‖)]
  · have b := hP.H_le (u := u) (o := False) h i tb x
    simp only [add_zero, Par.ν] at b ⊢
    linarith [Fge_le hP h lv j x, mul_le_mul_of_nonneg_right hν (sq_nonneg ‖x‖), (Fge_pos hP (j + 1)).nonneg x]
  · exact ((Commute.sum_right _ _ _ fun ω _ => k.PV ω).sub_right (Commute.one_right _)).add_right (Fge_P hP h lv c)
  · simp
  · exact ((Commute.sum_right _ _ _ fun ω _ => k.NV i hi m ω).sub_right (Commute.one_right _)).add_right
      (Fge_N hP h lv c hi m)
  · simp
/-- Sorting labels: Π̄_j − Ē_j = Π̄_(j+1) − Ē°_(j+1). -/
theorem sort_labels (j : ℕ) (y : M.Hs) :
    P.Aj j y = ∑ u, ‖pj (atL (j + 1) u) y‖ ^ 2 - ∑ u, ev (P.Eo u) (pj (atL (j + 1) u) y) := by
  rw [Aj, Finset.sum_sub_distrib, atL_wt, atL_wt, sumL lv, sumL lv, hP.cancel_up h, hP.cancel_Eo h,
    norm_split _ fun b => j + 1 ≤ M.dep b.1,
    pj_congr (p := fun b : M.Bs => (M.acc b ∧ j ≤ M.dep b.1) ∧ j + 1 ≤ M.dep b.1) (q := fun b => M.acc b ∧ j + 1 ≤ M.dep b.1)
      fun b => ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, by omega⟩, k.2⟩⟩,
    pj_congr (p := fun b : M.Bs => (M.acc b ∧ j ≤ M.dep b.1) ∧ ¬ j + 1 ≤ M.dep b.1)
      (q := fun b => M.acc b ∧ isLev j (M.item b.1 (M.dep b.1))) fun b =>
      ⟨fun k => ⟨k.1.1, b, k.1.1, k.1.2, by rw [show j = M.dep b.1 by omega]⟩, fun ⟨ac, b', a⟩ => by
        have := (lv b' b a.1 ac j a.2.1 _ le_rfl a.2.2).1
        exact ⟨⟨ac, by omega⟩, by omega⟩⟩,
    Finset.sum_congr rfl (g := fun l => if isLev (j + 1) (M.owner l) then ev (P.El l) y else 0) fun l _ => ?_]
  · ring
  by_cases e : ∃ b, M.hasO l b
  swap; · rw [← hP.El_sand, pj_false (not_exists.1 e)]; simp
  obtain ⟨b, ac, k, hk, nd, rfl⟩ := e
  refine if_congr ?_ rfl rfl
  rw [h.owner_rl nd]
  have ch : ∀ k < M.dep b.1, M.child (.inl (M.rl b.1 (k + 1))) = M.item b.1 k := fun k hk => by
    have c := (h.lab_spec ac k).2
    rwa [Data.lab, if_pos hk] at c
  constructor
  · rintro ⟨⟨b', a⟩, kd⟩
    cases k with
    | zero => exact absurd kd (h.ABot b ac ((h.ALeaf b ac).1 nd))
    | succ k =>
      obtain rfl := (lv b' b a.1 ac j a.2.1 k (by omega) (a.2.2.trans (ch k hk))).1
      exact ⟨b, ac, hk, rfl⟩
  · rintro ⟨b', a⟩
    obtain rfl := (lv b' b a.1 ac _ a.2.1 k hk a.2.2).1
    exact ⟨⟨b, ac, by omega, (ch j hk).symm⟩, (h.AEnt b ac j hk).1⟩
end ops
end Par

end QuantumRewinding.WideBottomModel
