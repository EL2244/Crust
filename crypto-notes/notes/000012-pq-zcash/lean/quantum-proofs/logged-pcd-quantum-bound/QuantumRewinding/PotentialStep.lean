import QuantumRewinding.SupplyInvariance
/-! The potential step and the last step for the run of an item. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem pj_fix_iff {B : Type} [Fintype B] {p : B → Prop} {x : Reg B ℂ} : pj p x = x ↔ ∀ b, x b ≠ 0 → p b := by
  constructor
  · intro h b hb; by_contra c; exact hb (by rw [← h, pj_ap, if_neg c])
  · intro h; ext b; rw [pj_ap]; split_ifs with c
    · rfl
    · by_contra ne; exact c (h b fun e => ne e.symm)
theorem pj_support {B : Type} [Fintype B] {p : B → Prop} {x : Reg B ℂ} (h : pj p x ≠ 0) : ∃ b, x b ≠ 0 ∧ p b := by
  by_contra c; push Not at c
  refine h ?_; ext b; rw [pj_ap]; split_ifs with k
  · by_contra ne; exact c b ne k
  · rfl
theorem pj_le_or' {B : Type} [Fintype B] {p q r : B → Prop} (x : Reg B ℂ) (h : ∀ b, x b ≠ 0 → p b → q b ∨ r b) :
    ‖pj p x‖ ^ 2 ≤ ‖pj q x‖ ^ 2 + ‖pj r x‖ ^ 2 := by
  have e : pj p x = pj (fun b => p b ∧ x b ≠ 0) x := by
    rw [← pj_mul, Module.End.mul_apply, pj_fix_iff.2 fun _ hb => hb]
  rw [e]; exact pj_le_or (fun b hb => h b hb.2 hb.1) x

namespace Par
open Classical
variable {M : Data} {P : Par M} {u : M.Item}
theorem K_facts {i : ℕ} {ms : ℕ → Ms M} {x : M.Hs} (hx : x ∈ (P.run u).𝒦 i ms) {b : M.Bs} (hb : x b ≠ 0) :
    M.hasI u b ∧ ∀ k < i, nP u k (ms k) b := ⟨pj_fix_iff.1 hx.1 b hb, fun k hk => pj_fix_iff.1 (hx.2 k hk) b hb⟩
theorem cur_eq (h : M.Hyp) {i : ℕ} {ms : ℕ → Ms M} {b : M.Bs} (f : M.hasI u b ∧ ∀ k < i, nP u k (ms k) b) :
    ∀ k ≤ i, k < M.rd u.1 → cur u ms k = M.pt (M.ru u b.1) k
  | 0, _, _ => (h.hasI_ru f.1).choose_spec.2.2.2.symm
  | k + 1, a, c => by rw [cur, ← (f.2 k a).2.1, nxt, if_pos c]; rfl
theorem cur_update (ms : ℕ → Ms M) (i : ℕ) (m : Ms M) : ∀ k ≤ i, cur u (Function.update ms i m) k = cur u ms k
  | 0, _ => rfl
  | k + 1, a => by rw [cur, cur, Function.update_of_ne (by omega)]
theorem Hyp.V_support (hP : P.Hyp) (h : M.Hyp) {ω : Sup M} {x : M.Hs} (ne : (P.run u).V ω x ≠ 0) :
    M.child (labS ω) = u ∧ M.Check (M.recL (labS ω)) (bodyS ω) ∧ ∃ b, x b ≠ 0 ∧ M.hasL (labS ω) b := by
  rw [hP.Vc_eq] at ne
  split_ifs at ne with c
  swap; · exact absurd rfl ne
  have q : P.Q ω ≠ 0 := fun e => ne (by rw [e, Prog.pull, blk_zero]; simp)
  obtain ⟨b, hb⟩ := pj_support (p := M.hasL (labS ω)) (x := x) fun e => ne (by
    rw [← pull_sand _ (hP.Q_proj ω), Module.End.mul_apply, e, map_zero])
  refine ⟨c, ?_, b, hb⟩
  rcases ω with ⟨l, Ω⟩ | ⟨t, β⟩
  · refine h.valid_check _ l.1.2.1 _ _ _ ?_ (h.hasL_owner hb.2).2.2.2.1
    by_contra v; exact q (if_neg v)
  · by_contra v
    refine q ((congrArg blk (funext fun _ => pj_false fun b' k => v ?_)).trans blk_zero)
    obtain ⟨⟨ac, j, hj, e⟩, rfl⟩ := k
    unfold Data.lab at e; split_ifs at e with l
    obtain rfl : j = M.dep b'.1 := by omega
    obtain rfl := Sum.inr.inj e
    exact h.ACheck b' ac
theorem eta_nonneg (h : M.Hyp) (C : ℕ) : 0 ≤ eta M.K C := by
  have : (4 : ℝ) ≤ Fintype.card M.K := by exact_mod_cast h.card
  exact add_nonneg (by positivity) (div_nonneg two_pos.le (by linarith))

/-- The test-site bound at the one site that remains. -/
theorem Hyp.step_test (hP : P.Hyp) (h : M.Hyp) {i : ℕ} {z : M.Pt} (h1 : M.lvl z = i) (h2 : M.low z 0 = u.1)
    {S : Finset M.Val} (hS : ((M.ok z ∩ S).card : ℝ) ≤ M.eps z * (M.ok z).card) {x : M.Hs} (hx : pj (M.hasI u) x = x) :
    ‖pj (fun b : M.Bs => b.2 z ∈ S ∧ M.acc b ∧ M.showT (z, u.2.1) b.1) x‖ ^ 2 ≤ P.α * ev (P.Fu u i) x := by
  have t := hP.τT_pos h z
  have a := bad_challenge (hP.diag z) z (h.ok_ne z) S t hS (fun b => M.acc b ∧ M.showT (z, u.2.1) b.1) x
  rw [pj_mul, (pj_proj _).ev_eq, ev_smul] at a
  have f := ((P.f z).ft_bounds (pj_proj fun b : M.Bs => M.acc b ∧ M.showT (z, u.2.1) b.1) (avg_proj z (h.ok_ne z)) t
    (hP.testT z) x).1
  have g : ev (P.FT (z, u.2.1)) x ≤ ev (P.Fu u i) x := by
    rw [Fu, ev_sum]
    simp only [ev_sandwich (pj_proj (M.hasI u)).sym, hx]
    exact Finset.single_le_sum (f := fun z => ev (P.FT (z, u.2.1)) x) (fun z _ => ((P.f _).ft_pos _ _).nonneg x)
      (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
  have c : 1 + M.eps z / P.τT z ≤ P.α := by
    have := hP.εh z
    rw [α, τT, div_div_eq_mul_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hP.τ0.le)
  exact a.trans (mul_le_mul c (f.trans g) (((P.f _).filt_pos (pj_proj _) (avg_proj z (h.ok_ne z)) t).nonneg x) hP.α_pos)
/-- The read-site bound summed over the labels at z owned by u. -/
theorem Hyp.step_read (hP : P.Hyp) (h : M.Hyp) {z : M.Pt} {Ω : Fin M.k → M.K} (hΩ : Ω ∈ M.valid z u.2.1 u.2.2) (x : M.Hs) :
    ‖pj (fun b : M.Bs => ∃ l ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z,
      ysym u b = (b.2 z).1 ⬝ᵥ Ω ∧ M.hasL (.inl l) b) x‖ ^ 2 ≤ ev (P.Own u) x + eta M.K P.C * ‖x‖ ^ 2 := by
  have uq : ∀ l ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z,
      ∀ l' ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z, ∀ b, M.hasL (.inl l) b → M.hasL (.inl l') b → l = l' :=
    fun l a l' a' b k k' => h.owner_uniq k k' ((mem_filter.1 a).2.1.trans (mem_filter.1 a').2.1.symm)
  rw [← (pj_proj _).ev_eq, ← pj_sum _ fun l a l' a' b k k' => uq l a l' a' b k.2 k'.2, ev_sum]
  have one : ∀ l ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z,
      ev (pj fun b : M.Bs => ysym u b = (b.2 z).1 ⬝ᵥ Ω ∧ M.hasL (.inl l) b) x ≤
      ev (P.El l + pj (M.hasL (.inl l)) * P.FR l.1 * pj (M.hasL (.inl l))) x
        + eta M.K P.C * ev (pj (M.hasL (.inl l))) x := fun l hl => by
    obtain ⟨rfl, rfl⟩ := (mem_filter.1 hl).2
    have t := hP.τR_pos h l.1.1
    have r := read_ineq (hP.diag l.1.1) hP.char (le_trans (by norm_num) h.card) (ysym (M.owner l))
      (q := fun b => M.acc b ∧ M.showR l.1 b.1) (fun b (hb : M.hasL (.inl l) b) => ⟨hb.1, (h.hasL_owner hb).2.2.1⟩)
      l.1.1 (h.ok_ne l.1.1) (h.ok_a l.1.1) hΩ t (hP.srch _) x
    have f := ((P.f l.1.1).ft_bounds (pj_proj fun b : M.Bs => M.acc b ∧ M.showR l.1 b.1) (avg_proj l.1.1 (h.ok_ne l.1.1)) t
      (hP.testR _) (pj (M.hasL (.inl l)) x)).1
    rw [pj_mul, ev_add, ev_add, ev_smul, ev_sandwich (pj_proj _).sym] at r
    rw [ev_add, ev_sandwich (pj_proj _).sym]
    exact r.trans (add_le_add (add_le_add le_rfl f) le_rfl)
  refine (Finset.sum_le_sum one).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ev_sum _ fun l => pj (M.hasL (.inl l)), pj_sum _ uq,
    (pj_proj _).ev_eq, Own, ev_sum]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2.1⟩)
    fun l _ _ => ((hP.El_pos l).add (((P.f _).ft_pos _ _).sandwich (pj_proj _).sym)).nonneg x)
    (mul_le_mul_of_nonneg_left ((pj_proj _).le x) (eta_nonneg h _))

theorem nP_uniq {i : ℕ} {m m' : Ms M} {b : M.Bs} (a : nP u i m b) (a' : nP u i m' b) : m = m' :=
  Prod.ext (a.2.1.symm.trans a'.2.1) (a.2.2.symm.trans a'.2.2)

/-- D_i ≼ αF_(u,i) + 1_(i=i°)(E° + F° + η) on K_i. -/
theorem Hyp.step (hP : P.Hyp) (h : M.Hyp) {i : ℕ} (hi : i < M.rd u.1) (tb : ℕ → Tb M) (ms : ℕ → Ms M) {x : M.Hs}
    (hx : x ∈ (P.run u).𝒦 i ms) :
    ∑ m ∈ univ.filter fun m => (P.run u).bad i tb (Function.update ms i m), ‖(P.run u).N i m x‖ ^ 2
      ≤ ev ((P.run u).G i) x + (P.run u).η i * ‖x‖ ^ 2 := by
  by_cases x0 : x = 0
  · simp [x0]
  obtain ⟨b0, hb0, -⟩ := pj_support (p := M.hasI u) (x := x) (by rw [show pj (M.hasI u) x = x from hx.1]; exact x0)
  have ez : ∀ b, x b ≠ 0 → M.pt (M.ru u b.1) i = cur u ms i := fun b hb => (cur_eq h (K_facts hx hb) i le_rfl hi).symm
  set z := cur u ms i with hz
  obtain ⟨_, _, _, _, p0⟩ := h.hasI_ru (K_facts hx hb0).1
  have h1 : M.lvl z = i := by rw [← ez b0 hb0, h.lvl_pt _ _ (by rwa [p0])]
  have h2 : M.low z 0 = u.1 := by rw [← ez b0 hb0, h.low_pt _ _ _ (Nat.zero_le _) (by rwa [p0]), p0]
  set Ω := M.Om z u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms) with hΩ
  have t1 := hP.step_test h h1 h2 (h.B_dens z u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms)) hx.1
  have s : ∑ m ∈ univ.filter fun m => (P.run u).bad i tb (Function.update ms i m), ‖(P.run u).N i m x‖ ^ 2
      = ‖pj (fun b => ∃ m ∈ univ.filter fun m => (P.run u).bad i tb (Function.update ms i m), nP u i m b) x‖ ^ 2 := by
    rw [← pj_sum _ (p := nP u i) fun m _ m' _ b => nP_uniq, (pj_orth (p := nP u i) fun m m' b => nP_uniq).norm_sum]; rfl
  rw [s]
  refine (pj_le_or' (r := fun b => ((M.node u.1 ∧ i = M.io u.1) ∧ Ω ∈ M.valid z u.2.1 u.2.2) ∧
    ∃ l ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z,
      ysym u b = (b.2 z).1 ⬝ᵥ Ω ∧ M.hasL (.inl l) b) x fun b hb ⟨m, hm, n⟩ => ?_).trans
    ((add_le_add t1 ?_).trans (le_of_eq (b := ev ((P.α : ℂ) • P.Fu u i + if M.node u.1 ∧ i = M.io u.1 then P.Own u else 0) x
      + (if M.node u.1 ∧ i = M.io u.1 then eta M.K P.C else 0) * ‖x‖ ^ 2) (by rw [ev_add, ev_smul, add_assoc])))
  swap
  · have bd : badAt u i _ _ _ _ _ := (mem_filter.1 hm).2.2
    have c : ∀ j < M.lvl z, chs (Function.update ms i m) j = chs ms j := fun j hj => by
      rw [chs, chs, Function.update_of_ne (by omega)]
    have c2 : chs (Function.update ms i m) i = b.2 z := by rw [chs, Function.update_self, ← n.2.2, ez b hb]
    rw [cur_update ms i m i le_rfl, ← hz, h.B_loc z _ _ _ _ _ _ _ (fun _ _ => rfl) c,
      h.Om_loc z _ _ _ _ _ _ _ (fun _ _ => rfl) c, c2, ← hΩ] at bd
    obtain ⟨j, hj, e, r, p⟩ := h.hasI_ru n.1
    rcases bd with bd | ⟨nd, rfl, v, sy⟩
    · exact Or.inl ⟨bd, n.1.1, j, hj, i, by rwa [← r, p], by rw [← r, ez b hb, ← e]; rfl⟩
    · rw [cur, Function.update_self, ← n.2.1, nxt, if_pos (h.io_lt _ nd)] at sy
      cases j with
      | zero => exact absurd (by rwa [← r, p]) (h.ALeaf b n.1.1)
      | succ j =>
        exact Or.inr ⟨⟨⟨nd, rfl⟩, v⟩, M.rl b.1 j, mem_filter.2 ⟨mem_univ _, (h.owner_rl n.1.1 hj).trans e, by
          rw [← ez b hb, ← p, r]; rfl⟩, sy, Data.hasL_inl.2 ⟨n.1.1, j, hj, rfl⟩⟩
  · by_cases c : (M.node u.1 ∧ i = M.io u.1) ∧ Ω ∈ M.valid z u.2.1 u.2.2
    · rw [if_pos c.1, if_pos c.1, pj_congr fun b => and_iff_right c]; exact hP.step_read h c.2 x
    · rw [pj_false fun b hb => c hb.1, LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero]
      split_ifs
      · exact add_nonneg ((hP.Own_pos u).nonneg x) (mul_nonneg (eta_nonneg h _) (sq_nonneg _))
      · simp
end Par

end QuantumRewinding
