import QuantumRewinding.WiderOperators
/-! Potential step, end step and energy bounds in the wider model. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding.WideBottomModel

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace Par
open Classical
variable {M : Data} {P : Par M} {u : M.Item} {o : Prop}
theorem K_facts {i : ℕ} {ms : ℕ → Ms M} {x : M.Hs} (hx : x ∈ (P.run o u).𝒦 i ms) {b : M.Bs} (hb : x b ≠ 0) :
    M.hasI u b ∧ ∀ k < i, nP u k (ms k) b := ⟨pj_fix_iff.1 hx.1 b hb, fun k hk => pj_fix_iff.1 (hx.2 k hk) b hb⟩
theorem cur_eq (h : M.Hyp) {i : ℕ} {ms : ℕ → Ms M} {b : M.Bs} (f : M.hasI u b ∧ ∀ k < i, nP u k (ms k) b) :
    ∀ k ≤ i, k < M.rd u.1 → cur u ms k = M.pt (M.ru u b.1) k
  | 0, _, _ => (h.hasI_ru f.1).choose_spec.2.2.2.symm
  | k + 1, a, c => by rw [cur, ← (f.2 k a).2.1, nxt, if_pos c]; rfl
theorem cur_update (ms : ℕ → Ms M) (i : ℕ) (m : Ms M) : ∀ k ≤ i, cur u (Function.update ms i m) k = cur u ms k
  | 0, _ => rfl
  | k + 1, a => by rw [cur, cur, Function.update_of_ne (by omega)]
theorem Hyp.V_support (hP : P.Hyp) (h : M.Hyp) {ω : Sup M} {x : M.Hs} (ne : (P.run o u).V ω x ≠ 0) :
    M.child (labS ω) = u ∧ M.Check (M.recL (labS ω)) (bodyS ω) ∧ ∃ b, x b ≠ 0 ∧ M.hasL (labS ω) b := by
  rw [hP.Vc_eq] at ne
  split_ifs at ne with c
  swap; · exact absurd rfl ne
  have q : P.Q ω ≠ 0 := fun e => ne (by rw [e, Prog.pull, blk_zero]; simp)
  obtain ⟨b, hb⟩ := pj_support (p := M.hasL (labS ω)) (x := x) fun e => ne (by
    rw [← pull_sand _ (hP.Q_proj ω), Module.End.mul_apply, e, map_zero])
  refine ⟨c, ?_, b, hb⟩
  rcases ω with ⟨l, Ω⟩ | ⟨t, β⟩
  · refine h.valid_check _ l.1.2.1 _ _ _ ?_ (h.hasL_iff.1 hb.2).1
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
      ysym u b = (b.2 z).1 ⬝ᵥ Ω ∧ M.hasO l b) x‖ ^ 2 ≤ ev (P.Own u) x + eta M.K P.C * ‖x‖ ^ 2 := by
  have uq : ∀ l ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z,
      ∀ l' ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z, ∀ b, M.hasO l b → M.hasO l' b → l = l' :=
    fun l a l' a' b k k' => h.owner_uniq k k' (congrArg _ ((mem_filter.1 a).2.1.trans (mem_filter.1 a').2.1.symm))
  rw [← (pj_proj _).ev_eq, ← pj_sum _ fun l a l' a' b k k' => uq l a l' a' b k.2 k'.2, ev_sum]
  have one : ∀ l ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z,
      ev (pj fun b : M.Bs => ysym u b = (b.2 z).1 ⬝ᵥ Ω ∧ M.hasO l b) x ≤
      ev (P.El l + pj (M.hasO l) * P.FR l.1 * pj (M.hasO l)) x
        + eta M.K P.C * ev (pj (M.hasO l)) x := fun l hl => by
    obtain ⟨rfl, rfl⟩ := (mem_filter.1 hl).2
    have t := hP.τR_pos h l.1.1
    have r := read_ineq (hP.diag l.1.1) hP.char (le_trans (by norm_num) h.card) (ysym (M.owner l))
      (q := fun b => M.acc b ∧ M.showR l.1 b.1) (fun b (hb : M.hasO l b) => ⟨hb.1, (h.hasO_owner hb).2.2⟩)
      l.1.1 (h.ok_ne l.1.1) (h.ok_a l.1.1) hΩ t (hP.srch _) x
    have f := ((P.f l.1.1).ft_bounds (pj_proj fun b : M.Bs => M.acc b ∧ M.showR l.1 b.1) (avg_proj l.1.1 (h.ok_ne l.1.1)) t
      (hP.testR _) (pj (M.hasO l) x)).1
    rw [pj_mul, ev_add, ev_add, ev_smul, ev_sandwich (pj_proj _).sym] at r
    rw [ev_add, ev_sandwich (pj_proj _).sym]
    exact r.trans (add_le_add (add_le_add le_rfl f) le_rfl)
  refine (Finset.sum_le_sum one).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ev_sum _ fun l => pj (M.hasO l), pj_sum _ uq,
    (pj_proj _).ev_eq, Own, Eo, Fo, ← Finset.sum_add_distrib, ev_sum]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2.1⟩)
    fun l _ _ => ((hP.El_pos l).add (((P.f _).ft_pos _ _).sandwich (pj_proj _).sym)).nonneg x)
    (mul_le_mul_of_nonneg_left ((pj_proj _).le x) (eta_nonneg h _))

theorem nP_uniq {i : ℕ} {m m' : Ms M} {b : M.Bs} (a : nP u i m b) (a' : nP u i m' b) : m = m' :=
  Prod.ext (a.2.1.symm.trans a'.2.1) (a.2.2.symm.trans a'.2.2)

/-- D_i ≼ αF_(u,i) + 1_(i=i°)(E° + F° + η) on K_i. -/
theorem Hyp.step (hP : P.Hyp) (h : M.Hyp) {i : ℕ} (hi : i < M.rd u.1) (tb : ℕ → Tb M) (ms : ℕ → Ms M) {x : M.Hs}
    (hx : x ∈ (P.run o u).𝒦 i ms) :
    ∑ m ∈ univ.filter fun m => (P.run o u).bad i tb (Function.update ms i m), ‖(P.run o u).N i m x‖ ^ 2
      ≤ ev ((P.run o u).G i) x + (P.run o u).η i * ‖x‖ ^ 2 := by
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
  have s : ∑ m ∈ univ.filter fun m => (P.run o u).bad i tb (Function.update ms i m), ‖(P.run o u).N i m x‖ ^ 2
      = ‖pj (fun b => ∃ m ∈ univ.filter fun m => (P.run o u).bad i tb (Function.update ms i m), nP u i m b) x‖ ^ 2 := by
    rw [← pj_sum _ (p := nP u i) fun m _ m' _ b => nP_uniq, (pj_orth (p := nP u i) fun m m' b => nP_uniq).norm_sum]; rfl
  rw [s]
  refine (pj_le_or' (r := fun b => (((o ∧ M.node u.1) ∧ i = M.io u.1) ∧ Ω ∈ M.valid z u.2.1 u.2.2) ∧
    ∃ l ∈ univ.filter fun l : M.RL => M.owner l = u ∧ l.1.1 = z,
      ysym u b = (b.2 z).1 ⬝ᵥ Ω ∧ M.hasO l b) x fun b hb ⟨m, hm, n⟩ => ?_).trans
    ((add_le_add t1 ?_).trans (le_of_eq (b := ev ((P.α : ℂ) • P.Fu u i + if (o ∧ M.node u.1) ∧ i = M.io u.1 then P.Own u else 0) x
      + (if (o ∧ M.node u.1) ∧ i = M.io u.1 then eta M.K P.C else 0) * ‖x‖ ^ 2) (by rw [ev_add, ev_smul, add_assoc])))
  swap
  · have bd : badAt o u i _ _ _ _ _ := (mem_filter.1 hm).2.2
    have c : ∀ j < M.lvl z, chs (Function.update ms i m) j = chs ms j := fun j hj => by
      rw [chs, chs, Function.update_of_ne (by omega)]
    have c2 : chs (Function.update ms i m) i = b.2 z := by rw [chs, Function.update_self, ← n.2.2, ez b hb]
    rw [cur_update ms i m i le_rfl, ← hz, h.B_loc z _ _ _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) c,
      h.Om_loc z _ _ _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) c, c2, ← hΩ] at bd
    obtain ⟨j, hj, e, r, p⟩ := h.hasI_ru n.1
    rcases bd with bd | ⟨nd, rfl, v, sy⟩
    · exact Or.inl ⟨bd, n.1.1, j, hj, i, by rwa [← r, p], by rw [← r, ez b hb, ← e]; rfl⟩
    · rw [cur, Function.update_self, ← n.2.1, nxt, if_pos (h.io_lt _ nd.2)] at sy
      have nd' : M.node (M.pt (M.rc b.1 j) 0) := by rw [← r, p]; exact nd.2
      exact Or.inr ⟨⟨⟨nd, rfl⟩, v⟩, M.rl b.1 j, mem_filter.2 ⟨mem_univ _, (h.owner_rl nd').trans e, by
          rw [← ez b hb, ← p, r]; rfl⟩, sy, n.1.1, j, hj, nd', rfl⟩
  · by_cases c : ((o ∧ M.node u.1) ∧ i = M.io u.1) ∧ Ω ∈ M.valid z u.2.1 u.2.2
    · rw [if_pos c.1, if_pos c.1, pj_congr fun b => and_iff_right c]; exact hP.step_read h c.2 x
    · rw [pj_false fun b hb => c hb.1, LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero]
      split_ifs
      · exact add_nonneg ((hP.Own_pos u).nonneg x) (mul_nonneg (eta_nonneg h _) (sq_nonneg _))
      · simp
end Par

namespace Par
open Classical
variable {M : Data} {P : Par M} {u : M.Item} {o : Prop}
theorem opens_none (i : ℕ) (ω : Sup M) : none ∈ opens i ω := mem_insert_self _ _
/-- End: a body that agrees with the table makes the pair good. -/
theorem Hyp.fin (hP : P.Hyp) (h : M.Hyp) (tb : ℕ → Tb M) (ms : ℕ → Ms M)
    (nb : ∀ k < M.rd u.1, ¬ (P.run o u).bad k tb ms) {x : M.Hs} (hx : x ∈ (P.run o u).𝒦 (M.rd u.1) ms) (ω : Sup M)
    (ag : ∀ k < M.rd u.1, (P.run o u).agree k (tb k) ω) (ne : (P.run o u).V ω x ≠ 0) :
    ¬ (o ∧ M.node u.1) ∧ Good u tb ms := by
  obtain ⟨c, ck, b, hb, hl⟩ := hP.V_support h ne
  have f := K_facts hx hb
  have eρ : M.ru u b.1 = M.recL (labS ω) := c ▸ (h.hasL_child hl).2
  obtain ⟨j, hj, e, r, p⟩ := h.hasI_ru f.1
  have r0 := h.rd_pos u.1
  have cu := fun k hk => cur_eq h f k (le_of_lt hk) hk
  have em : ∀ k < M.rd u.1, M.msg (bodyS ω) k = msgs tb k := fun k hk => by
    rw [msgs, ag k hk none (opens_none k ω)]; rfl
  rw [← eρ] at ck
  have nb' : ∀ k < M.rd u.1, ¬ badAt o u k (M.pt (M.ru u b.1) k) (cur u ms (k + 1)) (chs ms k)
      (M.B (M.pt (M.ru u b.1) k) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms))
      (M.Om (M.pt (M.ru u b.1) k) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms)) := fun k hk a =>
    nb k hk ⟨by rw [cu k hk, h.lvl_pt _ _ (by rwa [p])], by rwa [cu k hk]⟩
  have g : M.good (M.ru u b.1) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms) := by
    refine ⟨fun i hi a => nb' i (by rwa [← p]) (Or.inl a), h.check_dn _ _ _ _ ck (by rwa [p]) (fun i hi q hq => ?_),
      h.fits_loc _ _ _ _ _ (fun i hi => (f.2 i (by rwa [← p])).2.2) ?_⟩
    · rw [cols, ag i (by rwa [← p]) (some q) (by simpa [opens, ← eρ] using hq)]; rfl
    · have := h.AFits b f.1.1 j hj
      rw [r, ← e]; exact this
  refine ⟨fun nd => ?_, by rw [← em 0 r0, h.check_dg _ _ ck, p], _, p, cu, g⟩
  have N := h.N _ _ _ _ _ _ (by rw [p]; exact nd.2) g
  have io := h.io_lt _ nd.2
  rw [p] at N
  exact nb' (M.io u.1) (by omega) (Or.inr ⟨nd, rfl, N.1, by rw [cu _ io]; exact N.2⟩)
theorem Good.wit (h : M.Hyp) {tb : ℕ → Tb M} {ms : ℕ → Ms M} (g : Good u tb ms) (nd : ¬ M.node u.1) : wit u tb ms := by
  obtain ⟨a, ρ, p, cu, g⟩ := g
  have L := h.L _ _ _ _ _ _ (by rwa [p]) g
  have r0 := h.rd_pos u.1
  rw [p] at L
  exact ⟨nd, a, by rwa [cu _ (by omega)]⟩

theorem Hyp.V_comm (hP : P.Hyp) (ω : Sup M) {D : M.Hs →ₗ[ℂ] M.Hs} (c : M.child (labS ω) = u →
    D * (pj (M.hasL (labS ω)) * (P.rdP (labS ω)).pull (P.Q ω) * pj (M.hasL (labS ω)))
      = (pj (M.hasL (labS ω)) * (P.rdP (labS ω)).pull (P.Q ω) * pj (M.hasL (labS ω))) * D) :
    D * (P.run o u).V ω = (P.run o u).V ω * D := by
  rw [hP.Vc_eq]; split_ifs with k
  · have := c k; rwa [pull_sand _ (hP.Q_proj ω)] at this
  · simp

theorem Hyp.run_ok (hP : P.Hyp) (h : M.Hyp) (o : Prop) (u : M.Item) : (P.run o u).Ok where
  Vpos ω := X_pos (hP.V_orth.proj ω)
  Vle x := by
    rw [ev_sum, ev_one]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) ((hP.V_orth.sum_le univ _).trans (hP.J_con h u x))
    exact (ev_conj _ _ _).trans ((hP.V_orth.proj ω).ev_eq _)
  Gpos := hP.G_pos u
  η0 i := by
    show 0 ≤ ite _ _ _
    split_ifs; exacts [eta_nonneg h _, le_rfl]
  North i := pj_orth fun m m' b => nP_uniq
  Nsum i := (pj_sum univ (p := nP u i) fun m _ m' _ b => nP_uniq).trans
    (pj_congr fun b => ⟨fun ⟨_, _, k⟩ => k.1, fun k => ⟨(_, _), mem_univ _, k, rfl, rfl⟩⟩)
  NN i j m m' := pj_comm _ _
  NV i hi m ω := hP.V_comm ω fun c => by
    refine block_comm (C := nxt u i (M.recL (labS ω)) = m.1) (q := fun b : M.Bs => b.2 (M.pt (M.recL (labS ω)) i) = m.2)
      (fun b hb => ?_) fun ⟨b, hb⟩ => ?_
    · have k := h.hasL_child hb
      rw [c] at k
      rw [nP, k.2]; exact and_iff_right k.1
    · have k := h.hasL_child hb
      rw [c] at k
      obtain ⟨_, _, _, _, p⟩ := h.hasI_ru k.1
      have hz : ∀ l', labS ω = .inl l' → M.pt (M.recL (labS ω)) i ≠ l'.1.1 := fun l' e e' => by
        refine h.hasL_ne (e ▸ hb) ?_
        rw [← e, c, ← p, ← h.low_pt _ i 0 (Nat.zero_le _) (by rw [p]; exact hi), k.2, e']; rfl
      exact hP.pull_cv _ hz _ (hP.Q_comm ω hz _)
  NG i j m ij jr := hP.G_comm h u j fun p z X _ hp c => N_block h ij jr m hp c
  PV ω := hP.V_comm ω fun c => P_block (fun b hb => c ▸ (h.hasL_child hb).1) _
  PG j := hP.G_comm h u j fun p z X _ hp _ => P_block (fun b hb => (hp b hb).1) X
  cut0 i hi ms x hx ω n := by
    by_contra ne
    obtain ⟨c, ck, b, hb, hl⟩ := hP.V_support h ne
    exact n ⟨c, ck, by rw [cur_eq h (K_facts hx hb) i le_rfl hi, ← (h.hasL_child hl).2, c]⟩
  loc k i tb ms t m ki := by
    have e1 : ∀ j ≤ k, cols (Function.update tb i t) j = cols tb j := fun j hj => funext fun p => by
      rw [cols, cols, Function.update_of_ne (by omega)]
    have e2 : ∀ j ≤ k, msgs (Function.update tb i t) j = msgs tb j := fun j hj => by
      rw [msgs, msgs, Function.update_of_ne (by omega)]
    have e3 : ∀ j ≤ k, chs (Function.update ms i m) j = chs ms j := fun j hj => by
      rw [chs, chs, Function.update_of_ne (by omega)]
    simp only [run, cur_update ms i m k ki.le, cur_update ms i m (k + 1) ki, e3 k le_rfl]
    refine and_congr_right fun l => ?_
    rw [h.B_loc _ _ _ _ _ _ _ _ _ (fun j hj => e1 j (l ▸ hj)) (fun j hj => e2 j (l ▸ hj)) (fun j hj => e3 j (l ▸ hj.le)),
      h.Om_loc _ _ _ _ _ _ _ _ _ (fun j hj => e1 j (l ▸ hj)) (fun j hj => e2 j (l ▸ hj)) (fun j hj => e3 j (l ▸ hj.le))]
  step i hi tb ms x hx := hP.step h hi tb ms hx
  fin tb ms nb x hx ω := hP.fin h tb ms nb hx ω

theorem Hyp.El_le (hP : P.Hyp) (l : M.RL) (x : M.Hs) : ev (P.El l) x ≤ ‖pj (M.hasO l) x‖ ^ 2 := by
  rw [El, Prog.ev_pull, ← readP_wt (ysym (M.owner l)) _ l.1.1 (M.valid l.1.1 l.1.2.1 l.2.1) (C := P.C) (hP.diag l.1.1) hP.char (hP.npos l.1.1)]
  exact Prog.ex_mono _ _ fun a => by rw [(hP.Y_proj l).ev_eq]; exact (hP.Y_proj l).le _
theorem sum_pj_le {ι B : Type} [Fintype B] (s : Finset ι) {p : ι → B → Prop}
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ b, p i b → p j b → i = j) (x : Reg B ℂ) : ∑ i ∈ s, ‖pj (p i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  simp only [← (pj_proj _).ev_eq]
  rw [← ev_sum, pj_sum s h, (pj_proj _).ev_eq]; exact (pj_proj _).le x
theorem Hyp.Fu_le (hP : P.Hyp) (h : M.Hyp) (i : ℕ) (x : M.Hs) : ev (P.Fu u i) x ≤ ‖x‖ ^ 2 := by
  rw [Fu, ev_sum]
  refine le_trans (Finset.sum_le_sum fun z _ => ?_) (sum_pj_le _
    (p := fun z b => M.hasI u b ∧ M.acc b ∧ M.showT (z, u.2.1) b.1) (fun z a z' a' b k k' => ?_) x)
  · rw [FT_sand, ev_sandwich (pj_proj _).sym]
    exact ((P.f _).ft_le (pj_proj _) (avg_proj z (h.ok_ne z)) (hP.testT z).pos.le _ _).trans ((pj_proj _).le _)
  · have a := (mem_filter.1 a).2
    have a' := (mem_filter.1 a').2
    rw [← site_pt h k.1 k.2.2 a.2, a.1, ← a'.1, site_pt h k'.1 k'.2.2 a'.2]
theorem own_sum (h : M.Hyp) (x : M.Hs) : ∑ l ∈ univ.filter fun l => M.owner l = u, ‖pj (M.hasO l) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  sum_pj_le (univ.filter fun l => M.owner l = u) (p := fun l => M.hasO l) (fun l a l' a' b k k' => h.owner_uniq k k'
    (congrArg Prod.fst ((mem_filter.1 a).2.trans (mem_filter.1 a').2.symm))) x
theorem Hyp.Fo_le (hP : P.Hyp) (h : M.Hyp) (x : M.Hs) : ev (P.Fo u) x ≤ ‖x‖ ^ 2 := by
  rw [Fo, ev_sum]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (own_sum h x)
  rw [ev_sandwich (pj_proj _).sym]
  exact ((P.f _).ft_le (pj_proj _) (avg_proj _ (h.ok_ne _)) (hP.testR _).pos.le _ _).trans ((pj_proj _).le _)
theorem Hyp.Own_le (hP : P.Hyp) (h : M.Hyp) (x : M.Hs) : ev (P.Own u) x ≤ 2 * ‖x‖ ^ 2 := by
  rw [Own, ev_add, two_mul, Eo, ev_sum]
  exact add_le_add ((Finset.sum_le_sum fun l _ => hP.El_le l x).trans (own_sum h x)) (hP.Fo_le h x)
theorem sum_ite_le (s : Finset ℕ) (A : Prop) [Decidable A] (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ j ∈ s, (if A ∧ j = k then c else 0) ≤ if A then c else 0 := by
  by_cases a : A
  · simp only [a, true_and, if_true, Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, hc]
  · simp [a]
theorem Hyp.G_sum (hP : P.Hyp) (s : Finset ℕ) (x : M.Hs) :
    ∑ j ∈ s, ev ((P.run o u).G j) x ≤ P.α * ∑ j ∈ s, ev (P.Fu u j) x + ev (P.Own u) x := by
  have o' := (hP.Own_pos u).nonneg x
  have : ∀ j, ev ((P.run o u).G j) x = P.α * ev (P.Fu u j) x
      + if (o ∧ M.node u.1) ∧ j = M.io u.1 then ev (P.Own u) x else 0 := fun j => by
    simp only [run, ev_add, ev_smul]; split_ifs <;> simp
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add le_rfl ((sum_ite_le s _ _ o').trans (by split_ifs; exacts [le_rfl, o']))
theorem Hyp.Fu_sum_le (hP : P.Hyp) (h : M.Hyp) (i : ℕ) (x : M.Hs) :
    ∑ j ∈ Ico i (M.rd u.1), ev (P.Fu u j) x ≤ M.r * ‖x‖ ^ 2 := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hP.Fu_le h j x).trans ?_
  rw [nsmul_eq_mul, Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le _ _).trans (h.rd_le u.1)) (sq_nonneg _)
/-- ν = 3 + rα. -/
def ν (P : Par M) : ℝ := 3 + M.r * P.α
theorem Hyp.H_le (hP : P.Hyp) (h : M.Hyp) (i : ℕ) (tb : ℕ → Tb M) (x : M.Hs) :
    ev ((P.run o u).H i tb) x ≤ P.ν * ‖x‖ ^ 2 := by
  have a := (Pos.sum ((P.run o u).cov i tb) fun ω _ => (hP.run_ok h o u).Vpos ω).nonneg x
  have b := hP.G_sum (u := u) (o := o) (Ico i (P.run o u).r) x
  have c := hP.Own_le (u := u) h x
  have d : ∑ j ∈ Ico i (P.run o u).r, ev (P.Fu u j) x ≤ M.r * ‖x‖ ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hP.Fu_le h j x).trans ?_
    rw [nsmul_eq_mul, Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le _ _).trans (h.rd_le u.1)) (sq_nonneg _)
  have e := mul_le_mul_of_nonneg_left d hP.α_pos
  rw [Run.H, ev_add, ev_sub, ev_one, ev_sum (Ico i _), ν]
  linarith
end Par

end QuantumRewinding.WideBottomModel
