import QuantumRewinding.PotentialStep
import QuantumRewinding.FillProcedure
/-! The run of an item meets the hypotheses of the chain; the energy is at most ν. -/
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
variable {M : Data} {P : Par M} {u : M.Item}
theorem opens_none (i : ℕ) (ω : Sup M) : none ∈ opens i ω := by unfold opens; split_ifs <;> simp
/-- End: a body that agrees with the table makes the pair good. -/
theorem Hyp.fin (hP : P.Hyp) (h : M.Hyp) (tb : ℕ → Tb M) (ms : ℕ → Ms M)
    (nb : ∀ k < M.rd u.1, ¬ (P.run u).bad k tb ms) {x : M.Hs} (hx : x ∈ (P.run u).𝒦 (M.rd u.1) ms) (ω : Sup M)
    (ag : ∀ k < M.rd u.1, (P.run u).agree k (tb k) ω) (ne : (P.run u).V ω x ≠ 0) : wit u tb ms := by
  obtain ⟨c, ck, b, hb, hl⟩ := hP.V_support h ne
  have f := K_facts hx hb
  have eρ : M.ru u b.1 = M.recL (labS ω) := c ▸ (h.hasL_child hl).2
  obtain ⟨j, hj, e, r, p⟩ := h.hasI_ru f.1
  have r0 := h.rd_pos u.1
  have cu := fun k hk => cur_eq h f k (le_of_lt hk) hk
  have em : ∀ k < M.rd u.1, M.msg (bodyS ω) k = msgs tb k := fun k hk => by
    rw [msgs, ag k hk none (opens_none k ω)]; rfl
  rw [← eρ] at ck
  have nb' : ∀ k < M.rd u.1, ¬ badAt u k (M.pt (M.ru u b.1) k) (cur u ms (k + 1)) (chs ms k)
      (M.B (M.pt (M.ru u b.1) k) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms))
      (M.Om (M.pt (M.ru u b.1) k) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms)) := fun k hk a =>
    nb k hk ⟨by rw [cu k hk, h.lvl_pt _ _ (by rwa [p])], by rwa [cu k hk]⟩
  have g : M.good (M.ru u b.1) u.2.1 u.2.2 (cols tb) (msgs tb) (chs ms) := by
    refine ⟨fun i hi a => nb' i (by rwa [← p]) (Or.inl a), h.Dn_loc _ _ _ _ _ (by rwa [p]) (fun q hq => ?_)
      (h.check_dn _ _ ck), h.fits_loc _ _ _ _ _ (fun i hi => (f.2 i (by rwa [← p])).2.2) ?_⟩
    · rw [cols, ag 0 r0 (some q) (by simpa [opens, ← eρ] using hq)]; rfl
    · have := h.AFits b f.1.1 j hj
      rw [r, ← e]; exact this
  by_cases nd : M.node u.1
  · have N := h.N _ _ _ _ _ _ (by rwa [p]) g
    have io := h.io_lt _ nd
    rw [p] at N
    exact absurd (Or.inr ⟨nd, rfl, N.1, by rw [cu _ io]; exact N.2⟩) (nb' (M.io u.1) (by omega))
  · have L := h.L _ _ _ _ _ _ (by rwa [p]) g
    rw [p] at L
    exact ⟨nd, by rw [← em 0 r0, h.check_dg _ _ ck, p], by rwa [cu _ (by omega)]⟩

theorem Hyp.V_comm (hP : P.Hyp) (ω : Sup M) {D : M.Hs →ₗ[ℂ] M.Hs} (c : M.child (labS ω) = u →
    D * (pj (M.hasL (labS ω)) * (P.rdP (labS ω)).pull (P.Q ω) * pj (M.hasL (labS ω)))
      = (pj (M.hasL (labS ω)) * (P.rdP (labS ω)).pull (P.Q ω) * pj (M.hasL (labS ω))) * D) :
    D * (P.run u).V ω = (P.run u).V ω * D := by
  rw [hP.Vc_eq]; split_ifs with k
  · have := c k; rwa [pull_sand _ (hP.Q_proj ω)] at this
  · simp

theorem Hyp.run_ok (hP : P.Hyp) (h : M.Hyp) (u : M.Item) : (P.run u).Ok where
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
        refine (h.hasL_owner (e ▸ hb)).2.2.2.2 ?_
        rw [← e, c, ← p, ← h.low_pt _ i 0 (Nat.zero_le _) (by rw [p]; exact hi), k.2, e']; rfl
      exact hP.pull_cv _ hz _ (hP.Q_comm ω hz _)
  NG i j m ij jr := hP.G_comm h u j fun p z X hp c => N_block h ij jr m hp c
  PV ω := hP.V_comm ω fun c => P_block (fun b hb => c ▸ (h.hasL_child hb).1) _
  PG j := hP.G_comm h u j fun p z X hp _ => P_block (fun b hb => (hp b hb).1) X
  cut0 i hi ms x hx ω n := by
    by_contra ne
    obtain ⟨c, ck, b, hb, hl⟩ := hP.V_support h ne
    exact n ⟨c, ck, by rw [cur_eq h (K_facts hx hb) i le_rfl hi, ← (h.hasL_child hl).2, c]⟩
  loc k i tb ms t m ki := by
    have e1 : cols (Function.update tb i t) = cols tb := funext fun p => by
      rw [cols, cols, Function.update_of_ne (by omega)]
    have e2 : ∀ j ≤ k, msgs (Function.update tb i t) j = msgs tb j := fun j hj => by
      rw [msgs, msgs, Function.update_of_ne (by omega)]
    have e3 : ∀ j ≤ k, chs (Function.update ms i m) j = chs ms j := fun j hj => by
      rw [chs, chs, Function.update_of_ne (by omega)]
    simp only [run, cur_update ms i m k ki.le, cur_update ms i m (k + 1) ki, e1, e3 k le_rfl]
    refine and_congr_right fun l => ?_
    rw [h.B_loc _ _ _ _ _ _ _ _ (fun j hj => e2 j (l ▸ hj)) (fun j hj => e3 j (l ▸ hj.le)),
      h.Om_loc _ _ _ _ _ _ _ _ (fun j hj => e2 j (l ▸ hj)) (fun j hj => e3 j (l ▸ hj.le))]
  step i hi tb ms x hx := hP.step h hi tb ms hx
  fin tb ms nb x hx ω := hP.fin h tb ms nb hx ω

theorem Hyp.El_le (hP : P.Hyp) (l : M.RL) (x : M.Hs) : ev (P.El l) x ≤ ‖pj (M.hasL (.inl l)) x‖ ^ 2 := by
  rw [El, Prog.ev_pull, ← hP.rdP_wt]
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
theorem Hyp.Own_le (hP : P.Hyp) (h : M.Hyp) (x : M.Hs) : ev (P.Own u) x ≤ 2 * ‖x‖ ^ 2 := by
  rw [Own, ev_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_pj_le (univ.filter fun l => M.owner l = u)
    (p := fun l => M.hasL (.inl l)) (fun l a l' a' b k k' => h.owner_uniq k k'
      ((mem_filter.1 a).2.trans (mem_filter.1 a').2.symm)) x) two_pos.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [ev_add, ev_sandwich (pj_proj _).sym, two_mul]
  exact add_le_add (hP.El_le l x)
    (((P.f _).ft_le (pj_proj _) (avg_proj _ (h.ok_ne _)) (hP.testR _).pos.le _ _).trans ((pj_proj _).le _))
theorem sum_ite_le (s : Finset ℕ) (A : Prop) [Decidable A] (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ j ∈ s, (if A ∧ j = k then c else 0) ≤ if A then c else 0 := by
  by_cases a : A
  · simp only [a, true_and, if_true, Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, hc]
  · simp [a]
theorem Hyp.G_sum (hP : P.Hyp) (s : Finset ℕ) (x : M.Hs) :
    ∑ j ∈ s, ev ((P.run u).G j) x ≤ P.α * ∑ j ∈ s, ev (P.Fu u j) x + ev (P.Own u) x := by
  have o := (hP.Own_pos u).nonneg x
  have : ∀ j, ev ((P.run u).G j) x = P.α * ev (P.Fu u j) x
      + if M.node u.1 ∧ j = M.io u.1 then ev (P.Own u) x else 0 := fun j => by
    simp only [run, ev_add, ev_smul]; split_ifs <;> simp
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add le_rfl ((sum_ite_le s _ _ o).trans (by split_ifs; exacts [le_rfl, o]))
theorem no_read (h : M.Hyp) (d : M.d = 0) (l : M.RL) : pj (M.hasL (.inl l)) = 0 := pj_false fun b hb => by
  obtain ⟨_, j, hj, _⟩ := Data.hasL_inl.1 hb
  have := h.dep_le b.1; omega
theorem Hyp.Own_le' (hP : P.Hyp) (h : M.Hyp) (x : M.Hs) :
    ev (P.Own u) x ≤ (if M.d = 0 then 0 else 2) * ‖x‖ ^ 2 := by
  split_ifs with d
  · rw [Own, ev_sum, zero_mul]
    refine Finset.sum_nonpos fun l _ => ?_
    have := hP.El_le l x
    rw [no_read h d] at this ⊢
    simpa using this
  · exact hP.Own_le h x
/-- ν = 3 + rα, and 1 + rα when d = 0. -/
def ν (P : Par M) : ℝ := 1 + (if M.d = 0 then 0 else 2) + M.r * P.α
theorem Hyp.H_le (hP : P.Hyp) (h : M.Hyp) (i : ℕ) (tb : ℕ → Tb M) (x : M.Hs) :
    ev ((P.run u).H i tb) x ≤ P.ν * ‖x‖ ^ 2 := by
  have a := (Pos.sum ((P.run u).cov i tb) fun ω _ => (hP.run_ok h u).Vpos ω).nonneg x
  have b := hP.G_sum (u := u) (Ico i (P.run u).r) x
  have c := hP.Own_le' (u := u) h x
  have d : ∑ j ∈ Ico i (P.run u).r, ev (P.Fu u j) x ≤ M.r * ‖x‖ ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hP.Fu_le h j x).trans ?_
    rw [nsmul_eq_mul, Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le _ _).trans (h.rd_le u.1)) (sq_nonneg _)
  have e := mul_le_mul_of_nonneg_left d hP.α_pos
  rw [Run.H, ev_add, ev_sub, ev_one, ev_sum (Ico i _), ν]
  linarith
end Par

end QuantumRewinding
