import QuantumEngine.AnyMeanBound
/-! The main theorem on the flat energy. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
namespace Eng
variable {U Ω Pl Vv Str Dg O An Out : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv]
  [Fintype Str] [Fintype O] [Fintype An] (M : Eng E F U Ω Pl Vv Str Dg O) (K : Dc G U (Bx Pl Vv × O) An Out) (P : UP) (Q : EU)
  (n : ℝ) (m C : ℕ)
/-- C tries of Amp towards the flag, then the measurement of the label and of the fresh registers. -/
def priorC : Prog ℂ E U :=
  (ampP (pr (M.ΨD K n) ((√(1 - ‖M.Ψ n‖ ^ 2) : ℝ) : ℂ)) (pin ∘ₗ Th K.fl) m C).bind fun _ => Prog.meas (fun x => x.1) QuantumRewinding.cmp
def keptF (u : U) : E →ₗ[ℂ] Reg (Fin Q.n) (Reg Bool E) :=
  Q.kept (rlz (((P.ν⁻¹ : ℝ) : ℂ) • (M.s u).H)).1 (rlz (((P.ν⁻¹ : ℝ) : ℂ) • (M.s u).H)).2
/-- One Cut for H_u, measured; keep the flag; Dephase. -/
def cutF (u : U) : Prog E E U := (Prog.one () (M.keptF P Q u)).bind fun _ =>
  (Q.back P (rlz (((P.ν⁻¹ : ℝ) : ℂ) • (M.s u).H)).1 (rlz (((P.ν⁻¹ : ℝ) : ℂ) • (M.s u).H)).2).bind fun _ => Prog.one u 1
def priorF : Prog ℂ E U := (M.priorC K n Q.m Q.C).bind (M.cutF P Q)
def findF : Prog ℂ G Out := (M.findV P (M.priorF K P Q n)).bind fun o => drop.bind fun _ => K.fin o
variable {M P Q n m C} (hn : 0 < n) (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n)
section
variable {h : ℕ → Str → Dg} {lb : ℕ} {t : ℝ} (o : M.OkU P h lb t) (hQ : Q.Hyp P) (u : U)
include o hQ
theorem OkU.cutF : (∀ k, ∀ v ∈ M.𝒦 u, (M.cutF P Q u).K k v ∈ M.𝒦 u) ∧ (∀ v, ‖M.keptF P Q u v‖ ^ 2 ≤ ‖v‖ ^ 2 ∧
    (M.cutF P Q u).wt v ≤ ‖M.keptF P Q u v‖ ^ 2 ∧ ‖M.keptF P Q u v‖ ^ 2 + (M.cutF P Q u).ex (fun u y => ev (M.s u).H y) v
      ≤ (M.cutF P Q u).wt v + ((Q.e2 + (2 * Q.η + (3 / 4) ^ P.R)) * ‖M.keptF P Q u v‖ ^ 2 + Q.δ * ‖v‖ ^ 2)) ∧
    ∀ γ, M.Start P Q.lam γ u → (1 - Q.δ) * ((‖M.ψ u‖ ^ 2 - γ / Q.e) / (1 + Q.e / Q.lam)) ≤ ‖M.keptF P Q u (M.ψ u)‖ ^ 2 := by
  obtain ⟨a, b, c, d⟩ := rlz_div o.ν0 (o.fill u).pos fun x =>
    ((o.fill u).le x).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have lo := fun v => ((o.fill u).lo v).trans_eq ((congrArg (ev · v) d.symm).trans (ev_smul _ _ _))
  rw [← c] at lo
  obtain ⟨i, s⟩ := EU.back_spec hQ a b lo
  refine ⟨fun k v hv => i _ (fun v hv => by rw [c]; exact (M.𝒦 u).smul_mem _ (o.invH u v hv)) k.2.1 v hv, fun v =>
    ⟨((flag_proj _ _).le _).trans_eq (EU.est_norm hQ a b v), ?_⟩, fun γ ⟨Ξ, t1, t2⟩ =>
    EU.kept_low hQ a b lo Proj.one (Commute.one_left _) Ξ t1 (by rw [c, ← ev_smul, d]; exact t2)⟩
  have := s v
  rw [c, d] at this
  simp only [Eng.cutF, keptF, Prog.wt, Prog.ex_bind, Prog.ex_one, Module.End.one_apply] at this ⊢
  exact ⟨this.1, by linarith [this.2]⟩
end
include hn w
theorem priorC_out (k) (c : ℂ) : ∃ (a : ℂ) (y : An), (M.priorC K n m C).K k c = a • M.ψ ((M.priorC K n m C).out k) ∧
    (a ≠ 0 → K.fl ((M.priorC K n m C).out k, y) ∧ K.v ((M.priorC K n m C).out k) y ≠ 0) := by
  obtain ⟨k, u, y⟩ := k
  obtain ⟨a, e⟩ := ampP_out (sD_unit K hn w) (κD_piso K) m C k c
  rw [κD_adj] at e
  refine ⟨if K.fl (u, y) then a * (K.v u y * ((√n)⁻¹ : ℝ)) else 0, y, (congrArg (· (u, y)) e).trans ?_, fun ne => ?_⟩
  · show a • Th (K.fl) (M.ΨD K n) (u, y) = _ • M.ψ u
    rw [Th, blk_ap]; split_ifs <;> simp [ΨD, Ψ, smul_smul]
  · split_ifs at ne with d
    exacts [⟨d, fun z => ne (by rw [show K.v u y = 0 from z]; simp)⟩, absurd rfl ne]
theorem priorC_ex (hm : 0 < m) (f : U → E → ℝ) (hf : ∀ u (a : ℂ) x, f u (a • x) = ‖a‖ ^ 2 * f u x) (c : ℂ) :
    (M.priorC K n m C).ex f c = ‖c‖ ^ 2 * (gain m (M.σD K n) C * ∑ x, f x.1 (Th (K.fl) (M.ΨD K n) x)) := by
  have := ampP_ex (sD_unit K hn w) (κD_piso K) hm (fun y => ∑ x, f x.1 (y x))
    (fun a y => by simp only [PiLp.smul_apply, hf, mul_sum]) C c
  rw [κD_adj] at this
  rw [σD, ← this]
  simp only [priorC, Prog.ex_bind, Prog.ex_meas]; rfl
variable {h : ℕ → Str → Dg} {lb : ℕ} {t : ℝ} (o : M.OkU P h lb t) (hQ : Q.Hyp P)
include hQ
theorem priorC_wt (c : ℂ) : (M.priorC K n Q.m Q.C).wt c = ‖c‖ ^ 2 * (gain Q.m (M.σD K n) Q.C * M.σD K n) := by
  rw [Prog.wt, priorC_ex K hn w hQ.m0 (fun _ x => ‖x‖ ^ 2) fun _ a x => by rw [norm_smul, mul_pow], ← reg_norm]; rfl
include o
theorem priorF_le (c : ℂ) : (M.priorF K P Q n).wt c ≤ ‖c‖ ^ 2 ∧ (M.findF K P Q n).wt c ≤ ‖c‖ ^ 2 := by
  have a : (M.priorF K P Q n).wt c ≤ ‖c‖ ^ 2 := by
    refine le_trans ?_ ((priorC_wt K hn w hQ c).trans_le
      (mul_le_of_le_one_right (sq_nonneg _) (gain_one hQ.m0 (sq_nonneg _) (σD_le K hn w) _)))
    rw [priorF, Prog.wt, Prog.ex_bind]
    exact Prog.ex_mono _ _ fun k => ((o.cutF hQ _).2.1 _).2.1.trans ((o.cutF hQ _).2.1 _).1
  refine ⟨a, le_trans ?_ ((o.find_wt c).trans a)⟩
  rw [findF, Prog.wt, Prog.ex_bind]
  refine Prog.ex_mono _ _ fun k => le_trans ?_ (drop_wt _).le
  rw [Prog.ex_bind]
  exact Prog.ex_mono _ _ fun i => K.wt _ _
omit o hQ in
theorem findF_co (co : ∀ u tb b, M.ψ u ≠ 0 → K.can u → M.Co u tb b → ∀ c, ‖c‖ ^ 2 ≤ 4 * (K.fin (u, tb, b)).pr K.win c) :
    (M.findV P (M.priorF K P Q n)).pr (fun o => M.Co o.1 o.2.1 o.2.2) 1 ≤ 4 * (M.findF K P Q n).pr K.win 1 := by
  rw [findF, Prog.pr, Prog.pr, Prog.ex_bind, ← Prog.ex_cmul]
  refine Prog.ex_mono _ _ fun k => ?_
  obtain ⟨a, y, e, d⟩ := priorC_out (m := Q.m) (C := Q.C) K hn w k.1.1 1
  have nn : ∀ (p : Prog E G Out) x, 0 ≤ 4 * p.ex (fun a y => if K.win a then ‖y‖ ^ 2 else 0) x :=
    fun p x => mul_nonneg (by norm_num) (Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity)
  by_cases z : (M.priorC K n Q.m Q.C).K k.1.1 1 = 0
  · refine le_trans (le_of_eq ?_) (nn _ _)
    rw [show (M.findV P (M.priorF K P Q n)).K k 1 = 0 by
      show (((M.fillV P _).bind fun tb => Prog.meas (fun o => (_, tb, o)) M.Fd).K k.2) ((M.cutF P Q _).K k.1.2
        ((M.priorC K n Q.m Q.C).K k.1.1 1)) = 0
      rw [z, map_zero, map_zero]]
    simp
  rw [e, smul_eq_zero, not_or] at z
  have d := d z.1
  have z := z.2
  rw [show (M.priorC K n Q.m Q.C).out k.1.1 = ((M.findV P (M.priorF K P Q n)).out k).1 from rfl] at d z
  generalize (M.findV P (M.priorF K P Q n)).K k 1 = x
  generalize (M.findV P (M.priorF K P Q n)).out k = t at d z
  by_cases c : M.Co t.1 t.2.1 t.2.2
  swap; · exact le_trans (if_neg c).le (nn _ _)
  refine (if_pos c).trans_le ?_
  rw [← drop_wt, Prog.ex_bind, ← Prog.ex_cmul]
  exact Prog.ex_mono _ _ fun i => co _ _ _ z ⟨y, d.2, d.1⟩ c _
/-- One key: the kept weight W'. -/
theorem runF (hc : ∀ u, M.Cover 0 u) (γ : U → ℝ) (γ0 : ∀ u, 0 ≤ γ u) (st : ∀ u, M.Start P Q.lam (γ u) u) : ∃ W, 0 ≤ W ∧
    Q.c0 P t * W ≤ M.hashV P (M.priorF K P Q n) lb 1 + Q.δ ∧ gain Q.m (M.σD K n) Q.C * ((1 - Q.δ) / (1 + Q.e / Q.lam)
      * (M.σD K n - (∑ u, if K.can u then γ u else 0) / Q.e / n)) ≤ W := by
  have l := σD_le K hn w
  have δ0 : 0 ≤ Q.δ := le_trans (by positivity) hQ.err
  refine ⟨(M.priorC K n Q.m Q.C).ex (fun u x => ‖M.keptF P Q u x‖ ^ 2) 1, Prog.ex_nonneg _ _ fun _ _ => sq_nonneg _, ?_, ?_⟩
  · have r := o.run (p₀ := M.priorF K P Q n) 1 (fun _ => False) fun k _ => ⟨(o.cutF hQ _).1 k.2 _ (by
      obtain ⟨a, -, e, -⟩ := priorC_out K hn w k.1 1
      rw [e]; exact (M.𝒦 _).smul_mem _ (o.mem _)), fun _ => hc _⟩
    rw [show (M.priorF K P Q n).pr (fun _ => False) 1 = 0 by simp [Prog.pr, Prog.ex]] at r
    generalize M.hashV P (M.priorF K P Q n) lb 1 = H at *
    have a := Prog.ex_mono (M.priorC K n Q.m Q.C) 1 (f := fun u x => (M.cutF P Q u).wt x)
      (g := fun u x => ‖M.keptF P Q u x‖ ^ 2) fun k => ((o.cutF hQ _).2.1 _).2.1
    have b := Prog.ex_mono (M.priorC K n Q.m Q.C) 1
      (f := fun u v => ‖M.keptF P Q u v‖ ^ 2 + (M.cutF P Q u).ex (fun u y => ev (M.s u).H y) v) (g := fun u v =>
      (M.cutF P Q u).wt v + ((Q.e2 + (2 * Q.η + (3 / 4) ^ P.R)) * ‖M.keptF P Q u v‖ ^ 2 + Q.δ * ‖v‖ ^ 2))
      fun k => ((o.cutF hQ _).2.1 _).2.2
    have c := mul_le_mul_of_nonneg_left ((priorC_wt K hn w hQ 1).trans_le
      (mul_le_of_le_one_right (sq_nonneg _) (gain_one hQ.m0 (sq_nonneg _) l _))) δ0
    simp only [Prog.ex_plus, Prog.ex_cmul, priorF, Prog.wt, Prog.ex_bind, norm_one, one_pow] at a b c r
    rw [EU.c0]
    linarith [mul_le_mul_of_nonneg_left a o.acc0]
  rw [priorC_ex K hn w hQ.m0 _ fun u a x => by rw [map_smul, norm_smul, mul_pow], norm_one, one_pow, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (gain_nonneg hQ.m0 (sq_nonneg _) l _)
  have := hQ.e0; have := hQ.lam; have := sub_nonneg.2 hQ.δ1
  have e : (∑ u, if K.can u then γ u else 0) / Q.e / n
      = ∑ x : U × An, ‖K.v x.1 x.2‖ ^ 2 * ((if K.can x.1 then γ x.1 else 0) / Q.e / n) := by
    simp only [Fintype.sum_prod_type, ← sum_mul, ← reg_norm, K.unit, one_mul, sum_div]
  rw [e, σD, reg_norm, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have g0 := γ0 x.1
  by_cases z : K.fl x ∧ K.v x.1 x.2 ≠ 0
  · have k := mul_le_mul_of_nonneg_left ((o.cutF hQ x.1).2.2 _ (st _)) (show 0 ≤ ‖K.v x.1 x.2‖ ^ 2 * n⁻¹ by positivity)
    simp only [Th, blk_ap, if_pos z.1, if_pos (show K.can x.1 from ⟨_, z.2, z.1⟩), Module.End.one_apply, ΨD, Ψ, map_smul,
      norm_smul (K.v _ _), mul_pow, nsmul, inv_sqrt_sq' hn.le]
    simp only [div_eq_mul_inv] at k ⊢
    linarith
  · rw [show Th K.fl (M.ΨD K n) x = 0 by
      rw [Th, blk_ap]; split_ifs with c
      exacts [by simp [ΨD, not_not.1 (not_and.1 z c)], rfl], map_zero, norm_zero, norm_zero, zero_pow two_ne_zero, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.2 (by split_ifs <;> positivity))
end Eng

variable {σ : Sig}
theorem Data.Hyp.coreK {M : Data σ} {r n t lb : ℕ} (h : M.Hyp r n t lb) {u : M.U} (sy : M.valid u ≠ ∅ → M.SY) {tb : Bx M.Pl M.Vv}
    (ent : (M.supply u).ent tb) {b : σ.Bs} (k : b ∈ (M.supply u).s.filter ((M.supply u).full tb)) :
    (M.CoT u tb b ∨ M.Ex u tb b) ∨ (∃ i < M.rd u.2.2, M.Dp u (fun p => M.col (tb p)) i b) ∨ M.Tp u (fun p => M.col (tb p)) b := by
  obtain ⟨mem, full⟩ := mem_filter.1 k
  have hb : M.has u b := (mem_filter.1 mem).2
  by_contra c
  simp only [not_or, not_exists, not_and, Data.Dp, Data.Tp] at c
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := c
  have g : M.good u.2.2 (fun p => M.col (tb p)) (M.msg u.1 b) (M.coin u.1 b) := by
    refine ⟨h.check _ _ _ _ hb.1 fun p op => ?_, fun i hi => c3 i hi hb⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (full p op)
    obtain ⟨ω, a, op', rfl⟩ := ent p v hv
    by_contra ne
    obtain ⟨l, hl, d⟩ := (h.chains u).collide a mem op' op fun e => ne (congrArg M.col (hv.trans (congrArg some e)))
    exact c1 ⟨p, op, _, hv, l, hl, d⟩
  have v : M.Om u.2.2 (M.dec u.2.2 (fun p => M.col (tb p)) (M.msg u.1 b) (M.coin u.1 b)) ∈ M.valid u := by
    by_contra nv; exact c2 ⟨hb, hb.2 ▸ h.CK _ _ _ _ g, nv⟩
  have s := sy (Finset.ne_empty_of_mem v) _ _ _ _ g
  rw [show M.coin u.1 b 0 = b.2 u.1 from congrArg b.2 (h.pt0 _ _ _ hb.1)] at s
  exact c4 (s.1 ▸ v) s.2
set_option synthInstance.maxSize 1024
attribute [local irreducible] Nest.prj Nest.H Nest.J Nest.j Nest.form
namespace One
/-- Co says that a chain differs or a witness is decoded. -/
def engK (I : One σ) (r : ℕ) : Eng (I.Big r) σ.Hs I.M.U σ.Bs I.M.Pl I.M.Vv I.M.Msg I.M.Dg σ.Bs :=
  { I.eng r with Co := fun u tb b => I.M.CoT u tb b ∨ I.M.Ex u tb b }
/-- The part of Γ' on a set of labels. -/
def part (I : One σ) (Θ : I.M.U → Prop) : ℝ := ∑ u, if Θ u then 1.002 * ev (I.ops.Fs u) (pj (I.M.occ u) I.φ) else 0
variable {I : One σ} {r n t lb : ℕ} {cm : ℕ → ℝ} {P : UP} (o : I.Ok r n t lb cm P)
include o
theorem Ok.engK : (I.engK r).OkU P (fun _ => I.M.h) lb t := { o.eng with }
theorem Ok.coverK (u : I.M.U) : (I.engK r).Cover 0 u := fun tb ent x m => by
  have h := o.hyp
  set f : I.M.Pl → I.M.Col := fun p => I.M.col (tb p)
  have a := (o.nest u).cover m (univ.filter fun i : Fin r => i < I.M.rd u.2.2) (fun i => i.1 = 0 ∧ I.S.o)
    (fun i j a b => Fin.ext (a.1.trans b.1.symm))
    (R := fun i => pj fun b => I.M.Dp u f i b ∨ (i.1 = 0 ∧ I.S.o) ∧ I.M.Tp u f b) (fun _ => pj_proj _)
    (ε := fun i => I.M.eps u.2.2 i) (fun _ => o.ε0 _ _) (κ := if I.S.o then 1 / Fintype.card σ.K else 0)
    (by split_ifs <;> positivity) (by
      split_ifs with c
      exacts [(one_div_mul_eq_div _ _).trans_le (o.read c).2.2.2, (zero_mul _).trans_le o.e0])
    (fun i k => by rw [o.c_sq, if_pos (mem_filter.1 k).2]; exact o.α1 _ _)
    (fun i k => by rw [o.c_sq, if_pos (mem_filter.1 k).2]; convert o.G u.2.2 i using 3 <;> rfl) fun i k => by
      have k := (mem_filter.1 k).2
      by_cases c : i.1 = 0 ∧ I.S.o
      · rw [if_pos c, if_pos c.2]
        nth_rw 1 [pj_split _ (I.M.Tp u f)]
        rw [LinearMap.add_apply, map_add, map_add, add_comm,
          pj_congr (p := fun b => (_ ∨ _) ∧ I.M.Tp u f b) (q := I.M.Tp u f) fun b => ⟨fun a => a.2, fun a => ⟨Or.inr ⟨c, a⟩, a⟩⟩]
        refine (norm_add_le _ _).trans (add_le_add ((o.bad u k f (fun b a => a.1.resolve_right fun d => a.2 d.2) _).trans
          (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))) (o.tru c.2 u c.1 f _))
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b a => a.1) _)
      · rw [if_neg c, add_zero]; exact o.bad u k f (fun b a => a.resolve_right fun d => c d.1) _
  have v : ∀ s : Finset σ.Bs, ev (∑ ω ∈ s, ((I.engK r).s u).S.Vc ω) x = ‖pj (fun b => b ∈ s) x.fst‖ ^ 2 := fun s => by
    rw [← (pj_proj _).ev_eq, ← Data.Vc_sum u, ev_sum, ev_sum]
    exact sum_congr rfl fun ω _ => (ev_conj _ _ _).trans (by rw [Data.Vc_eq, ← Nest.J_mem m]; rfl)
  have k1 := pj_le_or (p := fun b => b ∈ (I.M.supply u).s.filter ((I.M.supply u).full tb))
    (fun b k => h.coreK (o.sy u) ent k) x.fst
  have k2 := pj_le_sumS (univ.filter fun i : Fin r => i < I.M.rd u.2.2)
    (p := fun b => (∃ i < I.M.rd u.2.2, I.M.Dp u f i b) ∨ I.M.Tp u f b)
    (fun i b => I.M.Dp u f i b ∨ (i.1 = 0 ∧ I.S.o) ∧ I.M.Tp u f b) x.fst fun b k => by
      rcases k with ⟨i, hi, k⟩ | k
      · exact ⟨⟨i, hi.trans_le (h.rd_le _)⟩, mem_filter.2 ⟨mem_univ _, hi⟩, Or.inl k⟩
      · exact ⟨⟨0, (h.rd_pos _).trans_le (h.rd_le u.2.2)⟩, mem_filter.2 ⟨mem_univ _, h.rd_pos _⟩, Or.inr ⟨⟨rfl, by
          by_contra c; exact Finset.notMem_empty _ (o.none c u ▸ k.1)⟩, k⟩⟩
  have k3 := pj_le_sumS (univ.filter ((I.engK r).Co u tb)) (p := fun b => I.M.CoT u tb b ∨ I.M.Ex u tb b)
    (fun ω b => b = ω) x.fst fun b k => ⟨b, mem_filter.2 ⟨mem_univ _, k⟩, rfl⟩
  have k4 : pj (fun b => b ∈ ((I.engK r).s u).S.s) x.fst = x.fst :=
    (LinearMap.congr_fun (pj_congr fun b => by simp [One.engK, One.eng, Data.supply]) _).trans m.1
  rw [FillIn.after, ev_sub, ev_add, v, v, k4, ← sum_filter, zero_mul, add_zero, pr_sq]
  simp only [show (I.engK r).Fd = (I.eng r).Fd from rfl, Fd_norm]
  change _ ≤ ev (I.nest r u).H x + _ - ‖pj (fun b => b ∈ (I.M.supply u).s.filter ((I.M.supply u).full tb)) x.fst‖ ^ 2 + _
  linarith
end One

variable {Key An : Type} [Fintype Key] [Fintype An]
/-- p_h = c (Hash + δ)/(1 − δ)c₀W₀, c = 1 + e/λ₀, Hash with 4 Col(h). -/
def NumU.pk (ν : NumU) (y : ℝ) : ℝ := (1 + ν.Q.e / ν.Q.lam) * (1.63 * (ν.P.J * (ν.lb * ν.Cf)) + 4 * ν.Xc + ν.Q.δ)
  / ((1 - ν.Q.δ) * ν.Q.c0 ν.P ν.t * (1 - (1 - ν.a y * (1 - 1.1 * ν.a y)) ^ ν.Q.C))
/-- The hypotheses of the flat-energy theorem.  Of the bounds in ν they read Cf and Xc. -/
structure FlatD (π : Key → ℝ) (ν : NumU) (y : ℝ) (I : Key → One σ) (D : ∀ κ, Decider G (I κ).M An) : Prop where
  ok : ∀ κ, (I κ).Ok ν.r ν.n ν.t ν.lb ν.cm ν.P
  no : ∀ κ, ¬ (I κ).S.o
  lam : ∀ κ, (I κ).lam = ν.Q.lam
  W : ∀ κ, (I κ).inst.WD (D κ)
  n0 : 0 < ν.n
  par : ν.Q.Hyp ν.P
  δ1 : ν.Q.δ < 1
  c0 : 0 < ν.Q.c0 ν.P ν.t
  hC : 1 ≤ ν.Q.C
  hy : ν.n ≤ y
  a1 : ν.a y ≤ 1 / 4
  fill : |∑ κ, π κ * (grid ν.P.J ν.lb (((I κ).engK ν.r).gameV ν.P
    (((I κ).engK ν.r).priorF ((I κ).inst.dc (D κ)) ν.P ν.Q ν.n))).diff 1| ≤ ν.Cf
  find : ∑ κ, π κ * (((I κ).engK ν.r).findF ((I κ).inst.dc (D κ)) ν.P ν.Q ν.n).pr ((I κ).M.Coll (I κ).M.h) 1 ≤ ν.Xc
namespace FlatD
variable {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : NumU} {y : ℝ} {I : Key → One σ}
  {D : ∀ κ, Decider G (I κ).M An} (h : FlatD π ν y I D)
include π0 π1 h
theorem core : ∃ s v : Key → ℝ, (∀ κ, 0 ≤ s κ ∧ 0 ≤ v κ ∧ (I κ).inst.b (D κ).sure ≤ ν.n * s κ ∧
    (0 ≤ (I κ).part ((I κ).inst.dc (D κ)).can / ν.Q.e) ∧ ((I κ).part ((I κ).inst.dc (D κ)).can / ν.Q.e ≤ ν.n * s κ →
    min 1 (y * s κ) * (ν.n * s κ - (I κ).part ((I κ).inst.dc (D κ)).can / ν.Q.e) ≤ v κ * (ν.n * s κ))) ∧
    ∑ κ, π κ * v κ ≤ ν.pk y := by
  have n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
  have := h.par.e0; have := h.par.lam; have d1 := sub_pos.2 h.δ1; have c0 := h.c0; have a1 := h.a1
  have y0 := n1.trans_le h.hy
  have m1 : (1 : ℝ) ≤ ν.Q.m := by exact_mod_cast h.par.m0
  have a0 : 0 < ν.a y := div_pos (by nlinarith) (by positivity)
  have W0 : 0 < 1 - (1 - ν.a y * (1 - 1.1 * ν.a y)) ^ ν.Q.C :=
    sub_pos.2 (pow_lt_one₀ (by nlinarith) (by nlinarith) (by have := h.hC; omega))
  have g0 : ∀ κ u, 0 ≤ 1.002 * ev ((I κ).ops.Fs u) (pj ((I κ).M.occ u) (I κ).φ) := fun κ u =>
    mul_nonneg (by norm_num) (((h.ok κ).ops.Fs_pos u).nonneg _)
  choose W w0 w1 w2 using fun κ => Eng.runF (M := (I κ).engK ν.r) ((I κ).inst.dc (D κ)) n1 (h.ok κ).wt (h.ok κ).engK h.par
    (h.ok κ).coverK _ (g0 κ) fun u => by
      have := (h.ok κ).start u
      rwa [show (I κ).X0 u = 0 by simp [One.X0, (h.ok κ).none (h.no κ) u], ev_zero, mul_zero, add_zero, h.lam κ] at this
  refine ⟨fun κ => ((I κ).engK ν.r).σD ((I κ).inst.dc (D κ)) ν.n, fun κ => (1 + ν.Q.e / ν.Q.lam) / ((1 - ν.Q.δ)
    * (1 - (1 - ν.a y * (1 - 1.1 * ν.a y)) ^ ν.Q.C)) * W κ, fun κ => ⟨sq_nonneg _, by have := w0 κ; positivity,
    ((h.ok κ).b_eq _).ge.trans (Eng.bD_le (M := (I κ).engK ν.r) ((I κ).inst.dc (D κ)) n1), div_nonneg (sum_nonneg fun u _ => by
      split_ifs; exacts [g0 κ u, le_rfl]) h.par.e0.le, fun l => ?_⟩, ?_⟩
  · have s0 : 0 ≤ ((I κ).engK ν.r).σD ((I κ).inst.dc (D κ)) ν.n := sq_nonneg _
    have g := gain_conc h.par.m0 (Eng.σD_le (M := (I κ).engK ν.r) ((I κ).inst.dc (D κ)) n1 (h.ok κ).wt) (a := ν.a y)
      (by rw [NumU.a]; field_simp) ν.Q.C s0 y0 a1
    have k := w2 κ
    change _ * (_ * (_ - (I κ).part ((I κ).inst.dc (D κ)).can / ν.Q.e / _)) ≤ _ at k
    beta_reduce at l ⊢
    generalize (I κ).part ((I κ).inst.dc (D κ)).can / ν.Q.e = a at *
    generalize ((I κ).engK ν.r).σD ((I κ).inst.dc (D κ)) ν.n = s at *
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k (by positivity)) (by positivity))
    exact (mul_le_mul_of_nonneg_right ((le_div_iff₀' W0).2 g) (sub_nonneg.2 l)).trans_eq (by field_simp)
  obtain ⟨b1, b2⟩ := mean_grid (J := ν.P.J) (lb := ν.lb) h.fill
  have c := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (Eng.findF_co (M := (I κ).engK ν.r) (P := ν.P)
    (Q := ν.Q) ((I κ).inst.dc (D κ)) n1 (h.ok κ).wt fun u tb b ne s c =>
      (h.W κ).co (Φ := ⟨0, 0, 0, 0, 0, 0, 0⟩) u tb b ((h.ok κ).occurs ne) s c) (π0 κ)
  have f : ∑ κ, π κ * (((I κ).engK ν.r).findF ((I κ).inst.dc (D κ)) ν.P ν.Q ν.n).pr ((I κ).inst.dc (D κ)).win 1 ≤ _ := h.find
  have k := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (w1 κ) (π0 κ)
  simp only [Eng.hashV, grid_diff, mul_add (π _), sum_add_distrib, mul_left_comm (π _), ← mul_sum, ← sum_mul, π1,
    one_mul] at k c ⊢
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀' c0).2 (k.trans (show _ ≤ 1.63 * (ν.P.J * (ν.lb * ν.Cf)) + 4 * ν.Xc + ν.Q.δ by
    linarith))) (by positivity)).trans_eq ?_
  rw [NumU.pk]; field_simp
theorem bound : ∑ κ, π κ * (I κ).inst.p (D κ).sure
    ≤ (∑ κ, π κ * (I κ).part ((I κ).inst.dc (D κ)).can) / ν.Q.e + ν.pk y := by
  obtain ⟨s, v, a, b⟩ := h.core π0 π1
  refine le_trans ?_ (add_le_add le_rfl b)
  rw [sum_div, ← sum_add_distrib]
  refine sum_le_sum fun κ _ => ?_
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (π0 κ)
  obtain ⟨s0, v0, a1, a2, a3⟩ := a κ
  have p1 : (I κ).inst.p (D κ).sure ≤ 1 := ((pj_proj _).le _).trans_eq (h.ok κ).unit
  have pb := le_trans (Ops.p_le (P := (I κ).inst.P) (Φ := ⟨0, 0, 0, 0, 0, 0, 0⟩) (I κ).φ (D κ).sure) a1
  change (I κ).inst.p (D κ).sure ≤ _ at pb
  by_contra c
  push Not at c
  have k := (mul_le_mul_of_nonneg_right (le_min p1 (pb.trans (mul_le_mul_of_nonneg_right h.hy s0)))
    (by linarith)).trans (a3 (by linarith))
  nlinarith
theorem fixed [Unique Key] (small : ν.pk y < 1) : (I default).inst.b (D default).sure
    ≤ (I default).part ((I default).inst.dc (D default)).can / (ν.Q.e * (1 - ν.pk y)) + ν.n * ν.pk y / y := by
  obtain ⟨s, v, a, b⟩ := h.core π0 π1
  have n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
  have y0 := n1.trans_le h.hy
  rw [Fintype.sum_unique] at π1 b
  rw [π1, one_mul] at b
  obtain ⟨s0, v0, a1, a2, a3⟩ := a default
  rw [← div_div]
  generalize (I default).part ((I default).inst.dc (D default)).can / ν.Q.e = x at *
  have p0 := v0.trans b
  have e1 : x ≤ x / (1 - ν.pk y) := (le_div_iff₀ (by linarith)).2 (by nlinarith)
  have e2 : 0 ≤ ν.n * ν.pk y / y := by positivity
  refine a1.trans ?_
  rcases le_or_gt (ν.n * s default) x with l | l
  · linarith
  have k := (a3 l.le).trans (mul_le_mul_of_nonneg_right b (by linarith))
  rcases le_total 1 (y * s default) with c | c
  · rw [min_eq_left c] at k
    exact le_add_of_le_of_nonneg ((le_div_iff₀ (by linarith)).2 (by linarith)) e2
  · rw [min_eq_right c] at k
    have s1 : 0 < s default := (mul_pos_iff_of_pos_left n1).1 (by linarith)
    have : ν.n * s default - x ≤ ν.n * ν.pk y / y := (le_div_iff₀ y0).2 (le_of_mul_le_mul_left (by linarith) s1)
    linarith
end FlatD

end QueryEngine
