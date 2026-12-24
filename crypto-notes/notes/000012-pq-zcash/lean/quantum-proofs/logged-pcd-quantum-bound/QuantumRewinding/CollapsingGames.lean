import QuantumRewinding.FillGames
/-! Collapsing games and the Fill bound. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- What a history of the first stage hands on: the digest, the basis measurement of the register B
(projectors B m) and the accepting effect T of the second stage. -/
structure Turn (F Str Dg : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  dig : Dg
  B : Str → F →ₗ[ℂ] F
  T : F →ₗ[ℂ] F
/-- A collapsing game.  Missing weight is the branch that outputs a fixed preimage and the bit 0. -/
abbrev Game (E F Str Dg : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] := Prog E F (Turn F Str Dg)

section game
open Classical
variable {Str Dg α : Type} [Fintype Str]
/-- B is a projective measurement that gives a preimage of the digest on x, and T is an effect. -/
structure Turn.Ok (h : Str → Dg) (o : Turn F Str Dg) (x : F) : Prop where
  orth : Orth o.B
  pre : ∑ m ∈ univ.filter fun m => h m = o.dig, o.B m x = x
  pos : Pos o.T
  le : o.T ≼ 1
structure Game.Valid (h : Str → Dg) (g : Game E F Str Dg) : Prop where
  wt : ∀ ψ, g.wt ψ ≤ ‖ψ‖ ^ 2
  ok : ∀ k ψ, (g.out k).Ok h (g.K k ψ)
/-- Chance of the bit 1 when nothing is measured minus that when B is measured. -/
def Game.diff (g : Game E F Str Dg) (ψ : E) : ℝ := g.ex (fun o x => ev o.T x - ∑ m, ev o.T (o.B m x)) ψ
/-- The advantage on the initial state ψ. -/
def Game.adv (g : Game E F Str Dg) (ψ : E) : ℝ := |g.diff ψ|
/-- The program that always stops. -/
def Prog.stop : Prog E F α := Prog.meas (fun e : Empty => e.elim) fun _ => 0
@[simp] theorem Prog.ex_stop (f : α → F → ℝ) (ψ : E) : (Prog.stop : Prog E F α).ex f ψ = 0 := by
  simp [Prog.stop]
theorem Game.valid_stop (h : Str → Dg) : Game.Valid h (Prog.stop : Game E F Str Dg) :=
  ⟨fun ψ => by rw [Prog.wt, Prog.ex_stop]; positivity, fun k => k.elim⟩
theorem Game.Valid.after {h : Str → Dg} (p : Prog E F α) (hp : ∀ ψ, p.wt ψ ≤ ‖ψ‖ ^ 2) {g : α → Game F G Str Dg}
    (hg : ∀ a, Game.Valid h (g a)) : Game.Valid h (p.bind g) :=
  ⟨fun ψ => by
    rw [Prog.wt, Prog.ex_bind]
    exact le_trans (Prog.ex_mono _ _ fun k => (hg _).wt _) (hp ψ), fun k ψ => (hg _).ok k.2 (p.K k.1 ψ)⟩
theorem Game.Valid.after' {h : Str → Dg} (p : Prog E F α) (hp : ∀ ψ, p.wt ψ ≤ ‖ψ‖ ^ 2) {g : α → Game F G Str Dg}
    (hg : ∀ k, Game.Valid h (g (p.out k))) : Game.Valid h (p.bind g) :=
  ⟨fun ψ => by
    rw [Prog.wt, Prog.ex_bind]
    exact le_trans (Prog.ex_mono _ _ fun k => (hg _).wt _) (hp ψ), fun k ψ => (hg _).ok k.2 (p.K k.1 ψ)⟩
/-- For an injective hash every valid game has advantage 0. -/
theorem Game.Valid.adv_inj {h : Str → Dg} {g : Game E F Str Dg} (v : g.Valid h) (i : Function.Injective h) (ψ : E) :
    g.adv ψ = 0 := by
  rw [Game.adv, abs_eq_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  have p := (v.ok k ψ).pre
  have q := (v.ok k ψ).orth
  generalize g.K k ψ = y at *
  generalize g.out k = o at *
  show _ - ∑ m, _ = 0
  by_cases e : ∃ m, h m = o.dig
  · obtain ⟨m, e⟩ := e
    rw [Finset.sum_eq_single m (fun m' a ne => absurd (i ((mem_filter.1 a).2.trans e.symm)) ne)
      (fun a => (a (mem_filter.2 ⟨mem_univ _, e⟩)).elim)] at p
    rw [Finset.sum_eq_single m (fun m' _ ne => by
      rw [← p, ← Module.End.mul_apply, q.orth _ _ ne]; simp) (by simp), p, sub_self]
  · rw [Finset.sum_eq_zero fun m a => absurd ⟨m, (mem_filter.1 a).2⟩ e] at p
    simp [← p]
theorem Game.diff_after (p : Prog E F α) (g : α → Game F G Str Dg) (ψ : E) :
    Game.diff (p.bind g) ψ = p.ex (fun a x => Game.diff (g a) x) ψ := Prog.ex_bind _ _ _ _
theorem Game.diff_stop (ψ : E) : Game.diff (Prog.stop : Game E F Str Dg) ψ = 0 := Prog.ex_stop _ _
end game

/-- y ↦ (y, 0). -/
def pin : E →ₗ[ℂ] Pr E F where
  toFun y := pr y 0
  map_add' x y := by rw [pr_add, add_zero]
  map_smul' c x := by rw [RingHom.id_apply, pr_smul, smul_zero]
theorem tstStd_eff (τ : ℝ) (X : G →ₗ[ℂ] G) (x : G) : ev (tstStd τ X) x ≤ ‖x‖ ^ 2 := by
  have m : 0 ≤ (tpar τ).1 := by
    by_cases h : 0 < τ
    · exact (tpar_spec h).pos.le
    · rw [tpar, dif_neg h]
  by_cases h : Pos X ∧ X ≼ 1
  · obtain ⟨a, b, -⟩ := rlz_spec h.1 h.2
    exact test_le_one (piso_of a rfl) b m _ x
  · rw [tstStd, rlz, dif_neg h]
    exact test_le_one (by simp [PIso]) Proj.zero m _ x
theorem Orth.fib {ι κ : Type} [Fintype ι] [DecidableEq κ] {V : ι → E →ₗ[ℂ] E} (h : Orth V) (f : ι → κ) :
    Orth fun a => ∑ m ∈ univ.filter fun m => f m = a, V m := by
  classical
  refine ⟨fun a => h.sum _, fun a b ne => ?_⟩
  rw [h.mul_sum]
  exact Finset.sum_eq_zero fun m hm => by
    simp only [mem_inter, mem_filter] at hm
    exact absurd (hm.1.2.symm.trans hm.2.2) ne

section hy
variable {Vv Str M : Type} [Fintype Vv] [Fintype Str] [DecidableEq Str] [AddCommMonoid M] (lk : Vv → ℕ → Str)
/-- The first l links of a value. -/
def pf (l : ℕ) (v : Vv) : Fin l → Str := fun i => lk v i
theorem link_tele {T : M → ℝ} (T0 : T 0 = 0) (x : Vv → M) (n : ℕ)
    (inj : ∀ m m', x m ≠ 0 → x m' ≠ 0 → pf lk n m = pf lk n m' → m = m') :
    T (∑ m, x m) - ∑ m, T (x m) = ∑ l ∈ range n, ∑ w : Fin l → Str,
      (T (∑ m ∈ univ.filter fun m => pf lk l m = w, x m)
        - ∑ a, T (∑ m ∈ univ.filter fun m => lk m l = a ∧ pf lk l m = w, x m)) := by
  set y : ℕ → ℝ := fun l => ∑ w : Fin l → Str, T (∑ m ∈ univ.filter fun m => pf lk l m = w, x m) with hy
  have s : ∀ l, ∑ w : Fin l → Str, ∑ a, T (∑ m ∈ univ.filter fun m => lk m l = a ∧ pf lk l m = w, x m) = y (l + 1) :=
    fun l => by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type', hy]
      refine Eq.trans ?_ (part_sum T0 x (fun m => (lk m l, pf lk l m)) (pf lk (l + 1)) fun m m' => ?_)
      · simp only [Prod.ext_iff]
      · simp only [Prod.ext_iff, funext_iff, pf, Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last, and_comm]
  have y0 : y 0 = T (∑ m, x m) := by
    simp only [hy]
    rw [Fintype.sum_subsingleton _ (fun i => i.elim0), Finset.filter_true_of_mem fun _ _ => Subsingleton.elim _ _]
  have yn : y n = ∑ m, T (x m) := by
    rw [← Finset.sum_fiberwise univ (pf lk n)]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases e : ∃ m ∈ univ.filter fun m => pf lk n m = w, x m ≠ 0
    · obtain ⟨m, hm, ne⟩ := e
      have z : ∀ m' ∈ univ.filter fun m => pf lk n m = w, m' ≠ m → x m' = 0 := fun m' hm' d => by
        by_contra c; exact d (inj _ _ c ne ((mem_filter.1 hm').2.trans (mem_filter.1 hm).2.symm))
      rw [Finset.sum_eq_single_of_mem m hm z, Finset.sum_eq_single_of_mem m hm fun m' a b => by rw [z m' a b, T0]]
    · push Not at e
      rw [Finset.sum_eq_zero e, T0, Finset.sum_eq_zero fun m hm => by rw [e m hm, T0]]
  simp only [Finset.sum_sub_distrib (s := univ), s]
  rw [← y0, ← yn]
  exact (Finset.sum_range_sub' y n).symm
end hy

/-- How values are chains: links lk v 0, lk v 1, …; place p has len p links; d0 p is the first digest
and sel p l selects the digest of link l from link l − 1. -/
structure Chains (Pl Vv Str Dg : Type) where
  lk : Vv → ℕ → Str
  len : Pl → ℕ
  d0 : Pl → Dg
  sel : Pl → ℕ → Str → Dg
/-- The digest of link l, from the place and the links before. -/
def Chains.dig {Pl Vv Str Dg : Type} (c : Chains Pl Vv Str Dg) (p : Pl) : (l : ℕ) → (Fin l → Str) → Dg
  | 0, _ => c.d0 p
  | l + 1, w => c.sel p (l + 1) (w (Fin.last l))

namespace Supply
open Classical
variable {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  (S : Supply E F Ω Pl Vv) (ch : Chains Pl Vv Str Dg)
/-- The values of the supply are chains of at most k links under h 0, h 1, …, and the links determine the value. -/
structure IsChains (h : ℕ → Str → Dg) (k : ℕ) : Prop where
  len : ∀ p ∈ S.pl, ch.len p ≤ k
  link : ∀ ω ∈ S.s, ∀ p ∈ S.opens ω, ∀ l < ch.len p,
    h l (ch.lk (S.val ω p) l) = ch.dig p l (pf ch.lk l (S.val ω p))
  inj : ∀ ω ∈ S.s, ∀ ω' ∈ S.s, ∀ p ∈ S.opens ω, p ∈ S.opens ω' →
    (∀ l < ch.len p, ch.lk (S.val ω p) l = ch.lk (S.val ω' p) l) → S.val ω p = S.val ω' p
variable (H : E →ₗ[ℂ] E) (ν c : ℝ)
  (dp : (Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E) → Prog (Reg (Bx Pl Vv) E) (Reg (Bx Pl Vv) E) ℝ)
/-- End of the first stage on Ξ: measure the place p (leaving √μ ψ) and the first l links; B is link l;
the second stage is Test on (·, 0, 0). -/
def last (l : ℕ) (μ : ℝ) (tb : Bx Pl Vv) (e : ℝ) : Game (Reg (Bx Pl Vv) E) (Reg (Bx Pl Vv) F) Str Dg :=
  Prog.meas (fun x : Pl × (Fin l → Str) =>
    { dig := ch.dig x.1 l x.2
      B := fun a => ∑ m ∈ univ.filter fun m => ch.lk m l = a, amp (S.Th μ tb x.1 m)
      T := pin† ∘ₗ S.rT H ν c tstStd μ tb e x.1 ∘ₗ pin })
    fun x => if x.1 ∈ S.pl ∧ l < ch.len x.1 then ((√μ : ℝ) : ℂ) •
      ((∑ m ∈ univ.filter fun m => pf ch.lk l m = x.2, amp (S.Th μ tb x.1 m)) ∘ₗ amp S.J ∘ₗ mv x.1 none none) else 0
/-- The game of epoch j and link l: run Fill up to the vector Ξ of epoch j, then the end above. -/
def game (l : ℕ) : ℕ → ℝ → Bx Pl Vv → Game E (Reg (Bx Pl Vv) F) Str Dg
  | 0, μ, tb => if μ < 1 then ((Prog.one () emb).bind fun _ => dp (scale (ν + 2) (S.Hp H μ tb))).bind
      (S.last ch H ν c l μ tb) else Prog.stop
  | j + 1, μ, tb => if μ < 1 then (S.epoch H ν dp μ tb).bind fun t => game l j (5 / 4 * μ) t else Prog.stop
variable {S ch H ν c dp} {h : ℕ → Str → Dg} {k : ℕ}
theorem sum_Th (μ : ℝ) (tb : Bx Pl Vv) (p : Pl) (s : Finset Vv) (Ξ : Reg (Bx Pl Vv) E) :
    ((∑ m ∈ s, amp (S.Th μ tb p m)) ∘ₗ amp S.J ∘ₗ mv p none none) Ξ
      = (∑ m ∈ s, amp (S.Th μ tb p m)) (psi p S.J (S.Th μ tb p) Ξ) := by
  simp only [comp_apply, LinearMap.sum_apply, amp_psi p (S.Th_orth μ tb p)]
theorem last_valid (hc : S.IsChains ch h k) (l : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (tb : Bx Pl Vv) (e : ℝ) :
    Game.Valid (h l) (S.last ch H ν c l μ tb e) := by
  constructor
  · intro Ξ
    refine le_trans ?_ (S.stage_weight hμ tb Ξ)
    rw [Prog.wt, last, Prog.ex_meas, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.univ_inter S.pl,
      ← Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases a : p ∈ S.pl ∧ l < ch.len p
    · simp only [if_pos a, if_pos a.1, LinearMap.smul_apply, nsmul, Real.sq_sqrt hμ, sum_Th, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((((amp_orth (S.Th_orth μ tb p)).fib (pf ch.lk l)).sum_le _ _).trans
        (le_add_of_nonneg_right (sq_nonneg _))) hμ
    · simp only [if_neg a, LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
      split_ifs <;> positivity
  · rintro ⟨p, w⟩ Ξ
    have o := amp_orth (ι := Bx Pl Vv) (S.Th_orth μ tb p)
    refine ⟨o.fib fun m => ch.lk m l, ?_, Pos.conj _ test_pos, fun y => ?_⟩
    · show ∑ a ∈ univ.filter fun a => h l a = ch.dig p l w,
        (∑ m ∈ univ.filter fun m => ch.lk m l = a, amp (S.Th μ tb p m)) ((if p ∈ S.pl ∧ l < ch.len p then ((√μ : ℝ) : ℂ) •
          ((∑ m ∈ univ.filter fun m => pf ch.lk l m = w, amp (S.Th μ tb p m)) ∘ₗ amp S.J ∘ₗ mv p none none) else 0) Ξ)
        = (if p ∈ S.pl ∧ l < ch.len p then ((√μ : ℝ) : ℂ) •
          ((∑ m ∈ univ.filter fun m => pf ch.lk l m = w, amp (S.Th μ tb p m)) ∘ₗ amp S.J ∘ₗ mv p none none) else 0) Ξ
      split_ifs with a
      swap; · simp
      rw [← LinearMap.sum_apply, Finset.sum_fiberwise_eq_sum_filter univ _ (fun m => ch.lk m l), LinearMap.smul_apply, map_smul, comp_apply,
        ← Module.End.mul_apply, o.mul_sum]
      congr 2
      refine Finset.sum_subset inter_subset_right fun m hm hn => ?_
      by_contra ne
      obtain ⟨ω, hω, op, rfl⟩ := S.Th_support (μ := μ) (tb := tb) (p := p) (m := m) fun z => ne (by rw [z]; rfl)
      exact hn (mem_inter.2 ⟨by simpa [← (mem_filter.1 hm).2] using hc.link ω hω p op l a.2, hm⟩)
    · refine (ev_conj _ _ _).trans_le ((tstStd_eff _ _ _).trans_eq ?_)
      rw [ev_one]; exact (pr_norm y 0).trans (by simp)
theorem last_diff (hc : S.IsChains ch h k) {μ : ℝ} (hμ : 0 ≤ μ) (tb : Bx Pl Vv) (e : ℝ) (Ξ : Reg (Bx Pl Vv) E) :
    μ * ∑ p ∈ S.pl, (ev (S.rT H ν c tstStd μ tb e p) (pr (psi p S.J (S.Th μ tb p) Ξ) 0)
      - ∑ m, ev (S.rT H ν c tstStd μ tb e p) (pr (amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ)) 0))
    = ∑ l ∈ range k, Game.diff (S.last ch H ν c l μ tb e) Ξ := by
  simp only [Game.diff, last, Prog.ex_meas, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_subset (subset_univ S.pl) fun p _ hp => by simp [hp]]
  refine Finset.sum_congr rfl fun p hp => ?_
  have o := amp_orth (ι := Bx Pl Vv) (S.Th_orth μ tb p)
  have t := link_tele ch.lk (T := fun y => ev (S.rT H ν c tstStd μ tb e p) (pr y 0)) (ev_zero' _)
    (fun m => amp (S.Th μ tb p m) (psi p S.J (S.Th μ tb p) Ξ)) (ch.len p) fun m m' a a' q => by
      obtain ⟨ω, hω, op, rfl⟩ := S.Th_support (μ := μ) (tb := tb) (p := p) (m := m) fun z => a (by rw [z]; rfl)
      obtain ⟨ω', hω', op', rfl⟩ := S.Th_support (μ := μ) (tb := tb) (p := p) (m := m') fun z => a' (by rw [z]; rfl)
      exact hc.inj ω hω ω' hω' p op op' fun l hl => congrFun q ⟨l, hl⟩
  rw [(S.sum_psi μ tb p Ξ).1] at t
  rw [t, Finset.mul_sum, ← Finset.sum_subset (range_subset_range.2 (hc.len p hp)) fun l _ hl => by
    simp [mt mem_range.2 hl]]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [if_pos (And.intro hp (mem_range.1 hl)), LinearMap.smul_apply, map_smul, ev_vsmul, Real.sq_sqrt hμ, sum_Th,
    ← Finset.mul_sum, ← mul_sub, ev_conj, ← Module.End.mul_apply, o.mul_sum, ← Finset.filter_and]
  simp only [LinearMap.sum_apply]
  rfl
theorem game_diff (hc : S.IsChains ch h k) (j : ℕ) : ∀ μ tb x, 0 < μ →
    S.gap H ν c dp tstStd j μ tb x = ∑ l ∈ range k, Game.diff (S.game ch H ν c dp l j μ tb) x := by
  induction j with
  | zero =>
    intro μ tb x hμ
    simp only [gap, game]
    split_ifs
    · simp only [Game.diff_after, Prog.ex_bind, Prog.ex_one, ups, ← Prog.ex_cmul, ← Prog.ex_sum, last_diff hc hμ.le]
    · simp [Game.diff_stop]
  | succ j ih =>
    intro μ tb x hμ
    simp only [gap, game]
    split_ifs
    · simp only [Game.diff_after, ← Prog.ex_sum, fun t y => ih (5 / 4 * μ) t y (by positivity)]
    · simp [Game.diff_stop]
theorem game_valid (hc : S.IsChains ch h k) (l : ℕ)
    (hw : ∀ μ tb y, 0 < μ → (dp (scale (ν + 2) (S.Hp H μ tb))).wt y ≤ ‖y‖ ^ 2) (j : ℕ) :
    ∀ μ tb, 0 < μ → Game.Valid (h l) (S.game ch H ν c dp l j μ tb) := by
  induction j with
  | zero =>
    intro μ tb hμ; rw [game]; split_ifs
    · refine Game.Valid.after _ (fun x => ?_) (last_valid hc l hμ.le tb)
      rw [Prog.wt, Prog.ex_bind, Prog.ex_one, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact hw μ tb _ hμ
    · exact Game.valid_stop _
  | succ j ih =>
    intro μ tb hμ; rw [game]; split_ifs
    · refine Game.Valid.after _ (fun x => ?_) fun t => ih _ t (by positivity)
      rw [epoch_wt, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact hw μ tb _ hμ
    · exact Game.valid_stop _

variable (S ch H ν) in
/-- The game of Fill for epoch j and link l. -/
def FGame (ζ N N' : ℝ) (J n C : ℕ) (j l : ℕ) : Game E (Reg (Bx Pl Vv) F) Str Dg :=
  S.game ch H ν (ζ / (4 * J * N)) (dpStd n C) l j (ζ / (2 * N')) fun _ => none
variable {ζ N N' : ℝ} {J n C : ℕ}
theorem Gap_eq (hc : S.IsChains ch h k) (p : FillPar ν ζ N N' J n C) (j : ℕ) (x : E) :
    S.Gap H ν ζ N N' J n C j x = ∑ l ∈ range k, Game.diff (S.FGame ch H ν ζ N N' J n C j l) x :=
  game_diff hc j _ _ x (div_pos p.ζ0 (by linarith [p.N1]))
theorem FGame_valid (hc : S.IsChains ch h k) (hH : Pos H) (hle : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2)
    (p : FillPar ν ζ N N' J n C) (j l : ℕ) : Game.Valid (h l) (S.FGame ch H ν ζ N N' J n C j l) :=
  game_valid hc l (fun μ tb y hμ => (S.dephH hH p.ν0 hle (dpStd_ok p.two C) (by positivity) (window_ok p) hμ tb).wt_le y)
    j _ _ (div_pos p.ζ0 (by linarith [p.N1]))
theorem IsChains.collide (hc : S.IsChains ch h k) {ω ω' : Ω} (a : ω ∈ S.s) (a' : ω' ∈ S.s) {p : Pl}
    (o : p ∈ S.opens ω) (o' : p ∈ S.opens ω') (ne : S.val ω p ≠ S.val ω' p) : ∃ l < ch.len p,
    ch.lk (S.val ω p) l ≠ ch.lk (S.val ω' p) l ∧ h l (ch.lk (S.val ω p) l) = h l (ch.lk (S.val ω' p) l) := by
  have ex : ∃ l, l < ch.len p ∧ ch.lk (S.val ω p) l ≠ ch.lk (S.val ω' p) l := by
    by_contra c; push Not at c; exact ne (hc.inj ω a ω' a' p o o' c)
  have s := Nat.find_spec ex
  refine ⟨_, s.1, s.2, ?_⟩
  rw [hc.link ω a p o _ s.1, hc.link ω' a' p o' _ s.1]
  congr 1; funext i
  by_contra c; exact Nat.find_min ex i.2 ⟨i.2.trans s.1, c⟩
end Supply

/-- The setting of the Fill bound for one value of the outcomes. -/
structure FillIn (E F Ω Pl Vv Str Dg : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] where
  S : Supply E F Ω Pl Vv
  ch : Chains Pl Vv Str Dg
  H : E →ₗ[ℂ] E
  (ν ζ N N' : ℝ)
  (J n C : ℕ)
namespace FillIn
open Classical
variable {Ω Pl Vv Str Dg α : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  (s : FillIn E F Ω Pl Vv Str Dg)
structure Ok (h : ℕ → Str → Dg) (k : ℕ) : Prop where
  pos : Pos s.H
  le : ∀ x, ev s.H x ≤ s.ν * ‖x‖ ^ 2
  par : FillPar s.ν s.ζ s.N s.N' s.J s.n s.C
  places : (s.S.pl.card : ℝ) ≤ s.N
  opens : ∀ ω ∈ s.S.s, ((s.S.opens ω).card : ℝ) ≤ s.N'
  chains : s.S.IsChains s.ch h k
def fill : Prog E E (Bx Pl Vv) := s.S.Fill s.H s.ν s.ζ s.N' s.J s.n s.C
def game (j l : ℕ) : Game E (Reg (Bx Pl Vv) F) Str Dg :=
  if j < s.J then s.S.FGame s.ch s.H s.ν s.ζ s.N s.N' s.J s.n s.C j l else Prog.stop
/-- H + V̌ − V̌^tb. -/
def after (tb : Bx Pl Vv) : E →ₗ[ℂ] E :=
  s.H + ∑ ω ∈ s.S.s, s.S.Vc ω - ∑ ω ∈ s.S.s.filter (s.S.full tb), s.S.Vc ω
variable {s} {h : ℕ → Str → Dg} {k : ℕ}
theorem Ok.valid (o : s.Ok h k) (j l : ℕ) : Game.Valid (h l) (s.game j l) := by
  rw [game]; split_ifs
  exacts [Supply.FGame_valid o.chains o.pos o.le o.par j l, Game.valid_stop _]
theorem Ok.gaps (o : s.Ok h k) {Jm : ℕ} (hJ : s.J ≤ Jm) (x : E) :
    ∑ j ∈ range s.J, s.S.Gap s.H s.ν s.ζ s.N s.N' s.J s.n s.C j x
      = ∑ j ∈ range Jm, ∑ l ∈ range k, Game.diff (s.game j l) x := by
  rw [← Finset.sum_subset (range_subset_range.2 hJ) fun j _ hj => by
    simp [game, mt mem_range.2 hj, Game.diff_stop]]
  exact Finset.sum_congr rfl fun j hj => by simp only [game, if_pos (mem_range.1 hj), Supply.Gap_eq o.chains o.par]
/-- The Fill bound after any program p₀. -/
theorem fill_bound_after (p₀ : Prog G E α) (s : α → FillIn E F Ω Pl Vv Str Dg) (o : ∀ a, (s a).Ok h k) {Jm : ℕ}
    (hJ : ∀ a, (s a).J ≤ Jm) (ψ : G) (Clp : ℕ → ℝ)
    (hC : ∀ j < Jm, ∀ l < k, Game.adv (p₀.bind fun a => (s a).game j l) ψ ≤ Clp l) :
    p₀.ex (fun a x => (‖x‖ ^ 2 - (s a).fill.wt x) + (s a).fill.ex (fun tb y => ev ((s a).after tb) y) x) ψ
      ≤ p₀.ex (fun a x => ev (s a).H x + (s a).ζ * ‖x‖ ^ 2) ψ + Jm / 2 * ∑ l ∈ range k, Clp l := by
  refine (Prog.ex_mono (g := fun a x => (ev (s a).H x + (s a).ζ * ‖x‖ ^ 2)
    + 6 / 14.21 * ∑ j ∈ range Jm, ∑ l ∈ range k, Game.diff ((s a).game j l) x) _ _ fun i => ?_).trans ?_
  · rw [← (o _).gaps (hJ _)]
    exact ((s _).S.Fill_spec (o _).pos (o _).le (o _).par (o _).places (o _).opens).bound _
  · rw [Prog.ex_plus, Prog.ex_cmul]
    simp only [Prog.ex_sum, ← Game.diff_after]
    have a : ∑ j ∈ range Jm, ∑ l ∈ range k, Game.diff (p₀.bind fun a => (s a).game j l) ψ
        ≤ ∑ j ∈ range Jm, ∑ l ∈ range k, Clp l := Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl =>
      (le_abs_self _).trans (hC j (mem_range.1 hj) l (mem_range.1 hl))
    have b : 0 ≤ ∑ j ∈ range Jm, ∑ l ∈ range k, Clp l := Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun l hl =>
      (abs_nonneg _).trans (hC j (mem_range.1 hj) l (mem_range.1 hl))
    rw [Finset.sum_const, card_range, nsmul_eq_mul] at a b
    linarith
end FillIn

end QuantumRewinding
