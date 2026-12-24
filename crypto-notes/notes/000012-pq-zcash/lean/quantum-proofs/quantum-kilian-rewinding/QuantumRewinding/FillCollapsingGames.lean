import QuantumRewinding.CollapsingGames
import QuantumRewinding.FillLemma
/-! The fill lemma with its collapsing games. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section fin
open Classical
variable {Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  (pl : Finset Pl) (ch : Chains Pl Vv Str Dg) (Θ : Pl → Vv → F →ₗ[ℂ] F) (Ψ : Pl → E →ₗ[ℂ] F) (T : Pl → F →ₗ[ℂ] F)
/-- Measure the place p (Kraus operator Ψ p) and the first l links of its value; B is link l; second stage T p. -/
def endG (l : ℕ) : Game E F Str Dg :=
  Prog.meas (fun x : Pl × (Fin l → Str) =>
    { dig := ch.dig x.1 l x.2, B := fun a => ∑ m ∈ univ.filter fun m => ch.lk m l = a, Θ x.1 m, T := T x.1 })
    fun x => if x.1 ∈ pl ∧ l < ch.len x.1 then (∑ m ∈ univ.filter fun m => pf ch.lk l m = x.2, Θ x.1 m) ∘ₗ Ψ x.1 else 0
variable {pl ch Θ Ψ T} (o : ∀ p, Orth (Θ p))
include o
theorem endG_wt {l : ℕ} (w : ∀ x, ∑ p ∈ pl, ‖Ψ p x‖ ^ 2 ≤ ‖x‖ ^ 2) (Ξ : E) : (endG pl ch Θ Ψ T l).wt Ξ ≤ ‖Ξ‖ ^ 2 := by
  refine le_trans ?_ (w Ξ)
  rw [Prog.wt, endG, Prog.ex_meas, Fintype.sum_prod_type, ← Finset.univ_inter pl,
    ← Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases a : p ∈ pl ∧ l < ch.len p
  · simp only [if_pos a, if_pos a.1, comp_apply]
    exact ((o p).fib (pf ch.lk l)).sum_le _ _
  · simp only [if_neg a, LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
    split_ifs <;> positivity
theorem endG_valid {h : Str → Dg} {l : ℕ} (w : ∀ x, ∑ p ∈ pl, ‖Ψ p x‖ ^ 2 ≤ ‖x‖ ^ 2) (e : ∀ p, Pos (T p) ∧ T p ≼ 1)
    (c : ∀ p m, Θ p m ≠ 0 → l < ch.len p → h (ch.lk m l) = ch.dig p l (pf ch.lk l m)) :
    Game.Valid h (endG pl ch Θ Ψ T l) := by
  constructor
  · exact endG_wt o w
  · rintro ⟨p, w⟩ Ξ
    refine ⟨(o p).fib fun m => ch.lk m l, ?_, (e p).1, (e p).2⟩
    show ∑ a ∈ univ.filter fun a => h a = ch.dig p l w,
        (∑ m ∈ univ.filter fun m => ch.lk m l = a, Θ p m) ((if p ∈ pl ∧ l < ch.len p then
          (∑ m ∈ univ.filter fun m => pf ch.lk l m = w, Θ p m) ∘ₗ Ψ p else 0) Ξ)
        = (if p ∈ pl ∧ l < ch.len p then (∑ m ∈ univ.filter fun m => pf ch.lk l m = w, Θ p m) ∘ₗ Ψ p else 0) Ξ
    split_ifs with a
    swap; · simp
    rw [← LinearMap.sum_apply, Finset.sum_fiberwise_eq_sum_filter univ _ (fun m => ch.lk m l), comp_apply,
      ← Module.End.mul_apply, (o p).mul_sum]
    congr 1
    refine Finset.sum_subset inter_subset_right fun m hm hn => ?_
    by_contra ne
    exact hn (mem_inter.2 ⟨by simpa [← (mem_filter.1 hm).2] using c p m ne a.2, hm⟩)
theorem endG_diff {k : ℕ} (len : ∀ p ∈ pl, ch.len p ≤ k) (x : E) (s : ∀ p, ∑ m, Θ p m (Ψ p x) = Ψ p x)
    (inj : ∀ p m m', Θ p m ≠ 0 → Θ p m' ≠ 0 → (∀ l < ch.len p, ch.lk m l = ch.lk m' l) → m = m') :
    ∑ p ∈ pl, (ev (T p) (Ψ p x) - ∑ m, ev (T p) (Θ p m (Ψ p x))) = ∑ l ∈ range k, Game.diff (endG pl ch Θ Ψ T l) x := by
  simp only [Game.diff, endG, Prog.ex_meas, Fintype.sum_prod_type]
  rw [Finset.sum_comm, ← Finset.sum_subset (subset_univ pl) fun p _ hp => by simp [hp]]
  refine Finset.sum_congr rfl fun p hp => ?_
  have t := link_tele ch.lk (T := ev (T p)) (ev_zero' _) (fun m => Θ p m (Ψ p x)) (ch.len p) fun m m' a a' q =>
    inj p m m' (fun z => a (by rw [z]; rfl)) (fun z => a' (by rw [z]; rfl)) fun l hl => congrFun q ⟨l, hl⟩
  rw [s] at t
  rw [t, ← Finset.sum_subset (range_subset_range.2 (len p hp)) fun l _ hl => by simp [mt mem_range.2 hl]]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun w _ => ?_
  simp only [if_pos (And.intro hp (mem_range.1 hl)), comp_apply, ← Module.End.mul_apply, (o p).mul_sum,
    ← Finset.filter_and]
  simp only [LinearMap.sum_apply]
end fin

/-- (y₁, y₀) ↦ (y₁, y₀, 0). -/
def pin2 : Reg Bool F →ₗ[ℂ] Pr F (Pr F E) where
  toFun y := pr (y true) (pr (y false) 0)
  map_add' x y := by rw [pr_add, pr_add, add_zero]; rfl
  map_smul' c x := by rw [RingHom.id_apply, pr_smul, pr_smul, smul_zero]; rfl

namespace Supply
open Classical
variable {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  (S : Supply E F Ω Pl Vv) (ch : Chains Pl Vv Str Dg) (H : E →ₗ[ℂ] E) (ν c : ℝ)
  (dp : (Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E) → Prog (Reg (Bx Pl Vv) E) (Reg (Bx Pl Vv) E) ℝ)
/-- Ξ ↦ √μ (ψ, ψ'). -/
def gΨ (μ : ℝ) (tb : Bx Pl Vv) (p : Pl) : Reg (Bx Pl Vv) E →ₗ[ℂ] Reg Bool (Reg (Bx Pl Vv) F) :=
  ((√μ : ℝ) : ℂ) • col fun b : Bool => cond b (amp (∑ m, S.Th μ tb p m) ∘ₗ amp S.J ∘ₗ mv p none none)
    (∑ m, amp (S.Th μ tb p m) ∘ₗ amp S.J ∘ₗ mv p none (some m))
def glast (l : ℕ) (μ : ℝ) (tb : Bx Pl Vv) (e : ℝ) : Game (Reg (Bx Pl Vv) E) (Reg Bool (Reg (Bx Pl Vv) F)) Str Dg :=
  endG S.pl ch (fun p m => amp (amp (S.Th μ tb p m))) (S.gΨ μ tb)
    (fun p => pin2† ∘ₗ S.gT H ν c tstStd μ tb e p ∘ₗ pin2) l
/-- The game of epoch j and link l. -/
def ggame (l : ℕ) : ℕ → ℝ → Bx Pl Vv → Game E (Reg Bool (Reg (Bx Pl Vv) F)) Str Dg
  | 0, μ, tb => if μ < 1 then ((Prog.one () emb).bind fun _ => dp (scale (ν - 6 / 7 + 2) (S.Hp (S.gH H) μ tb))).bind
      (S.glast ch H ν c l μ tb) else Prog.stop
  | j + 1, μ, tb => if μ < 1 then (S.epoch (S.gH H) (ν - 6 / 7) dp μ tb).bind fun t => ggame l j (5 / 4 * μ) t
      else Prog.stop
variable {S ch H ν c dp} {h : ℕ → Str → Dg} {k : ℕ}
theorem gΨ_t (μ : ℝ) (tb : Bx Pl Vv) (p : Pl) (Ξ : Reg (Bx Pl Vv) E) :
    S.gΨ μ tb p Ξ true = ((√μ : ℝ) : ℂ) • psi p S.J (S.Th μ tb p) Ξ := rfl
theorem gΨ_f (μ : ℝ) (tb : Bx Pl Vv) (p : Pl) (Ξ : Reg (Bx Pl Vv) E) :
    S.gΨ μ tb p Ξ false = ((√μ : ℝ) : ℂ) • psi' p S.J (S.Th μ tb p) Ξ := by
  show ((√μ : ℝ) : ℂ) • (∑ m, amp (S.Th μ tb p m) ∘ₗ amp S.J ∘ₗ mv p none (some m)) Ξ = _
  rw [LinearMap.sum_apply]; rfl
theorem Th_amp_amp {μ : ℝ} {tb : Bx Pl Vv} {p : Pl} {m : Vv}
    (a : (amp (amp (S.Th μ tb p m)) : Reg Bool (Reg (Bx Pl Vv) F) →ₗ[ℂ] _) ≠ 0) :
    ∃ ω ∈ S.s, p ∈ S.opens ω ∧ S.val ω p = m := S.Th_support fun z => a (by rw [z]; rfl)
theorem gΨ_wt {μ : ℝ} (hμ : 0 ≤ μ) (tb : Bx Pl Vv) (Ξ) : ∑ p ∈ S.pl, ‖S.gΨ μ tb p Ξ‖ ^ 2 ≤ ‖Ξ‖ ^ 2 := by
  refine le_of_eq_of_le ?_ (S.stage_weight hμ tb Ξ)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [reg_norm (S.gΨ μ tb p Ξ), Fintype.sum_bool, gΨ_t, gΨ_f, nsmul, nsmul, Real.sq_sqrt hμ, mul_add]
theorem gT_eff (μ : ℝ) (tb : Bx Pl Vv) (e : ℝ) (p : Pl) : Pos (pin2† ∘ₗ S.gT H ν c tstStd μ tb e p ∘ₗ pin2) ∧
    pin2† ∘ₗ S.gT H ν c tstStd μ tb e p ∘ₗ pin2 ≼ 1 :=
  ⟨Pos.conj _ test_pos, fun y => (ev_conj _ _ _).trans_le ((tstStd_eff _ _ _).trans_eq (by
    rw [ev_one, reg_norm y, Fintype.sum_bool]
    exact (pr_norm _ _).trans (by rw [pr_norm]; simp)))⟩
theorem glast_valid (hc : S.IsChains ch h k) (l : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (tb : Bx Pl Vv) (e : ℝ) :
    Game.Valid (h l) (S.glast ch H ν c l μ tb e) :=
  endG_valid (fun p => amp_orth (amp_orth (S.Th_orth μ tb p))) (gΨ_wt hμ tb) (gT_eff μ tb e) fun p m a hl => by
    obtain ⟨ω, hω, op, rfl⟩ := Th_amp_amp a
    exact hc.link ω hω p op l hl
theorem glast_diff (hc : S.IsChains ch h k) {μ : ℝ} (hμ : 0 ≤ μ) (tb : Bx Pl Vv) (e : ℝ) (Ξ : Reg (Bx Pl Vv) E) :
    μ * S.gdiff H ν c tstStd μ tb e Ξ = ∑ l ∈ range k, Game.diff (S.glast ch H ν c l μ tb e) Ξ := by
  refine Eq.trans ?_ (endG_diff (fun p => amp_orth (amp_orth (S.Th_orth μ tb p))) hc.len Ξ (fun p => ?_)
    fun p m m' a a' q => ?_)
  · rw [gdiff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have k : ∀ a b, μ * ev (S.gT H ν c tstStd μ tb e p) (pr a (pr b 0))
        = ev (S.gT H ν c tstStd μ tb e p) (pr (((√μ : ℝ) : ℂ) • a) (pr (((√μ : ℝ) : ℂ) • b) 0)) := fun a b => by
      rw [← smul_zero ((√μ : ℝ) : ℂ), ← pr_smul, ← pr_smul, ev_vsmul, Real.sq_sqrt hμ, smul_zero]
    simp only [mul_sub, Finset.mul_sum, k, ev_conj, ← map_smul, ← gΨ_t, ← gΨ_f]
    rfl
  · rw [← LinearMap.sum_apply, amp_sum]
    ext1 b
    rw [amp_ap]
    cases b
    · rw [gΨ_f, map_smul, LinearMap.sum_apply, (S.sum_psi μ tb p Ξ).2]
    · rw [gΨ_t, map_smul, LinearMap.sum_apply, (S.sum_psi μ tb p Ξ).1]
  · obtain ⟨ω, hω, op, rfl⟩ := Th_amp_amp a
    obtain ⟨ω', hω', op', rfl⟩ := Th_amp_amp a'
    exact hc.inj ω hω ω' hω' p op op' q
theorem ggame_diff (hc : S.IsChains ch h k) (j : ℕ) : ∀ μ tb x, 0 < μ →
    S.ggap H ν c dp tstStd j μ tb x = ∑ l ∈ range k, Game.diff (S.ggame ch H ν c dp l j μ tb) x := by
  induction j with
  | zero =>
    intro μ tb x hμ
    simp only [ggap, ggame]
    split_ifs
    · simp only [Game.diff_after, Prog.ex_bind, Prog.ex_one, gups, ← Prog.ex_sum, ← glast_diff hc hμ.le, Prog.ex_cmul]
    · simp [Game.diff_stop]
  | succ j ih =>
    intro μ tb x hμ
    simp only [ggap, ggame]
    split_ifs
    · simp only [Game.diff_after, ← Prog.ex_sum, fun t y => ih (5 / 4 * μ) t y (by positivity)]
    · simp [Game.diff_stop]
theorem ggame_valid (hc : S.IsChains ch h k) (l : ℕ)
    (hw : ∀ μ tb y, 0 < μ → (dp (scale (ν - 6 / 7 + 2) (S.Hp (S.gH H) μ tb))).wt y ≤ ‖y‖ ^ 2) (j : ℕ) :
    ∀ μ tb, 0 < μ → Game.Valid (h l) (S.ggame ch H ν c dp l j μ tb) := by
  induction j with
  | zero =>
    intro μ tb hμ; rw [ggame]; split_ifs
    · refine Game.Valid.after _ (fun x => ?_) (glast_valid hc l hμ.le tb)
      rw [Prog.wt, Prog.ex_bind, Prog.ex_one, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact hw μ tb _ hμ
    · exact Game.valid_stop _
  | succ j ih =>
    intro μ tb hμ; rw [ggame]; split_ifs
    · refine Game.Valid.after _ (fun x => ?_) fun t => ih _ t (by positivity)
      rw [epoch_wt, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact hw μ tb _ hμ
    · exact Game.valid_stop _
end Supply

namespace FillIn
open Classical
variable {Ω Pl Vv Str Dg α : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  (s : FillIn E F Ω Pl Vv Str Dg)
/-- The setting of the fill lemma, with t = N'. -/
structure GOk (h : ℕ → Str → Dg) (k : ℕ) : Prop where
  pos : Pos s.H
  le : ∀ x, ev s.H x ≤ s.ν * ‖x‖ ^ 2
  par : GPar s.ν s.ζ s.N s.N' s.J s.n s.C
  places : (s.S.pl.card : ℝ) ≤ s.N
  opens : ∀ ω ∈ s.S.s, ((s.S.opens ω).card : ℝ) ≤ s.N'
  chains : s.S.IsChains s.ch h k
def gfill : Prog E E (Bx Pl Vv) := s.S.gfill s.H s.ν (dpStd s.n s.C) s.J (s.ζ / (2 * s.N')) fun _ => none
def ggame (j l : ℕ) : Game E (Reg Bool (Reg (Bx Pl Vv) F)) Str Dg :=
  s.S.ggame s.ch s.H s.ν (s.ζ / (3 * s.J * s.N)) (dpStd s.n s.C) l j (s.ζ / (2 * s.N')) fun _ => none
variable {s} {h : ℕ → Str → Dg} {k : ℕ} (o : s.GOk h k)
include o
theorem GOk.μ0 : 0 < s.ζ / (2 * s.N') := div_pos o.par.ζ0 (by linarith [o.par.t1])
theorem GOk.valid (j l : ℕ) : Game.Valid (h l) (s.ggame j l) :=
  Supply.ggame_valid o.chains l (fun μ tb y hμ =>
    (s.S.gdeph o.pos o.par.ν0 o.le (dpStd_ok o.par.two _) (by positivity) o.par.res hμ tb).wt_le y) j _ _ o.μ0
theorem GOk.wt (x : E) : s.gfill.wt x ≤ ‖x‖ ^ 2 :=
  s.S.gfill_wt o.pos o.par.ν0 o.le (dpStd_ok o.par.two _) (by positivity) o.par.res _ _ _ x o.μ0
theorem GOk.inv {𝒦 : Submodule ℂ E} (h1 : ∀ v ∈ 𝒦, s.H v ∈ 𝒦) (h2 : ∀ ω ∈ s.S.s, ∀ v ∈ 𝒦, s.S.Vc ω v ∈ 𝒦) (i) :
    ∀ v ∈ 𝒦, s.gfill.K i v ∈ 𝒦 := fun v hv =>
  (s.S.gfill_inv o.pos o.par.ν0 o.le (dpStd_ok o.par.two _) (by positivity) o.par.res h1 h2 _ _ _ o.μ0 i v hv).1
theorem GOk.ent (i) (x : E) (ne : s.gfill.K i x ≠ 0) : s.S.ent (s.gfill.out i) :=
  (s.S.gfill_inv o.pos o.par.ν0 o.le (dpStd_ok o.par.two _) (by positivity) o.par.res (𝒦 := ⊤) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) _ _ _ o.μ0 i x trivial).2 (fun _ _ e => by simp at e) ne
theorem GOk.spec (x : E) : (‖x‖ ^ 2 - s.gfill.wt x) + s.gfill.ex
        (fun tb y => ev (s.H + (1 - ∑ ω ∈ s.S.s.filter (s.S.full tb), s.S.Vc ω)) y) x
      ≤ ev (s.H + (1 - ∑ ω ∈ s.S.s, s.S.Vc ω)) x
        + (s.ζ * ‖x‖ ^ 2 + 0.461 * ∑ j ∈ range s.J, ∑ l ∈ range k, Game.diff (s.ggame j l) x) ∧
      0 ≤ s.ζ * ‖x‖ ^ 2 + 0.461 * ∑ j ∈ range s.J, ∑ l ∈ range k, Game.diff (s.ggame j l) x := by
  have p := o.par
  have ζ0 := p.ζ0
  have t0 : 0 < s.N' := one_pos.trans_le p.t1
  simp only [ggame, ← Supply.ggame_diff o.chains _ _ _ _ o.μ0]
  refine s.S.gfill_spec o.pos p.ν0 o.le (dpStd_ok p.two _) (by positivity) p.res ζ0 o.places t0 p.tN o.opens p.J0 ?_ rfl
    (by positivity) p.turns tstStd_all x
  have := p.epochs
  rw [div_le_iff₀ ζ0] at this
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
omit o in
/-- The fill lemma, for every set 𝒢 of earlier outcomes. -/
theorem fill_lemma (p₀ : Prog G E α) (ψ : G) (hp : p₀.wt ψ ≤ 1) (s : α → FillIn E F Ω Pl Vv Str Dg)
    (o : ∀ a, (s a).GOk h k) {ζ Clp : ℝ} {J : ℕ} (hζ : 0 ≤ ζ) (e : ∀ a, (s a).ζ = ζ ∧ (s a).J = J)
    (hC : ∀ j < J, ∀ l < k, Game.adv (p₀.bind fun a => (s a).ggame j l) ψ ≤ Clp) (𝒢 : α → Prop) :
    p₀.ex (fun a x => if 𝒢 a then (‖x‖ ^ 2 - (s a).gfill.wt x) + (s a).gfill.ex
        (fun tb y => ev ((s a).H + (1 - ∑ ω ∈ (s a).S.s.filter ((s a).S.full tb), (s a).S.Vc ω)) y) x else 0) ψ
      ≤ p₀.ex (fun a x => if 𝒢 a then ev ((s a).H + (1 - ∑ ω ∈ (s a).S.s, (s a).S.Vc ω)) x else 0) ψ
        + (ζ + 1 / 2 * J * k * Clp) := by
  refine (Prog.ex_mono (g := fun a x => (if 𝒢 a then ev ((s a).H + (1 - ∑ ω ∈ (s a).S.s, (s a).S.Vc ω)) x else 0)
    + (ζ * ‖x‖ ^ 2 + 0.461 * ∑ j ∈ range J, ∑ l ∈ range k, Game.diff ((s a).ggame j l) x)) _ _ fun i => ?_).trans ?_
  · have t := (o (p₀.out i)).spec (p₀.K i ψ)
    rw [(e _).1, (e _).2] at t
    split_ifs
    · exact t.1
    · rw [zero_add]; exact t.2
  · simp only [Prog.ex_plus, Prog.ex_cmul, Prog.ex_sum, ← Game.diff_after]
    have a : ∑ j ∈ range J, ∑ l ∈ range k, Game.diff (p₀.bind fun a => (s a).ggame j l) ψ
        ≤ ∑ j ∈ range J, ∑ l ∈ range k, Clp := Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl =>
      (le_abs_self _).trans (hC j (mem_range.1 hj) l (mem_range.1 hl))
    have b : 0 ≤ ∑ j ∈ range J, ∑ l ∈ range k, Clp := Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun l hl =>
      (abs_nonneg _).trans (hC j (mem_range.1 hj) l (mem_range.1 hl))
    simp only [Finset.sum_const, card_range, nsmul_eq_mul] at a b
    have c := mul_le_of_le_one_right hζ hp
    rw [Prog.wt] at c
    linarith
omit o in
/-- The fill lemma, for every set 𝒢 of earlier outcomes, with the signed advantages. -/
theorem fill_lemma_signed (p₀ : Prog G E α) (ψ : G) (hp : p₀.wt ψ ≤ 1) (s : α → FillIn E F Ω Pl Vv Str Dg)
    (o : ∀ a, (s a).GOk h k) {ζ : ℝ} {J : ℕ} (hζ : 0 ≤ ζ) (e : ∀ a, (s a).ζ = ζ ∧ (s a).J = J)
    (𝒢 : α → Prop) :
    p₀.ex (fun a x => if 𝒢 a then (‖x‖ ^ 2 - (s a).gfill.wt x) + (s a).gfill.ex
        (fun tb y => ev ((s a).H + (1 - ∑ ω ∈ (s a).S.s.filter ((s a).S.full tb), (s a).S.Vc ω)) y) x else 0) ψ
      ≤ p₀.ex (fun a x => if 𝒢 a then ev ((s a).H + (1 - ∑ ω ∈ (s a).S.s, (s a).S.Vc ω)) x else 0) ψ
        + (ζ + 0.461 * ∑ j ∈ range J, ∑ l ∈ range k, Game.diff (p₀.bind fun a => (s a).ggame j l) ψ) := by
  refine (Prog.ex_mono (g := fun a x => (if 𝒢 a then ev ((s a).H + (1 - ∑ ω ∈ (s a).S.s, (s a).S.Vc ω)) x else 0)
    + (ζ * ‖x‖ ^ 2 + 0.461 * ∑ j ∈ range J, ∑ l ∈ range k, Game.diff ((s a).ggame j l) x)) _ _ fun i => ?_).trans ?_
  · have t := (o (p₀.out i)).spec (p₀.K i ψ)
    rw [(e _).1, (e _).2] at t
    split_ifs
    · exact t.1
    · rw [zero_add]; exact t.2
  · simp only [Prog.ex_plus, Prog.ex_cmul, Prog.ex_sum, ← Game.diff_after]
    have c := mul_le_of_le_one_right hζ hp
    rw [Prog.wt] at c
    linarith
end FillIn

end QuantumRewinding
