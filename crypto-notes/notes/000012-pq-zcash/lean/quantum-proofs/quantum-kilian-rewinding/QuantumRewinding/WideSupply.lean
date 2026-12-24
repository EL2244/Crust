import QuantumRewinding.CountedRuns
/-! A supply whose target also records the verifier's decision gives the same Fill and games with the same differences. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical

variable {E F G H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- A ⊕ B. -/
def pmap {E' F' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (A : E →ₗ[ℂ] E') (B : F →ₗ[ℂ] F') : Pr E F →ₗ[ℂ] Pr E' F' where
  toFun x := pr (A x.fst) (B x.snd)
  map_add' x y := by rw [pr_add, ← map_add, ← map_add]; rfl
  map_smul' c x := by rw [RingHom.id_apply, pr_smul, ← map_smul, ← map_smul]; rfl
section
variable {E' F' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
theorem pmap_ap (A : E →ₗ[ℂ] E') (B : F →ₗ[ℂ] F') (x : Pr E F) : pmap A B x = pr (A x.fst) (B x.snd) := rfl
theorem adj_pmap (A : E →ₗ[ℂ] E') (B : F →ₗ[ℂ] F') : (pmap A B)† = pmap A† B† := by
  symm; rw [eq_adjoint_iff]; intro x y
  rw [pmap_ap, pr_inner, adjoint_inner_left, adjoint_inner_left]; rfl
end
theorem tst_lift {X : F →ₗ[ℂ] F} {X' : G →ₗ[ℂ] G} (hX : Pos X) (k : X ≼ 1) (hX' : Pos X') (k' : X' ≼ 1) {ι : F →ₗ[ℂ] G}
    (hι : ι† ∘ₗ ι = 1) (e : ∀ x, X' (ι x) = ι (X x)) (τ : ℝ) (y : F) : ev (tstStd τ X') (ι y) = ev (tstStd τ X) y := by
  obtain ⟨a, b, d⟩ := rlz_spec hX k
  obtain ⟨a', b', d'⟩ := rlz_spec hX' k'
  have i : ∀ x, ι† (ι x) = x := LinearMap.congr_fun hι
  have a2 : ((rlz X').1 ∘ₗ ι)† ∘ₗ (rlz X').1 ∘ₗ ι = 1 := LinearMap.ext fun x => by
    rw [adjoint_comp]; exact (congrArg ι† (LinearMap.congr_fun a' (ι x))).trans (i x)
  have d2 : ((rlz X').1 ∘ₗ ι)† ∘ₗ (rlz X').2 ∘ₗ (rlz X').1 ∘ₗ ι = X := LinearMap.ext fun x => by
    rw [adjoint_comp]; exact (congrArg ι† ((LinearMap.congr_fun d' (ι x)).trans (e x))).trans (i _)
  have r : ∀ j (x : F × F), (rot2 X')^[j] (ι x.1, ι x.2) = (ι ((rot2 X)^[j] x).1, ι ((rot2 X)^[j] x).2) := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]; simp [rot2, e]
  have q : ∀ j, (Rot (rlz X').1 (rlz X').2 ^ j) ((rlz X').1 (ι y))
      = (Rot ((rlz X').1 ∘ₗ ι) (rlz X').2 ^ j) (((rlz X').1 ∘ₗ ι) y) := fun j => by
    rw [show (rlz X').1 (ι y) = two (rlz X').1 (rlz X').2 (ι y, ι y) by simp [two_ap],
      show ((rlz X').1 ∘ₗ ι) y = two ((rlz X').1 ∘ₗ ι) (rlz X').2 (y, y) by simp [two_ap], two_rot a' b' d',
      two_rot a2 b' d2, r j (y, y), two_ap, two_ap]
    rfl
  rw [tstStd, tstStd, test_indep a b d a2 b' d2, ev_test, ev_test]
  simp only [testK, LinearMap.smul_apply, LinearMap.sum_apply, q]
theorem endG_lift {Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
    {pl : Finset Pl} {ch : Chains Pl Vv Str Dg} {Θ : Pl → Vv → F →ₗ[ℂ] F} {Ψ : Pl → E →ₗ[ℂ] F} {T : Pl → F →ₗ[ℂ] F}
    {Θ' : Pl → Vv → G →ₗ[ℂ] G} {Ψ' : Pl → E →ₗ[ℂ] G} {T' : Pl → G →ₗ[ℂ] G} (C : F →ₗ[ℂ] G) (o : ∀ p, Orth (Θ' p))
    (w : ∀ x, ∑ p ∈ pl, ‖Ψ' p x‖ ^ 2 ≤ ‖x‖ ^ 2) (e : ∀ p, Pos (T' p) ∧ T' p ≼ 1) (a : ∀ p m y, Θ' p m (C y) = C (Θ p m y))
    (b : ∀ p x, Ψ' p x = C (Ψ p x)) (t : ∀ p ∈ pl, ∀ y, ev (T' p) (C y) = ev (T p) y) (l : ℕ) :
    (∀ h, Game.Valid h (endG pl ch Θ Ψ T l) → Game.Valid h (endG pl ch Θ' Ψ' T' l)) ∧
      ∀ x, Game.diff (endG pl ch Θ' Ψ' T' l) x = Game.diff (endG pl ch Θ Ψ T l) x := by
  have K : ∀ z x, (endG pl ch Θ' Ψ' T' l).K z x = C ((endG pl ch Θ Ψ T l).K z x) := fun z x => by
    show (if _ then _ else _ : _ →ₗ[ℂ] _) x = C ((if _ then _ else _ : _ →ₗ[ℂ] _) x)
    split_ifs
    · simp only [comp_apply, LinearMap.sum_apply, b, a, map_sum]
    · simp
  have B : ∀ z s y, ((endG pl ch Θ' Ψ' T' l).out z).B s (C y) = C (((endG pl ch Θ Ψ T l).out z).B s y) := fun z s y => by
    simp only [endG, Prog.meas, LinearMap.sum_apply, a, map_sum]
  refine ⟨fun h v => ⟨endG_wt o w, fun z x => ⟨(o z.1).fib fun m => ch.lk m l, ?_, (e _).1, (e _).2⟩⟩,
    fun x => sum_congr rfl fun z _ => ?_⟩
  · rw [K]; simp only [B]; rw [← map_sum]; exact congrArg C (v.ok z x).pre
  · by_cases p : z.1 ∈ pl
    · simp only [K, B]; exact congrArg₂ _ (t _ p _) (sum_congr rfl fun _ _ => t _ p _)
    · have : (endG pl ch Θ Ψ T l).K z = 0 := if_neg fun q => p q.1
      simp [K, this]

namespace Supply
variable {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  (S : Supply E F Ω Pl Vv) (W : Supply E G Ω Pl Vv) (c : F →ₗ[ℂ] G)
/-- W is S followed by the isometry c, and its further transcripts have no weight. -/
structure Wide : Prop where
  iso : c† ∘ₗ c = 1
  J : W.J = c ∘ₗ S.J
  pl : W.pl = S.pl
  opens : W.opens = S.opens
  val : W.val = S.val
  sub : S.s ⊆ W.s
  V : ∀ ω ∈ W.s, ∀ x, W.V ω (c x) = if ω ∈ S.s then c (S.V ω x) else 0
variable {S W c} (h : S.Wide W c) (μ : ℝ) (tb : Bx Pl Vv)
include h
theorem Wide.ap (x) : c† (c x) = x := LinearMap.congr_fun h.iso x
theorem Wide.sum {M : Type} [AddCommMonoid M] (g : Ω → G → M) (g0 : ∀ ω, g ω 0 = 0) (x) :
    ∑ ω ∈ W.s, g ω (W.V ω (c x)) = ∑ ω ∈ S.s, g ω (c (S.V ω x)) :=
  ((sum_congr rfl fun ω m => by rw [h.V ω (h.sub m), if_pos m]).symm.trans
    (sum_subset h.sub fun ω m n => by rw [h.V ω m, if_neg n, g0])).symm
theorem Wide.emp : W.emp tb = S.emp tb := by funext ω; rw [Supply.emp, h.opens]; rfl
theorem Wide.Th (p m x) : W.Th μ tb p m (c x) = c (S.Th μ tb p m x) := by
  have := h.sum (fun ω y => if S.act μ tb ω then if p ∈ S.emp tb ω then if S.val ω p = m then y else 0 else 0 else 0)
    (fun _ => by simp) x
  have a : W.act μ tb = S.act μ tb := by funext ω; rw [Supply.act, h.emp]; rfl
  simp only [Supply.Th, LinearMap.sum_apply, map_sum, a, h.emp, h.val]
  simp only [sum_filter]
  exact this
theorem Wide.Th' (p m x) : c† (W.Th μ tb p m x) = S.Th μ tb p m (c† x) := ext_inner_left ℂ fun y => by
  rw [adjoint_inner_right, ← ((W.Th_orth μ tb p).proj m).sym, h.Th, ← ((S.Th_orth μ tb p).proj m).sym, adjoint_inner_right]
theorem Wide.Vc (a : Ω → ℂ) : ∑ ω ∈ W.s, a ω • W.Vc ω = ∑ ω ∈ S.s, a ω • S.Vc ω := by
  ext1 x
  simp only [Supply.Vc, h.J, adjoint_comp, LinearMap.sum_apply, LinearMap.smul_apply, comp_apply]
  rw [h.sum (fun ω y => a ω • S.J† (c† y)) fun _ => by simp]
  simp only [h.ap]
theorem Wide.gH : W.gH 0 = S.gH 0 := by
  have := h.Vc fun _ => 1
  simp only [one_smul] at this
  rw [Supply.gH, this]; rfl
theorem Wide.Pen : W.Pen μ tb = S.Pen μ tb := by rw [Supply.Pen, h.emp]; exact h.Vc _
theorem Wide.cpl (p) : cpl p W.J (W.Th μ tb p) = cpl p S.J (S.Th μ tb p) :=
  sum_congr rfl fun m _ => by
    congr 2; ext1 x; simp only [h.J, adjoint_comp, comp_apply, h.Th, h.ap]
theorem Wide.Hp (H) : W.Hp H μ tb = S.Hp H μ tb := by simp only [Supply.Hp, h.Pen, h.cpl, h.pl]
theorem Wide.Del (H ν e p) : W.Del H ν μ tb e p = S.Del H ν μ tb e p := by simp only [Supply.Del, h.Pen, h.cpl, h.pl]
theorem Wide.epoch (H ν dp) : W.epoch H ν dp μ tb = S.epoch H ν dp μ tb := by rw [Supply.epoch, h.Hp]; rfl
theorem Wide.gfill (dp k) : ∀ μ tb, W.gfill 0 0 dp k μ tb = S.gfill 0 0 dp k μ tb := by
  simp only [Supply.gfill, h.gH]
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => intro μ tb; simp only [fill, h.epoch, ih]
theorem Wide.gΨ (p x) : W.gΨ μ tb p x = amp (amp c) (S.gΨ μ tb p x) := by
  ext1 b; cases b <;> ext1 β
  · simp only [amp_ap, gΨ_f, psi', PiLp.smul_apply, map_smul, WithLp.ofLp_sum, Finset.sum_apply, map_sum, h.J, comp_apply, h.Th]
  · simp only [amp_ap, gΨ_t, psi, PiLp.smul_apply, map_smul, LinearMap.sum_apply, map_sum, h.J, comp_apply, h.Th]
theorem Wide.gT {μ k : ℝ} (k0 : 0 < k) (hk : k ≤ μ) (h1 : μ ≤ 1) (e : ℝ) {p : Pl} (hp : p ∈ S.pl) (y) :
    ev (pin2† ∘ₗ W.gT 0 0 k tstStd μ tb e p ∘ₗ pin2) (amp (amp c) y) = ev (pin2† ∘ₗ S.gT 0 0 k tstStd μ tb e p ∘ₗ pin2) y := by
  have t : ∀ z : Reg (Bx Pl Vv) F, amp (∑ m, W.Th μ tb p m) (amp c z) = amp c (amp (∑ m, S.Th μ tb p m) z) := fun z => by
    ext1 β; simp only [amp_ap, LinearMap.sum_apply, h.Th, map_sum]
  have t' : ∀ z : Reg (Bx Pl Vv) G, amp c† (amp (∑ m, W.Th μ tb p m) z) = amp (∑ m, S.Th μ tb p m) (amp c† z) := fun z => by
    ext1 β; simp only [amp_ap, LinearMap.sum_apply, h.Th', map_sum]
  have i : ∀ z : Reg (Bx Pl Vv) F, amp c† (amp c z) = z := fun z => by ext1 β; exact h.ap _
  have j : ∀ z : Reg (Bx Pl Vv) E, amp W.J z = amp c (amp S.J z) := fun z => by rw [h.J]; rfl
  have j' : ∀ z : Reg (Bx Pl Vv) G, amp W.J† z = amp S.J† (amp c† z) := fun z => by rw [h.J, adjoint_comp]; rfl
  have A : (pmap (amp c) (pmap (amp c) 1))† ∘ₗ W.gS 0 0 k μ tb e p = S.gS 0 0 k μ tb e p ∘ₗ (pmap (amp c) 1)† := by
    ext1 ξ
    simp only [gS, h.gH, h.Del, adj_pmap, comp_apply, pmap_ap, rateS_ap, pr_smul, pr_fst, pr_snd, map_smul, adj_amp, adj_one,
      Module.End.one_apply, j, j', t', i]
  have B : ∀ ξ, W.gS 0 0 k μ tb e p (pmap (amp c) 1 ξ) = pmap (amp c) (pmap (amp c) 1) (S.gS 0 0 k μ tb e p ξ) := fun ξ => by
    simp only [gS, h.gH, h.Del, pmap_ap, rateS_ap, pr_smul, pr_fst, pr_snd, map_smul, adj_amp, Module.End.one_apply, j, j',
      t, i]
  have A' := congrArg adjoint A
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint, adjoint_adjoint] at A'
  rw [ev_conj, ev_conj, show pin2 (amp (amp c) y) = pmap (amp c) (pmap (amp c) (1 : Reg (Bx Pl Vv) E →ₗ[ℂ] _)) (pin2 y) from
    pr_ext rfl (pr_ext rfl rfl)]
  exact tst_lift (Pos.gram _) (S.gS_le Pos.zero le_rfl (by simp) (k0.trans_le hk) h1 hk tb e hp) (Pos.gram _)
    (W.gS_le Pos.zero le_rfl (by simp) (k0.trans_le hk) h1 hk tb e (h.pl ▸ hp))
    (by rw [adj_pmap, adj_pmap, adj_amp, adj_one]; ext1 x; exact pr_ext (i _) (pr_ext (i _) rfl))
    (fun x => (congrArg _ (LinearMap.congr_fun A' x)).trans (B _)) _ _
theorem Wide.glast (ch : Chains Pl Vv Str Dg) {μ k : ℝ} (k0 : 0 < k) (hk : k ≤ μ) (h1 : μ ≤ 1) (e : ℝ) (l : ℕ) :
    (∀ g, Game.Valid g (S.glast ch 0 0 k l μ tb e) → Game.Valid g (W.glast ch 0 0 k l μ tb e)) ∧
      ∀ x, Game.diff (W.glast ch 0 0 k l μ tb e) x = Game.diff (S.glast ch 0 0 k l μ tb e) x := by
  have w : ∀ x, ∑ p ∈ S.pl, ‖W.gΨ μ tb p x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    rw [← h.pl]; exact gΨ_wt (k0.trans_le hk).le tb x
  have a : ∀ p m (y : Reg Bool (Reg (Bx Pl Vv) F)), amp (amp (W.Th μ tb p m)) (amp (amp c) y)
      = amp (amp c) (amp (amp (S.Th μ tb p m)) y) := fun p m y => by
    ext1 b; ext1 β; simp only [amp_ap, h.Th]
  have t := fun p (hp : p ∈ S.pl) => h.gT tb k0 hk h1 e hp
  have o := fun p => amp_orth (ι := Bool) (amp_orth (ι := Bx Pl Vv) (W.Th_orth μ tb p))
  have r := endG_lift (pl := S.pl) (ch := ch) (Θ := fun p m => amp (amp (S.Th μ tb p m)))
    (Θ' := fun p m => amp (amp (W.Th μ tb p m))) (Ψ := S.gΨ μ tb) (Ψ' := W.gΨ μ tb)
    (T := fun p => pin2† ∘ₗ S.gT 0 0 k tstStd μ tb e p ∘ₗ pin2) (T' := fun p => pin2† ∘ₗ W.gT 0 0 k tstStd μ tb e p ∘ₗ pin2)
    (amp (amp c))
  have r := r o
  have r := r w
  have r := r (gT_eff (S := W) (H := 0) (ν := 0) (c := k) μ tb e)
  have r := r a
  have r := r (h.gΨ μ tb)
  have r := r t l
  have q : W.glast ch 0 0 k l μ tb e = endG S.pl ch (fun p m => amp (amp (W.Th μ tb p m))) (W.gΨ μ tb)
      (fun p => pin2† ∘ₗ W.gT 0 0 k tstStd μ tb e p ∘ₗ pin2) l := by rw [← h.pl]; rfl
  rw [q]
  exact r
theorem Wide.ggame {ch : Chains Pl Vv Str Dg} {g : ℕ → Str → Dg} {n : ℕ} (hc : S.IsChains ch g n) {k : ℝ} (k0 : 0 < k) {dp}
    (hw : ∀ μ tb y, 0 < μ → (dp (scale (0 - 6 / 7 + 2) (S.Hp (S.gH 0) μ tb))).wt y ≤ ‖y‖ ^ 2) (l j : ℕ) :
    ∀ μ tb, k ≤ μ → Game.Valid (g l) (W.ggame ch 0 0 k dp l j μ tb) ∧
      ∀ x, Game.diff (W.ggame ch 0 0 k dp l j μ tb) x = Game.diff (S.ggame ch 0 0 k dp l j μ tb) x := by
  induction j with
  | zero =>
    intro μ tb hμ
    have μ0 := k0.trans_le hμ
    simp only [Supply.ggame, h.gH, h.Hp]
    split_ifs with m
    · have := fun e => h.glast tb ch k0 hμ m.le e l
      refine ⟨Game.Valid.after _ (fun x => ?_) fun e => ?_, fun x => ?_⟩
      · rw [Prog.wt, Prog.ex_bind, Prog.ex_one, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact hw μ tb _ μ0
      · exact (this e).1 _ (glast_valid hc l μ0.le tb e)
      · simp only [Game.diff_after, fun e => (this e).2]
    · exact ⟨Game.valid_stop _, fun x => by simp [Game.diff_stop]⟩
  | succ j ih =>
    intro μ tb hμ
    have μ0 := k0.trans_le hμ
    simp only [Supply.ggame, h.gH, h.epoch]
    split_ifs with m
    · refine ⟨Game.Valid.after _ (fun x => ?_) fun t => (ih _ t (by linarith)).1, fun x => ?_⟩
      · rw [epoch_wt, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact hw μ tb _ μ0
      · simp only [Game.diff_after, fun t => (ih (5 / 4 * μ) t (by linarith)).2]
    · exact ⟨Game.valid_stop _, fun x => by simp [Game.diff_stop]⟩
end Supply

end QuantumRewinding
