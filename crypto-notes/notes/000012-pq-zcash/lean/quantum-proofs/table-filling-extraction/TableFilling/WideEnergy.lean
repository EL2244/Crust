import QuantumRewinding.CountedFill
/-! A supply that records the decision gives the same Fill and games, for any energy. -/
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

namespace Supply
variable {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  {S : Supply E F Ω Pl Vv} {W : Supply E G Ω Pl Vv} {c : F →ₗ[ℂ] G} (h : S.Wide W c) {X : E →ₗ[ℂ] E} {ν : ℝ}
  (μ : ℝ) (tb : Bx Pl Vv)
include h
theorem Wide.gHX : W.gH X = S.gH X := by
  have := h.Vc fun _ => 1
  simp only [one_smul] at this
  rw [Supply.gH, this]; rfl
theorem Wide.gfillX (dp k) : ∀ μ tb, W.gfill X ν dp k μ tb = S.gfill X ν dp k μ tb := by
  simp only [Supply.gfill, h.gHX]
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => intro μ tb; simp only [fill, h.epoch, ih]
variable (hX : Pos X) (ν0 : 0 ≤ ν) (le : ∀ x, ev X x ≤ ν * ‖x‖ ^ 2)
include hX ν0 le
theorem Wide.gTX {μ k : ℝ} (k0 : 0 < k) (hk : k ≤ μ) (h1 : μ ≤ 1) (e : ℝ) {p : Pl} (hp : p ∈ S.pl) (y) :
    ev (pin2† ∘ₗ W.gT X ν k tstStd μ tb e p ∘ₗ pin2) (amp (amp c) y) = ev (pin2† ∘ₗ S.gT X ν k tstStd μ tb e p ∘ₗ pin2) y := by
  have t : ∀ z : Reg (Bx Pl Vv) F, amp (∑ m, W.Th μ tb p m) (amp c z) = amp c (amp (∑ m, S.Th μ tb p m) z) := fun z => by
    ext1 β; simp only [amp_ap, LinearMap.sum_apply, h.Th, map_sum]
  have t' : ∀ z : Reg (Bx Pl Vv) G, amp c† (amp (∑ m, W.Th μ tb p m) z) = amp (∑ m, S.Th μ tb p m) (amp c† z) := fun z => by
    ext1 β; simp only [amp_ap, LinearMap.sum_apply, h.Th', map_sum]
  have i : ∀ z : Reg (Bx Pl Vv) F, amp c† (amp c z) = z := fun z => by ext1 β; exact h.ap _
  have j : ∀ z : Reg (Bx Pl Vv) E, amp W.J z = amp c (amp S.J z) := fun z => by rw [h.J]; rfl
  have j' : ∀ z : Reg (Bx Pl Vv) G, amp W.J† z = amp S.J† (amp c† z) := fun z => by rw [h.J, adjoint_comp]; rfl
  have A : (pmap (amp c) (pmap (amp c) 1))† ∘ₗ W.gS X ν k μ tb e p = S.gS X ν k μ tb e p ∘ₗ (pmap (amp c) 1)† := by
    ext1 ξ
    simp only [gS, h.gHX, h.Del, adj_pmap, comp_apply, pmap_ap, rateS_ap, pr_smul, pr_fst, pr_snd, map_smul, adj_amp, adj_one,
      Module.End.one_apply, j, j', t', i]
  have B : ∀ ξ, W.gS X ν k μ tb e p (pmap (amp c) 1 ξ) = pmap (amp c) (pmap (amp c) 1) (S.gS X ν k μ tb e p ξ) := fun ξ => by
    simp only [gS, h.gHX, h.Del, pmap_ap, rateS_ap, pr_smul, pr_fst, pr_snd, map_smul, adj_amp, Module.End.one_apply, j, j',
      t, i]
  have A' := congrArg adjoint A
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint, adjoint_adjoint] at A'
  rw [ev_conj, ev_conj, show pin2 (amp (amp c) y) = pmap (amp c) (pmap (amp c) (1 : Reg (Bx Pl Vv) E →ₗ[ℂ] _)) (pin2 y) from
    pr_ext rfl (pr_ext rfl rfl)]
  exact tst_lift (Pos.gram _) (S.gS_le hX ν0 le (k0.trans_le hk) h1 hk tb e hp) (Pos.gram _)
    (W.gS_le hX ν0 le (k0.trans_le hk) h1 hk tb e (h.pl ▸ hp))
    (by rw [adj_pmap, adj_pmap, adj_amp, adj_one]; ext1 x; exact pr_ext (i _) (pr_ext (i _) rfl))
    (fun x => (congrArg _ (LinearMap.congr_fun A' x)).trans (B _)) _ _
theorem Wide.glastX (ch : Chains Pl Vv Str Dg) {μ k : ℝ} (k0 : 0 < k) (hk : k ≤ μ) (h1 : μ ≤ 1) (e : ℝ) (l : ℕ) :
    (∀ g, Game.Valid g (S.glast ch X ν k l μ tb e) → Game.Valid g (W.glast ch X ν k l μ tb e)) ∧
      ∀ x, Game.diff (W.glast ch X ν k l μ tb e) x = Game.diff (S.glast ch X ν k l μ tb e) x := by
  have w : ∀ x, ∑ p ∈ S.pl, ‖W.gΨ μ tb p x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    rw [← h.pl]; exact gΨ_wt (k0.trans_le hk).le tb x
  have a : ∀ p m (y : Reg Bool (Reg (Bx Pl Vv) F)), amp (amp (W.Th μ tb p m)) (amp (amp c) y)
      = amp (amp c) (amp (amp (S.Th μ tb p m)) y) := fun p m y => by
    ext1 b; ext1 β; simp only [amp_ap, h.Th]
  have t := fun p (hp : p ∈ S.pl) => h.gTX tb hX ν0 le k0 hk h1 e hp
  have o := fun p => amp_orth (ι := Bool) (amp_orth (ι := Bx Pl Vv) (W.Th_orth μ tb p))
  have r := endG_lift (pl := S.pl) (ch := ch) (Θ := fun p m => amp (amp (S.Th μ tb p m)))
    (Θ' := fun p m => amp (amp (W.Th μ tb p m))) (Ψ := S.gΨ μ tb) (Ψ' := W.gΨ μ tb)
    (T := fun p => pin2† ∘ₗ S.gT X ν k tstStd μ tb e p ∘ₗ pin2) (T' := fun p => pin2† ∘ₗ W.gT X ν k tstStd μ tb e p ∘ₗ pin2)
    (amp (amp c))
  have r := r o
  have r := r w
  have r := r (gT_eff (S := W) (H := X) (ν := ν) (c := k) μ tb e)
  have r := r a
  have r := r (h.gΨ μ tb)
  have r := r t l
  have q : W.glast ch X ν k l μ tb e = endG S.pl ch (fun p m => amp (amp (W.Th μ tb p m))) (W.gΨ μ tb)
      (fun p => pin2† ∘ₗ W.gT X ν k tstStd μ tb e p ∘ₗ pin2) l := by rw [← h.pl]; rfl
  rw [q]
  exact r
theorem Wide.ggameX {ch : Chains Pl Vv Str Dg} {g : ℕ → Str → Dg} {n : ℕ} (hc : S.IsChains ch g n) {k : ℝ} (k0 : 0 < k) {dp}
    (hw : ∀ μ tb y, 0 < μ → (dp (scale (ν - 6 / 7 + 2) (S.Hp (S.gH X) μ tb))).wt y ≤ ‖y‖ ^ 2) (l j : ℕ) :
    ∀ μ tb, k ≤ μ → Game.Valid (g l) (W.ggame ch X ν k dp l j μ tb) ∧
      ∀ x, Game.diff (W.ggame ch X ν k dp l j μ tb) x = Game.diff (S.ggame ch X ν k dp l j μ tb) x := by
  induction j with
  | zero =>
    intro μ tb hμ
    have μ0 := k0.trans_le hμ
    simp only [Supply.ggame, h.gHX, h.Hp]
    split_ifs with m
    · have := fun e => h.glastX tb hX ν0 le ch k0 hμ m.le e l
      refine ⟨Game.Valid.after _ (fun x => ?_) fun e => ?_, fun x => ?_⟩
      · rw [Prog.wt, Prog.ex_bind, Prog.ex_one, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact hw μ tb _ μ0
      · exact (this e).1 _ (glast_valid hc l μ0.le tb e)
      · simp only [Game.diff_after, fun e => (this e).2]
    · exact ⟨Game.valid_stop _, fun x => by simp [Game.diff_stop]⟩
  | succ j ih =>
    intro μ tb hμ
    have μ0 := k0.trans_le hμ
    simp only [Supply.ggame, h.gHX, h.epoch]
    split_ifs with m
    · refine ⟨Game.Valid.after _ (fun x => ?_) fun t => (ih _ t (by linarith)).1, fun x => ?_⟩
      · rw [epoch_wt, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact hw μ tb _ μ0
      · simp only [Game.diff_after, fun t => (ih (5 / 4 * μ) t (by linarith)).2]
    · exact ⟨Game.valid_stop _, fun x => by simp [Game.diff_stop]⟩
end Supply
theorem GPar.small {ν ζ N t : ℝ} {J n C : ℕ} (p : GPar ν ζ N t J n C) : 0 < ζ / (3 * J * N) ∧ ζ / (3 * J * N) ≤ ζ / (2 * t) := by
  have := p.JN; have := p.ζ0; have := p.t1; have := p.tN
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast p.J0
  exact ⟨div_pos p.ζ0 (by linarith), div_le_div_of_nonneg_left p.ζ0.le (by linarith) (by nlinarith)⟩

end QuantumRewinding
