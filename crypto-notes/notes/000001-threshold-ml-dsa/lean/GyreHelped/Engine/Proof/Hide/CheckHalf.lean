import GyreHelped.Engine.Proof.Hide.Lanes2
/-! # The check's half: `Hide.checkHalf`

Each honest helper's check of pairs, before and after the moves `Ψ`, is good along its view: the walk through the open folds,
then the last fold and the last opening, where the random chunks keep `f(ρ)` and `g(ρ)`, the lanes' invariant keeps `H(ρ)`
and the degree mask keeps the degree test, all at the coins that every honest helper that reaches the last opening shares. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide
namespace CD
variable {g : Geometry} (D : CD g)

theorem chunks_read (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) (j : Fin g.M) :
    (D.chunks D.lastF j (y₁ j)).1 = Ext.read (D.τ'P y₁ j) D.iA ∧
      (D.chunks D.lastF j (y₁ j)).2 = Ext.read (D.τ'P y₁ j) (D.iA + 16) := by
  have hl : (D.spec D.lastF).last = true := by rw [D.spec_last hfits]
  unfold chunks; rw [if_pos hl]
  constructor <;> funext k
  · simp only [Ext.read, τ'P, move₁, D.tapeMove_a hfits]
  · simp only [Ext.read, τ'P, move₁, D.tapeMove_b hfits]

theorem walk_last (hg : g.Ok) (hCh : D.Ch ⊆ D.C') (hC' : #D.C' = g.h) (hfits : D.fits)
    (hEcho : EchoBound D.Ch D.V) (hCoin : CoinBound D.Ch D.V)
    (hd : ∀ s ∈ D.d, LowMove g D.C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g D.C' p.1 ∧ LowMove g D.C' p.2)
    (hlen : ∀ j ∉ D.Ch, (D.log j).map (·.1.pairs.length) = D.d.map (·.pairs.length))
    (hlanes : ∀ t < D.d.length, throughLanes g.κ univ (fun j => if j ∈ D.Ch then 0 else
      (moveShow (helperPt j) ((D.log j).getD t (⟨[], 0⟩, 0)).1 (D.d.getD t ⟨[], 0⟩)).value -
        ((D.log j).getD t (⟨[], 0⟩, 0)).1.value) = 0)
    (y₁ : Fin g.M → ℕ → Fq) {j : Fin g.M} (hj : j ∉ D.Ch) (τj : ℕ → Fq) {α : Type} (p : α) :
    ∀ pre V' z, pre.length = 6 + 4 * D.lastF → D.V j = pre ++ V' → coversUsed pre = (D.spec D.lastF).off →
      dE z = evalE (helperPt j) (D.ΔZj y₁ j D.lastF) →
      Good (fun q => D.covMove y₁ j q) pre (foldsTo g (D.pubP j) (D.τ'P y₁ j)
        (fun i F G H => lastOpen g D.n (D.τP τj j) (D.τ'P y₁ j) i F G H (.pass p)) (8 - D.lastF) D.lastF
        (coinShares g.κ + D.lastF * D.blk) (lenIt D.pairs D.lastF) (D.uvAt j D.lastF).1 (D.uvAt j D.lastF).2 z) V' := by
  intro pre V' z h1 h2 h3 h4
  have hLf := D.lastF_lt
  have hN8 := D.N_le
  have hl16 : ¬ 16 < lenIt D.pairs D.lastF := by
    have := specs_last (coinShares g.κ) 8 (coinShares g.κ) 0 D.pairs (by norm_num) hfits
    unfold lastF N sp allSpecs; exact this
  have hsp := D.spec_last hfits
  have hK : (D.spec D.lastF).K = max (lenIt D.pairs D.lastF) 1 := by rw [hsp]
  have hlo : (D.spec D.lastF).lo = 0 := by rw [hsp]
  have hi : (D.spec D.lastF).i = D.iA + 32 := by rw [hsp]
  have hoff : (D.spec D.lastF).off = D.lastF * (16 * 30) := by rw [hsp]
  have hln : (D.spec D.lastF).len = lenIt D.pairs D.lastF := by rw [hsp]
  have hiA : D.iA = coinShares g.κ + D.lastF * D.blk := rfl
  rw [show 8 - D.lastF = (7 - D.lastF) + 1 by unfold lastF; omega]
  unfold foldsTo
  rw [if_neg hl16, ← hiA]
  have hs := D.show_good hfits y₁ hj hLf
  rw [(D.chunks_read hfits y₁ j).1, (D.chunks_read hfits y₁ j).2, hK, hlo, hi, hln] at hs
  refine good_fold g (D.pubP j) (D.τ'P y₁ j) D.lastF _ 0 _ _ _ _ _ _ z _ (fun idx hidx => ?_) (fun jj hjj => ?_)
    fun o ps ρ V'' hV hl hn => ?_
  · rw [h3]; exact hs idx hidx
  · have := D.tapeMove_coin hfits y₁ hLf hjj
    rw [hi, Spec.sh, hK, hlo] at this
    simp only [τ'P, move₁]
    rw [this]; simp
  · refine good_lastOpen g D.n _ _ _ _ _ _ p fun δ V₃ hV₃ => ?_
    subst hV; subst hV₃
    have hW : (pre ++ [Input.shown o, Input.echoed, Input.listed ps, Input.coin ρ]).length = D.L := by
      have := D.N_pos
      simp only [List.length_append, List.length_cons, List.length_nil]
      unfold L lastF at *; omega
    have hVj : D.V j = (pre ++ [Input.shown o, Input.echoed, Input.listed ps, Input.coin ρ]) ++
        Input.echoed :: Input.coin δ :: V₃ := by rw [h2]; simp
    obtain ⟨href, hδ, hall⟩ := D.coins_common hEcho hCoin hj hW hVj
    have hr : coinAt (D.V j) (9 + 4 * D.lastF) = ρ := by
      rw [show 9 + 4 * D.lastF = pre.length + 3 by omega]; exact coinAt_block h2
    have hρs : D.ρs = ρ := by
      rw [← hr, href _ (by unfold L lastF; have := D.N_pos; omega)]; rfl
    have hn' : ¬ IsNode 0 (2 * (D.spec D.lastF).K + 1) D.ρs := by rw [hρs, hK]; simpa using hn
    obtain ⟨hF, hG⟩ := D.FG_stay hfits (hlen j hj) href y₁ hn'
    rw [hK, hlo, hln, (D.chunks_read hfits y₁ j).1, hρs] at hF
    rw [hK, hlo, hln, (D.chunks_read hfits y₁ j).2, hρs] at hG
    have hZ := D.z_step hfits y₁ j hLf z o h4
    rw [hK, hlo, hi, hr, D.ΔZ_last_zero hg hCh hC' hfits hd hlen hlanes y₁ hj hall href (by rw [hr, hK]; simpa using hn),
      evalE_zero] at hZ
    refine ⟨hF, hG, by simpa using hZ, ?_⟩
    rw [hδ, show D.iA + 32 + 16 * (foldShown (max (lenIt D.pairs D.lastF) 1) 0).length + coinShares g.κ = D.iDeg by
      rw [D.iDeg_eq hfits, hi, Spec.sh, hK, hlo]]
    exact D.deg_stays hfits y₁ τj j

/-- An honest helper's check of pairs is good along its view. -/
theorem walk_check (hg : g.Ok) (hCh : D.Ch ⊆ D.C') (hC' : #D.C' = g.h)
    (hEcho : EchoBound D.Ch D.V) (hCoin : CoinBound D.Ch D.V)
    (hd : ∀ s ∈ D.d, LowMove g D.C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g D.C' p.1 ∧ LowMove g D.C' p.2)
    (hlen : ∀ j ∉ D.Ch, (D.log j).map (·.1.pairs.length) = D.d.map (·.pairs.length))
    (hlanes : ∀ t < D.d.length, throughLanes g.κ univ (fun j => if j ∈ D.Ch then 0 else
      (moveShow (helperPt j) ((D.log j).getD t (⟨[], 0⟩, 0)).1 (D.d.getD t ⟨[], 0⟩)).value -
        ((D.log j).getD t (⟨[], 0⟩, 0)).1.value) = 0)
    (y₁ : Fin g.M → ℕ → Fq) {j : Fin g.M} (hj : j ∉ D.Ch) (τj : ℕ → Fq) {α : Type} (p : α) :
    Good (fun q => D.covMove y₁ j q) [] (check g (D.pubP j) D.n (D.τP τj j) (D.τ'P y₁ j) (D.logP j) (.pass p)) (D.V j) := by
  obtain ⟨hpairs, hlength⟩ := D.logP_pairs (hlen j hj)
  simp only [check_to]
  unfold checkTo
  dsimp only
  rw [hpairs]
  split_ifs with hcap
  · exact good_stop _ _ _
  · push_neg at hcap
    have hfits : D.fits := hcap.2
    refine good_deal fun V₁ hV₁ => good_echo fun V₂ hV₂ => good_take fun V₃ hV₃ => good_echo fun V₄ hV₄ =>
      good_coinPlan g _ 0 _ (fun jj hjj => ?_) fun ps γ V₅ hV₅ => ?_
    · simp only [τ'P, move₁, zero_add, D.tapeMove_coin0 hfits y₁ hjj]; simp
    · subst hV₂ hV₃ hV₄ hV₅
      have hVj : D.V j = [Input.dealt, Input.echoed, Input.taken, Input.echoed, Input.listed ps, Input.coin γ] ++ V₅ := by
        rw [hV₁]; rfl
      have hγ : coinAt (D.V j) 5 = γ := by rw [hVj]; rfl
      have hz := D.z0_move (hlen j hj) γ
      have key := D.walk_folds hfits y₁ hj _ (D.walk_last hg hCh hC' hfits hEcho hCoin hd hlen hlanes y₁ hj τj p)
        (D.N - 1) 0 (by have := D.N_pos; omega)
        [Input.dealt, Input.echoed, Input.taken, Input.echoed, Input.listed ps, Input.coin γ] V₅ _ rfl hVj
        (by rw [D.off_eq hfits D.N_pos]; rfl) (by rw [dE_eq_comp]; simp only [ΔZj, hγ]; exact hz)
      simp only [Nat.sub_zero, zero_mul, add_zero, uvAt, hγ] at key
      exact key

theorem log₂_facts {j : Fin g.M} (hlen : (D.log j).map (·.1.pairs.length) = D.d.map (·.pairs.length)) :
    (D.log j).length = (D.log₂ j).length ∧
      (∀ i < (D.log j).length, ((D.log j).getD i (⟨[], 0⟩, 0)).1.pairs.length = ((D.log₂ j).getD i (⟨[], 0⟩, 0)).1.pairs.length) ∧
      (∀ i < (D.log j).length, ((D.log j).getD i (⟨[], 0⟩, 0)).2 = ((D.log₂ j).getD i (⟨[], 0⟩, 0)).2) := by
  have hL : (D.log j).length = D.d.length := by simpa using congrArg List.length hlen
  have hl2 : (D.log₂ j).length = (D.log j).length := by simp [log₂, List.length_zipWith, hL]
  refine ⟨hl2.symm, fun i hi => ?_, fun i hi => ?_⟩
  · have hpi : (D.log j)[i].1.pairs.length = (D.d[i]'(by omega)).pairs.length := by
      have := congrArg (·[i]?) hlen
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < D.d.length by omega),
        Option.map_some, Option.some.injEq] at this
      exact this
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]
    simp only [log₂, List.getElem_zipWith, moveShow, List.length_map, List.length_zip, hpi, min_self]
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]
    simp only [log₂, List.getElem_zipWith]
end CD

/-- **The check's half** of `Hides`. -/
theorem checkHalf : CheckHalf := by
  intro g Ch C' n V log d ΔT τ α hg hCh hC' hEcho hCoin hd hΔT hlen hlanes
  let D : CD g := ⟨Ch, C', n, V, log, d, ΔT⟩
  refine ⟨D.Ψ, fun y => ⟨D.tapeMove y.1, D.lowMove_tapeMove hg hCh hC' hd hΔT y.1, rfl⟩, fun y p => ?_,
    fun y j u hu => ?_, fun y j p hp => ?_, fun y a a₁ j hj W hW => ?_⟩
  · have e : (fun j => (D.Ψ y).2 j p - y.2 j p) = fun j => D.covMove y.1 j p := by
      funext j; simp [D.Ψ_apply, CD.move₂]
    rw [e]; exact D.coverMove_covMove hg hCh hC' y.1 p
  · show y.1 j u + (D.tapeMove y.1 u).eval (helperPt j) = y.1 j u
    by_cases hfits : D.fits
    · have hc : (checkCounts g.κ D.pairs).1 = D.iDeg + 16 := (D.counts_eq hfits).1
      have hu' : (checkCounts g.κ D.pairs).1 ≤ u := hu
      rw [D.tapeMove_beyond hfits y.1 (by omega)]; simp
    · simp [CD.tapeMove, hfits]
  · show y.2 j p + D.covMove y.1 j p = y.2 j p
    by_cases hfits : D.fits
    · have hc : (checkCounts g.κ D.pairs).2 = (D.spec D.lastF).off + 16 * (D.spec D.lastF).sh := (D.counts_eq hfits).2
      have hp' : (checkCounts g.κ D.pairs).2 ≤ p := hp
      rw [D.covMove_beyond hfits y.1 j (by omega)]; simp
    · simp [CD.covMove, hfits]
  · have hG := D.walk_check hg hCh hC' hEcho hCoin hd hlen hlanes y.1 hj (τ j) (a j, a₁ j)
    obtain ⟨hl, hp, hln⟩ := D.log₂_facts (hlen j hj)
    have hcd : (fun q => D.covMove y.1 j q) = fun q => (D.Ψ y).2 j q - y.2 j q := by
      funext q; simp [D.Ψ_apply, CD.move₂]
    rw [hcd] at hG
    have key := same_sends_of_good (c := checkPair g (helperPt j) n (τ j) (fun u => τ j u + (ΔT u).eval (helperPt j))
      (y.1 j) ((D.Ψ y).1 j) (log j) (D.log₂ j) (a j) (a₁ j)) (cv₁ := y.2 j) (cv₂ := (D.Ψ y).2 j) hG W hW
    rw [checkPair_fst g _ n _ _ _ _ _ _ _ _ hl hp, checkPair_snd g _ n _ _ _ _ _ _ _ _ hl hp hln] at key
    exact key
end Hide
end GyreHelped.Engine
