import QuantumRewinding.LigeroSystem
import QuantumRewinding.LaterStringLeaf
import QuantumRewinding.EffectIndependence
import QuantumRewinding.BasicInWider
/-! The concrete definition meets the abstract hypotheses of the main results. -/
open Finset QuantumRewinding
namespace LoggedPcdResults
open Classical in
/-- The concrete hypotheses for points, records, bodies and Check give Data.Hyp and Tree.Hyp.
At most s test sites lie at a point, and the challenges have density 2^(−b). -/
theorem concrete_hypotheses {S : Sig} {D : RoundNodeSpec S} (h : D.Hyp) : D.data.Hyp ∧ D.tree.Hyp ∧
    (∀ z, (univ.filter fun β : D.data.TS => β.1 = z ∧ ∃ b, D.acc b ∧ D.data.showT β b.1).card ≤ (D.slots z.1.1).card) ∧
    ∀ z : S.Pt, D.b z.1.1 z.2.1 ≤ S.bm → dens D.ok z = 1 / 2 ^ D.b z.1.1 z.2.1 :=
  ⟨h.data, h.tree, h.sites, RoundNodeSpec.dens_ok⟩
/-- The basic model is a case of the wider model, so the chain extractor applies to it with ℓ̄. -/
theorem wide_model {M : Data} (h : M.Hyp) {t : Tree M} (ht : t.Hyp) : (WideBottomModel.wide M).Hyp ∧ ¬ (WideBottomModel.wide M).bot ∧
    (WideBottomModel.wideT t).Hyp ∧ ∑ i ∈ range M.r, (WideBottomModel.wideT t).lb i ≤ t.lb := ⟨WideBottomModel.wide_hyp h, id, WideBottomModel.wideT_hyp ht, WideBottomModel.wide_lb t⟩
set_option synthInstance.maxSize 2048 in
open WideBottomModel.Par in
/-- The extraction bound with later strings, for any frames that obey the fork bound with Λ² = B; its games are valid. -/
theorem depth_zero_later {M : WideBottomModel.Data} [Fintype M.Msg] {P : WideBottomModel.Par M} (hP : P.Hyp) (h : M.Hyp) (d : M.d = 0) (lf : ¬ M.bot)
    {Φ : WideBottomModel.FP M} (hΦ : Φ.Hyp) (hν : 1 + M.r * (1 + P.εh / P.τ0) ≤ Φ.ν) {t : WideBottomModel.Tree M} (ht : t.Hyp) :
    (∀ i j l, (fillG hP h Φ t (md0 M) (pickL M 0) i j l).Valid (if l = 0 then M.hdg else t.htr)) ∧
    ∀ φ, ‖φ‖ ^ 2 = 1 → ∀ B, P.Forks φ B → ∀ Cdg Ctr Cnm Xdg Xtr,
      AdvF hP h Φ t (md0 M) (pickL M 0) φ Cdg Ctr Xdg Xtr → P.nameG.adv φ ≤ Cnm →
      ‖pj M.acc φ‖ ^ 2 - (flat hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ ≤ 1.03 * B * (P.εh + P.τ0) + Φ.ζ
        + (Φ.Jmax / 2 * (M.r * Cdg + (∑ i ∈ range M.r, t.lb i : ℕ) * Ctr) + Xdg + Xtr + (1 + M.r * (1 + P.εh / P.τ0)) * Cnm) :=
  ⟨fillG_valid hP h hΦ (md0_ok hP h hν) pick0 ht, fun _ hφ _ k _ _ _ _ _ => depth_zero_bound hP h d lf hΦ hν ht hφ k⟩
set_option synthInstance.maxSize 2048 in
open WideBottomModel.Par in
/-- Beside depth_zero_later: the name game is valid, finder and extractor are programs. -/
theorem later_programs {M : WideBottomModel.Data} [Fintype M.Msg] {P : WideBottomModel.Par M} (hP : P.Hyp) (h : M.Hyp) {Φ : WideBottomModel.FP M} (hΦ : Φ.Hyp)
    (hν : 1 + M.r * (1 + P.εh / P.τ0) ≤ Φ.ν) : P.nameG.Valid M.hnm ∧
    (∀ x, (finder hP h Φ (md0 M) (pickL M 0)).wt x ≤ ‖x‖ ^ 2) ∧ ∀ x, (flat hP h Φ).wt x ≤ ‖pj M.acc x‖ ^ 2 := by
  refine ⟨nameG_valid hP h, finder_wt hP h hΦ (md0_ok hP h hν) pick0, fun x => ?_⟩
  simp only [flat, pickL, Prog.wt, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply]
  refine le_trans (Finset.sum_le_sum fun u _ => (upto_wt hP h hΦ (md0_ok hP h hν) u _ _).trans (le_of_eq ?_))
    ((atL_orth 0).sum_le univ (pj M.acc x))
  rw [← Module.End.mul_apply, pj_mul_of fun b hb => hb.1]
/-- A leaf with a later string and an adaptive position meets the hypotheses of the wider model. -/
theorem later_string_instance {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (w : K × K) (hw : w.1 = 0 → w.2 ≠ 0)
    (hK : 4 ≤ Fintype.card K) : (WideBottomModel.Later.M K w).Hyp ∧ (WideBottomModel.Later.tree w).Hyp :=
  ⟨WideBottomModel.Later.hyp w hw hK, WideBottomModel.Later.tree_hyp w⟩
open Classical Sig in
/-- The concrete definition for the three-round format.  For a type τ of this format the bad sets have the densities
ε₁, ε₂, ε₃.  In a good pair the wires W*, read from pre₂, meet the constraints of slot c, and y_c = ⟨a, Ω*⟩. -/
theorem slotRoundBound_type {S : Sig} {Lin Trp : Type} [Fintype Lin] [Fintype Trp] {k0 k1 k2 : ℕ} {T : LigT S Lin Trp k0 k1 k2}
    {D : RoundNodeSpec S} {τ : S.Ty} (h : T.Is D τ) :
    (∀ p : S.Pre, p.2.2.2.1.1.1 = τ →
      ((D.ok p.2.2.2.1 ∩ D.B p).card : ℝ) ≤ LigT.eps S k0 k1 k2 p.2.2.2.1.2.1 * (D.ok p.2.2.2.1).card) ∧
    ∀ c R f z m ch, z.1.1 = τ → D.good c R f z m ch →
      (T.L c).res (R, m 0) (T.W (pre c R f (trunc z 1) m ch)) = 0 ∧ D.y τ (last (trunc z 2)).2 c
        = (ch 1).1 ⬝ᵥ fun n => T.W (pre c R f (trunc z 1) m ch) ((T.L c).loc n).1 ((T.L c).loc n).2 :=
  ⟨h.dens, fun _ _ _ _ _ _ => h.good⟩
section ligero
variable {S₀ : Sig} {Lin Trp : Type} [Fintype Lin] [Fintype Trp] [Inhabited S₀.Pos] {k0 k1 k2 : ℕ}
  {T : S₀.Ty → LigT (S₀.lig Lin Trp k0 k1 k2) Lin Trp k0 k1 k2} {D : RoundNodeSpec (S₀.lig Lin Trp k0 k1 k2)}
  {cR : S₀.Ty → S₀.Slot → (S₀.lig Lin Trp k0 k1 k2).Cont → Lin → S₀.K} {cP : S₀.Ty → S₀.Slot → S₀.Port → Lin → S₀.K}
/-- A system of Ligero types meets Definition 1, (L) and (N) with the errors ε₁, ε₂, ε₃, for all hashes, given LigT.Ok:
wires that meet the constraints are a witness in a leaf, and hold slices that pass Check in a node. -/
theorem ligero_hypotheses (o : LigT.Ok T D cR cP) :
    (LigT.spec T D cR cP).Hyp ∧ ∀ τ, (T τ).Is (LigT.spec T D cR cP) τ := ⟨o.hyp, o.is⟩
end ligero
/-- A Ligero leaf meets LigT.Ok, for any hashes and any relation that follows from linear constraints and products. -/
theorem ligero_leaf {K X D A Lin Trp : Type} [Field K] [Fintype K] [CharP K 2] [Fintype X] [Fintype D] [Inhabited D] [Fintype A]
    [Fintype Lin] [Fintype Trp] {k0 k1 : ℕ} (k2 : ℕ) (h : 8 * (k0 + 1) ≤ Fintype.card K) (a : Lin → Fin k1 → Fin (k0 + 1) → K)
    (c : X → Lin → K) (t : Trp → Fin k1 × Fin k1 × Fin k1)
    (P : RoundNodeSpec ((ligSig K X D A Lin Trp k0 k1 k2).lig Lin Trp (k0 + 1) k1 k2)) (leaf : ∀ τ, ¬ P.node τ)
    (depth : ∀ τ, P.depth τ ≤ k0 + 4) (dep : ∀ a, P.dep a = 0)
    (rel : ∀ x W, (∀ j, ∑ i, ∑ s, a j i s * W i s = c x j) → (∀ u s, W (t u).1 s * W (t u).2.1 s = W (t u).2.2 s) →
      P.Rel x () W) :
    LigT.Ok (fun _ => ligLeaf k2 h a c t) P (fun _ _ R => R.elim c 0) 0 :=
  ligLeaf_ok k2 h a c t P leaf depth dep rel
open Sig in
/-- That leaf is complete.  Let the wires W meet the constraints, and let β open every column of their encoding in the tree.
Then for every oracle G and name there are a record that fits and a body with the tree and the root of β that passes Check. -/
theorem ligero_leaf_complete {K X D A Lin Trp : Type} [Field K] [Fintype K] [CharP K 2] [Fintype X] [Fintype D] [Inhabited D]
    [Fintype A] [Fintype Lin] [Fintype Trp] {k0 k1 : ℕ} (k2 : ℕ) (h : 8 * (k0 + 1) ≤ Fintype.card K)
    (a : Lin → Fin k1 → Fin (k0 + 1) → K) (c : X → Lin → K) (t : Trp → Fin k1 × Fin k1 × Fin k1)
    (P : RoundNodeSpec ((ligSig K X D A Lin Trp k0 k1 k2).lig Lin Trp (k0 + 1) k1 k2)) (leaf : ¬ P.node ())
    (sl : () ∈ P.slots ()) (y : P.y () () () = 0) {x W} (lin : ∀ j, ∑ i, ∑ s, a j i s * W i s = c x j)
    (mul : ∀ u s, W (t u).1 s * W (t u).2.1 s = W (t u).2.2 s) (β) (dp : β.2.1 = P.depth ())
    (tree : ∀ p, ∀ l < P.depth (), P.htr (link β p (l + 1)) = P.sel () p (l + 1) (link β p l))
    (col : ∀ p, link β p (k0 + 4) = .inr (.inl (ligCol (D := D) (A := A) k2 h a c t W p))) (nm) (G : Pt _ → Val _) :
    let Q := LigT.core (fun _ => ligLeaf k2 h a c t) P (fun _ _ R => R.elim c 0) 0
    ∃ ρ β', ρ.1.1.2 = nm ∧ (β'.2 = β.2 ∧ msg β' 0 = msg β 0) ∧ Q.fits ρ () (.inl x) (fun i => G (trunc ρ.1 i)) ∧ Q.Check ρ β' :=
  ligLeaf_complete k2 h a c t P leaf sl y lin mul β dp tree col nm G
/-- Dephase (every sum over its histories) and Test depend only on the effect X = ι†Yι, not on the realisation. -/
theorem realisation {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} {ι' : E →ₗ[ℂ] G} {Y' : G →ₗ[ℂ] G} (hι : ι† ∘ₗ ι = 1)
    (hY : Proj Y) (hι' : ι'† ∘ₗ ι' = 1) (hY' : Proj Y') (e : ι'† ∘ₗ Y' ∘ₗ ι' = ι† ∘ₗ Y ∘ₗ ι) :
    (∀ n C f x, (dephase ι Y n C).ex f x = (dephase ι' Y' n C).ex f x) ∧ ∀ μ n, test ι Y μ n = test ι' Y' μ n :=
  ⟨dephase_indep hι hY rfl hι' hY' e, test_indep hι hY rfl hι' hY' e⟩
end LoggedPcdResults
