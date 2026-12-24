import MoulinTables.Proof.Engine.Layer.Three.Moves
import MoulinTables.Proof.Engine.Layer.Three.Real
import MoulinTables.Proof.Engine.Layer.Three.Counts

/-! # From pads and noise on keys to the ideal ones, in three rounds -/
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Opened Layer Keyed
open _root_.MoulinTables.Run.Frame
open scoped ENNReal

section
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
theorem targets_honest (X : F.Rules C C') (x y) (h : X.profile.parse x = some y) : ∀ j ∈ p.preparers \ C, j ∈ y.prog.targets ∧ j ∉ (F.setting C C').corrupt := by
  intro j hj
  rcases x with o | x
  · have h : (if o.Fits then some _ else none) = some y := h
    split_ifs at h
    exact Option.some.inj h ▸ mem_sdiff.1 hj
  · cases h
variable {V : Build (F.setting C C')} (L : Layers V) (ν : Shares → PMF Pair) (N : ℕ) (W : Env V.Call (Outer.Ans V.O.Ans))
theorem behind_le (hk : Keyless) {δ : ℝ} {P : KeyShown → L.Player (Bytes × Sig)} {c : Tally} {q : ℕ} (near : L.Near ν δ) (hP : ∀ w, L.Calls (P w) c q) :
    (mean (unif (Keys L)) fun κ => W.law (shielded V L.label (p.preparers \ C) κ (L.play N P)) True) ≤
      (mean (unif (Keys L)) fun κ => W.law (shielded V L.label (p.preparers \ C) κ (onKeysShown N ν fun w => L.unpadded (P w))) True) +
        .ofReal (L.cost δ q c.moves) := by
  have k := hk (scheme L ν) δ (scheme_ok L ν near) (whole L ν N W P) q c.moves ((p.N + 1) * c.moves) (whole_table ν N W) (whole_cell ν N W hP)
    (whole_draws ν N W hP) (whole_price ν N W hP) (whole_once ν N W)
  have a : (mean (unif (Keys L)) fun κ => W.law (shielded V L.label (p.preparers \ C) κ (L.play N P)) True) =
      mean (unif (Keys L)) fun κ => lazy (scheme L ν).ν ((whole L ν N W P).via ((scheme L ν).real κ)) (fun _ => none) True :=
    mean_congr _ fun κ _ => real_eq L ν N W κ P
  have b : lazy (scheme L ν).ν ((whole L ν N W P).via (scheme L ν).ideal) (fun _ => none) True ≤
      mean (unif (Keys L)) fun κ => W.law (shielded V L.label (p.preparers \ C) κ (onKeysShown N ν fun w => L.unpadded (P w))) True :=
    (mean_const (unif (Keys L)) _).symm.trans_le (mean_mono _ fun κ _ => ideal_le L ν N W κ P)
  have e : L.cost δ q c.moves = q / Fintype.card L.Secret + q / Fintype.card L.Fresh + (q + c.moves) * c.moves / Fintype.card L.Seed +
      ((p.N + 1) * c.moves : ℕ) * δ := by
    simp only [Layers.cost, Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [a, e]
  refine le_trans ?_ (add_le_add b le_rfl)
  convert k
end

theorem layersToKeys_of (hw : Shields) (hk : Keyless) : LayersToKeys := fun p F C C' X V L N ν δ P c q near hP => by
  refine ⟨?_, fun w => unpadded_calls (hP w)⟩
  obtain ⟨W, e⟩ := hw _ V X.profile matching L.label (p.preparers \ C) (targets_honest X)
  have pos : 0 ≤ L.cost δ q c.moves := by have := (scheme_ok L ν near).pos; unfold Layers.cost; positivity
  have one : (mean (unif (Keys L)) fun κ => W.law (shielded V L.label (p.preparers \ C) κ (onKeysShown N ν fun w => L.unpadded (P w))) True) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => PMF.coe_le_one ..)
  refine (e _).trans_le ((ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨one, ENNReal.ofReal_ne_top⟩) (behind_le L ν N W hk near hP)).trans_eq ?_)
  rw [ENNReal.toReal_add one ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal pos]
  exact congrArg (· + _) (e _).symm

end MoulinTables.Run
