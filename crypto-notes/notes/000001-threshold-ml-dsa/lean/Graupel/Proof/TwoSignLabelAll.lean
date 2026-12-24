import Graupel.Proof.Layer.All
import Graupel.Proof.SignLabelAll
import Graupel.Proof.TwoSignLabelLwr
open Common Common.Hop Graupel.Proof.Sign Graupel.Reductions
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Call Caps Cover Holder InReply Inner Label Marks Tries blocks fresh gap own rewrite)
export Graupel (GeneratorSeed Site Streams)
export Graupel.Reductions (toInner)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.Labels
export Graupel.Proof.Sign.Labels (Tied fixed_sample fixed_second layer_tied making_top mixing redraws_near rewritten rewritten_apart told_forges told_mid told_rewrite told_use turn via_rewrite)
end Graupel.Proof.Two.Sign.Labels
noncomputable section
namespace Graupel.Proof
namespace Two
namespace Sign
namespace Labels
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops (Tools rank)
open Common (Nothing)
open Graupel.Lock (told told_map told_sample fixed_told with_via with_call)
open Common (via_sample via_each)
open Common.Reprogram (unif_prod)
variable {Q Q' β : Type} {R : Q → Type} (C : Caps) (E : Engine)

theorem top_eq (T : Tools) (B) : (hybrid C E false).chance B = (tried C E .real).chance (toInner.run B) := by
  have : ∀ z, Countable (Two Sign.Label.Ans Sign.Inner.Ans z) := fun
    | .inl (.tau _) => inferInstanceAs (Countable Dig)
    | .inl (.name ..) => inferInstanceAs (Countable Seed)
    | .inl (.gen _) => inferInstanceAs (Countable Streams)
    | .inr z => inferInstanceAs (Countable z.Ans)
  unfold hybrid played tried toInner
  apply layer_tied T.tables (ν := Mid.dist) (ν₀ := Label.dist) (ν₁ := Inner.dist) Sum.swap turn Sum.swap_leftInverse.injective
    (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _) fun (s : (Holder × GeneratorSeed) × Tries E.Block × Marks) (U : Marks)
      (u : Holder × Tries E.Block × Cover) => s.2.2 = U ∧ u = (s.1.1, s.2.1, fun _ => none)
  · intro g
    simp only [fixed_bind, fixed_map, fixed_sample, PMF.bind_map]
    exact .same fun k => .left fun K => .pure ⟨rfl, rfl, rfl⟩
  · rintro g x ⟨⟨k, K⟩, t, U⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := Lock.told_call ..
    rcases x with (z | z) | x | u
    · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
    · show Tied _ (fixed _ (_ <$> _ <$> (U z).elim _ _)) (lawWith _ (_ <$> (U z).elim _ _) _)
      cases U z
      · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
      · exact .pure ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _ <$> mixing ..)) (PMF.bind (fixed _ (second (_ <$> _ <$> fresh ..))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_map, fixed_map, mixing, fresh, fixed_sample]
      split_ifs; swap
      · simp only [fixed_pure, PMF.pure_map, PMF.pure_bind]; exact .pure ⟨rfl, rfl, rfl⟩
      rw [making_top, rewritten_apart, fixed_map, fixed_sample]
      simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp]
      refine .same fun b => ?_
      have e (H : (y : Call Inner (Fin 8) ⊕ Label) → _ → PMF (Two InReply Sign.Label.Ans y × _)) (s : Holder × Tries E.Block × Cover) :
          lawWith H (rewrite ((·, ()) <$> sample (unif Streams)) x U) s = (rewritten ((unif Streams).map (·, ())) x U).map (·, s) := by
        refine (congrArg (lawWith H · s) (via_rewrite (R := Nothing) (fun e => e.elim)
          ((·, ()) <$> sample (unif Streams)) x U).symm).trans ?_
        rw [with_via H (g := fun _ => ()) fun e => e.elim, told_rewrite, told_map, told_sample]
      refine .eqs rfl ((Lock.with_map ..).trans (congrArg _ (e ..))) ?_
      rw [PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _)) (PMF.bind (fixed _ (second (_ <$> _))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_told, fixed_told]
      refine .eqs (congrArg _ (told_use C E _ _ _ (told_mid _) ..))
        (congrArg (fun p => PMF.bind (PMF.map _ p) _) (told_use C E _ _ _ below ..)) ?_
      rw [PMF.map_comp, PMF.map_comp, PMF.bind_map]
      exact .same fun _ => .pure ⟨rfl, rfl, rfl⟩
  · rintro g o ⟨⟨k, K⟩, t, U⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := Lock.told_call ..
    refine ((fixed_told ..).trans (told_forges C E _ _ _ (told_mid _) ..)).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
    simp only [fixed_map, decide_true, Bool.and_true]
    exact ((PMF.map_id _).trans ((fixed_told ..).trans (told_forges C E _ _ _ below ..))).symm
theorem hybrid_le (T : Tools) (B) :
    (hybrid C E true).chance B ≤ (hybrid C E false).chance B + gap (blocks E) ((toBlocks C E).run B ()) := by
  have step : gap (blocks E) ((toBlocks C E).run B ()) = |(hybrid C E true).chance B - (hybrid C E false).chance B| :=
    congrArg₂ (fun a b => |a - b|) (blocks_eq C E T true B).symm (blocks_eq C E T false B).symm
  rw [step]
  linarith [le_abs_self ((hybrid C E true).chance B - (hybrid C E false).chance B)]
end Labels
open Graupel.Proof.Two.Sign.Labels
theorem hop12 : Hop12 := fun C E B v p b => by
  have T := Hops.tools
  have near := redraws_near C.blocks T (n := own C) (by unfold own; omega) ((outside C E).run B) (v.under (max · 1) 0)
    (fun k n m μ h => p _ _ m μ h) (outside_bounds C E T B v b)
  rw [← core_out C E T, ← out_hybrid C E T] at near
  simp only [Gains.under, max_self, mul_zero, add_zero] at near
  have le := hybrid_le C E T B
  rw [top_eq C E T] at le
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl near
end Sign
end Two
end Graupel.Proof
