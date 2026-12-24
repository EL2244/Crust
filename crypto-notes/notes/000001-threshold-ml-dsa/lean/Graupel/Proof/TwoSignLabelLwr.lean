import Graupel.Proof.SignLabelLwr
import Graupel.Proof.TwoSignLabelOut
open Common.Hop Graupel.Proof.Sign Graupel.Reductions
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps Holder Marks Mid Tries asked blocks hosting keep real)
export Graupel (GeneratorSeed Site Streams)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.Labels
export Graupel.Proof.Sign.Labels (beside fixed_sample fixed_second layer_tied told_forges told_marking told_mid told_side with_told)
end Graupel.Proof.Two.Sign.Labels
noncomputable section
namespace Graupel.Proof.Two.Sign.Labels
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops (Tools rank)
open Common (Nothing)
open Graupel.Lock (told told_map told_bind told_sample told_each told_pure told_call told_via fixed_told)
open Common.Reprogram (unif_prod)
variable {Q σ α : Type} (C : Caps) (E : Engine)

theorem blocks_eq (T : Tools) (real : Bool) (B) :
    (hybrid C E real).chance B = (blocks E real).chance ((toBlocks C E).run B) := by
  have : ∀ z, Countable (Two Sign.Mid.Ans Nothing z) := fun
    | .inl (.inl z) => inferInstanceAs (Countable z.Ans)
    | .inl (.inr (.tau _)) => inferInstanceAs (Countable Dig)
    | .inl (.inr (.name ..)) => inferInstanceAs (Countable Seed)
    | .inl (.inr (.gen _)) => inferInstanceAs (Countable Streams)
    | .inr e => e.elim
  have keep (g : (z : Mid ⊕ Empty) → Two Sign.Mid.Ans Nothing z) {α : Type} (p : Prog _ _ α) (K : GeneratorSeed) :
      lawWith (fun y t => fixed g (under Sign.Mid.Ans (fun x s => (·, s) <$> sample (making E real s)) y t)) p K =
        (told (beside (fun _ : Unit => making E real K) fun z => g (.inl z)) p).map (·, K) := with_told (fun
    | .inl _ => (fixed_second ..).trans ((fixed_map ..).trans (congrArg _ (fixed_sample ..)))
    | .inr z => (PMF.pure_map (·, K) (g (.inl z))).symm) p
  show _ = (asked (unif GeneratorSeed) fun K (_ : Unit) => making E real K).chance ((labelled C E fun _ => call ()).run B)
  unfold hybrid played asked labelled
  apply layer_tied T.tables (ν := Mid.dist) (ν₀ := Mid.dist) Sum.inl (fun _ => id) Sum.inl_injective
    (fun _ => PMF.map_id _) fun s (t : (Holder × GeneratorSeed) × Tries E.Block × Marks) (K : GeneratorSeed) => s = ((t.1.1, K), t.2)
  · intro g
    simp only [keep, fixed_bind, fixed_map, fixed_sample, fixed_pure, told_bind, told_sample, told_pure, PMF.bind_map,
      PMF.map_bind, PMF.pure_map, comp_def]
    rw [PMF.bind_comm (unif GeneratorSeed)]
    exact .same fun _ => .same fun _ => .right fun _ => .pure ⟨rfl, rfl⟩
  · rintro g x _ ⟨⟨k, K'⟩, t, U⟩ K rfl
    rw [keep, hosting, hosting, fixed_map, told_map, told_marking C E (a := fun _ : Unit => making E real K)
      (make := fun _ => call ()) _ (told_call ..), PMF.map_comp]
    exact .maps fun _ => ⟨rfl, rfl⟩
  · rintro g o _ ⟨⟨k, K'⟩, t, U⟩ K rfl
    rw [keep, PMF.bind_map]
    refine ((fixed_told ..).trans (told_forges C E _ _ _ (told_mid _) ..)).trans (Eq.trans ?_ (PMF.bind_pure _).symm)
    exact (told_forges C E _ _ _ (told_side (fun _ : Unit => making E real K) fun z => g (.inl z)) ..).symm
end Graupel.Proof.Two.Sign.Labels
