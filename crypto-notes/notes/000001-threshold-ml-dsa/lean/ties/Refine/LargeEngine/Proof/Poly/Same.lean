import Refine.LargeEngine.Statement.Ring
import Refine.SeedEngine.Proof.Lam.Newton
import Refine.SeedEngine.Proof.Lam.Eight
/-! # The calls of poly are those of the check ring in the crate seed-engine -/
noncomputable section
namespace Refine.LargeEngine.Poly
open Aeneas Aeneas.Std Rust large_engine
variable {W : Type} (I : poly.Word W)

/-- The same calls, as an instance of the trait of seed-engine. -/
@[reducible] def old : seed_engine.lam.Word W :=
  ⟨I.coremarkerCopyInst, I.coredefaultDefaultInst, I.zeroizeDefaultIsZeroesInst, I.of, I.wide, I.add, I.sub, I.mul⟩
theorem old32 : old U32.Insts.Large_enginePolyWord = seed_engine.U32.Insts.Seed_engineLamWord := rfl
theorem old64 : old U64.Insts.Large_enginePolyWord = seed_engine.U64.Insts.Seed_engineLamWord := rfl
theorem lanes_mul : poly.eight.Lanes.Insts.Large_enginePolyWord.mul I = seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.mul (old I) := rfl
theorem lanes_add : poly.eight.Lanes.Insts.Large_enginePolyWord.add I = seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.add (old I) := rfl
theorem lanes_sub : poly.eight.Lanes.Insts.Large_enginePolyWord.sub I = seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord.sub (old I) := rfl
theorem old_lanes : old (poly.eight.Lanes.Insts.Large_enginePolyWord I) = seed_engine.lam.eight.Lanes.Insts.Seed_engineLamWord (old I) := rfl
theorem base_eq : poly.eight.base I = seed_engine.lam.eight.base (old I) := rfl
theorem sixteen_eq : poly.eight.sixteen I = seed_engine.lam.eight.sixteen (old I) := by
  unfold poly.eight.sixteen seed_engine.lam.eight.sixteen poly.eight.sixteen.H seed_engine.lam.eight.sixteen.H
  rw [base_eq]; rfl
theorem thirty_two_eq : poly.eight.thirty_two I = seed_engine.lam.eight.thirty_two (old I) := by
  unfold poly.eight.thirty_two seed_engine.lam.eight.thirty_two poly.eight.thirty_two.H seed_engine.lam.eight.thirty_two.H
  rw [sixteen_eq]; rfl
theorem sixty_four_eq : poly.eight.sixty_four I = seed_engine.lam.eight.sixty_four (old I) := by
  unfold poly.eight.sixty_four seed_engine.lam.eight.sixty_four poly.eight.sixty_four.H seed_engine.lam.eight.sixty_four.H
  rw [thirty_two_eq]; rfl
theorem half_eq : poly.eight.half I = seed_engine.lam.eight.half (old I) := by
  unfold poly.eight.half seed_engine.lam.eight.half poly.eight.half.H seed_engine.lam.eight.half.H
  rw [sixty_four_eq]; rfl
theorem whole_eq : poly.eight.whole I = seed_engine.lam.eight.whole (old I) := by
  unfold poly.eight.whole seed_engine.lam.eight.whole poly.eight.whole.H seed_engine.lam.eight.whole.H
  rw [half_eq]; rfl
theorem reduce_eq : poly.reduce I = seed_engine.lam.reduce (old I) := rfl
theorem total_eq : poly.eight.total I = seed_engine.lam.eight.total (old I) := rfl
theorem put_eq : poly.eight.put I = seed_engine.lam.eight.put (old I) := rfl
theorem take_eq : poly.eight.take I = seed_engine.lam.eight.take (old I) := rfl
theorem times_eq : poly.times I = seed_engine.lam.times (old I) := rfl
theorem plus_eq : poly.plus I = seed_engine.lam.plus (old I) := rfl
theorem low_eq : poly.low I = seed_engine.lam.low (old I) := rfl
theorem add_scaled_eq : poly.add_scaled I = seed_engine.lam.add_scaled (old I) := rfl
theorem inverse_eq : poly.inverse I = seed_engine.lam.inverse (old I) := rfl
theorem powers_eq : poly.powers I = seed_engine.lam.powers (old I) := rfl

end Refine.LargeEngine.Poly
