import Ml87.Glaze.Moulin.Proof.Engine.FactsMaps
import Ml87.Glaze.Moulin.Proof.Engine.FormStageFormed
-- A copy of `Moulin.Proof.Engine.FormStageHard`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] poly co onCo family elt hidden Hidden.hint Scene.exchange Scene.products Scene.middle Scene.finish
  Scene.rest Scene.weigh Scene.J Scene.dot Scene.proj Scene.values uncell cell near cut pos cen challenge moved tau Scene.map
  Scene.b covers toss opening Scene.dealing Scene.back Scene.η Scene.ct Common.Coin.unif nth Form.on Scene.pairs
attribute [local irreducible] Ops.run Accepts flat

def hardSamples (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) : Field G → O
  | .line (.ua i e) => D.plain (part j b c) (.ua i e) + noise j c (.ua i e)
  | .line (.ub g) => D.plain (part j b c) (.ub g) + noise j c (.ub g)
  | .kb r => Γ • (b 0) - D.s.ka r * b 1 + nth b (3 + r)
  | .ka r => D.s.ka r * b 0 + nth b (2 + r)
  | .ct k => D.s.a k * b 0 + (q : ℤ) • n k
  | _ => 0
theorem part_add (b b' : Fin 4 → O) (c c' : Fin 44 → O) : part j (b + b') (c + c') = part j b c + part j b' c' := by
  funext p; cases p <;> simp only [part, Pi.add_apply, add_zero, nth_add]
  split_ifs <;> simp
theorem noise_add (c c' : Fin 44 → O) : noise j (c + c') = noise j c + noise j c' := by
  funext l; cases l <;> simp only [noise, Pi.add_apply, add_zero, nth_add]
  split_ifs <;> simp
variable (n n' : Fin 176 → O) (b b' : Fin 4 → O) (c c' : Fin 44 → O) (loose : Inputs)
theorem upload_arg (i : Fin 176) : D.s.a i * (sec j n b c loose).w .sk + (sec j n b c loose).nz i +
      hardSamples D j n' b' c' (.ct i) =
    D.s.a i * (sec j (n + (q : ℤ) • n') (b + b') (c + c') loose).w .sk + (sec j (n + (q : ℤ) • n') (b + b') (c + c') loose).nz i := by
  simp only [sec, part, hardSamples, Pi.add_apply, Pi.smul_apply]; ring
theorem padded_ka (u y : Field G → O) (r : Fin 1) : padded u y (.ka r) = y (.ka r) := (rfl)
theorem padded_kb (u y : Field G → O) (r : Fin 1) : padded u y (.kb r) = y (.kb r) := (rfl)
theorem first_hard (u : Field G → O) : D.first (sec j n b c loose) (padded u (hardSamples D j n' b' c')) =
    D.first (sec j (n + (q : ℤ) • n') (b + b') (c + c') loose) (padded u 0) := by
  funext f
  unfold Scene.first
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _
  case line.ua | line.ub =>
    refine congrArg (pos Q0) ?_
    simp only [sec, padded, hardSamples, part_add, noise_add, plain_add, Pi.add_apply, Pi.zero_apply]
    abel
  case ct k => simp only [padded, upload_arg, Pi.zero_apply, add_zero]
  case ka | kb =>
    refine congrArg (pos QK) ?_
    simp only [padded_ka, padded_kb]
    simp only [sec, hardSamples, part, nth_add, Pi.add_apply, Pi.zero_apply, smul_add, mul_add]
    abel
  case line.ca | line.cb =>
    refine congrArg (pos Q0) ?_
    simp only [sec, padded, part, noise, Scene.plain]
  case cm =>
    refine congrArg (pos Q) ?_
    simp only [sec, padded, part, Scene.hide]
  all_goals exact Eq.trans (b := 0) rfl rfl
theorem cast_q : ((q : ℤ) : Fq) = 0 := by rw [Int.cast_natCast]; exact ZMod.natCast_self q
theorem shares_hard (X : Fin 4 → O) (Y : Fin 44 → O) : shares D (sec j (n + (q : ℤ) • n') X Y loose) =
    Sum.elim (fun v => cell (n v.1 - res D (sec j (n + (q : ℤ) • n') X Y loose) v.1) v.2) 0 := by
  unfold shares
  refine congrArg (fun f : Spot → Fq => Sum.elim f (0 : Fin 192 × Cell → Fq)) (funext fun v => ?_)
  rw [Scene.phase, res, cell_sub, cell_sub]
  show cell (n v.1 + (q : ℤ) • n' v.1) v.2 - _ = _
  rw [cell_add, cell_smul, cast_q, zero_mul, add_zero]
theorem whole_from (n : Hidden fun _ : Fin 176 => 1) (b : Hidden fun _ : Fin 4 => 1) (c : Hidden fun _ : Fin 44 => 16) :
    Ops.whole D ⟨id, hintFrom n, hintFrom b, hintFrom c⟩ j (n.known + (q : ℤ) • n') (b.known + b') (c.known + c') =
      OptionT.lift drawLoose >>= fromHidden D j n b c (hardSamples D j n' b' c') := by
  unfold Ops.whole fromHidden
  dsimp only [id]
  refine bind_congr fun loose => bind_congr fun k => bind_congr fun cuL => bind_congr fun cu => bind_congr fun _ =>
    bind_congr fun u => congrArg (Ops.run D _ j) ?_
  have hr (i : Fin 176) : cen π0 (pos Q (D.s.a i * (sec j n.known b.known c.known loose).w .sk +
      (sec j n.known b.known c.known loose).nz i + hardSamples D j n' b' c' (.ct i))) =
      res D (sec j (n.known + (q : ℤ) • n') (b.known + b') (c.known + c') loose) i :=
    congrArg (fun y => cen π0 (pos Q y)) (upload_arg D j _ _ _ _ _ _ loose i)
  simp only [hr, first_hard, shares_hard]
  rfl
end Moulin.Engine.Hiding
