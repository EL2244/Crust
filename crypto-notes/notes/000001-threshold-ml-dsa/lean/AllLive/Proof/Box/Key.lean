import AllLive.Proof.Box.KeyBase
import Common.Ladder.Proof.Convolve
import Common.Tools.Law
/-! # The step to MLWE -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call look)
open scoped ENNReal
variable {α β γ : Type} {r : Row} (C : Finset r.Party) (qs : ℕ) (S : Finset r.Party) (B : Inner.Caller r)

theorem avg_swap (p : PMF α) (p' : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' (F a)) = avg p' fun b => avg p fun a => F a b := by
  simp only [avg, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]; exact tsum_congr fun b => tsum_congr fun a => by ring
theorem avg_map' (p : PMF α) (f : α → β) (F : β → ℝ≥0∞) : avg (p.map f) F = avg p fun a => F (f a) := avg_map p f F
theorem avg_bind' (p : PMF α) (f : α → PMF β) (F : β → ℝ≥0∞) : avg (p.bind f) F = avg p fun a => avg (f a) F := by
  rw [avg_bind]; rfl
theorem avg_unif_add [AddGroup γ] [Fintype γ] (c : γ) (F : γ → ℝ≥0∞) : avg (unif γ) (fun b => F (b + c)) = avg (unif γ) F := by
  rw [← avg_map', Ladder.unif_add_right]
theorem aside_upper (p : P β) : aside (fun e : Empty => e.elim) (Inner.upper p) = p := by
  have h (T : (z : Empty) → Option (Nothing z)) : (Inner.upper p).serve (keeps fun e : Empty => e.elim) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
  rw [aside, h, Functor.map_map]; exact (id_map p).trans rfl
theorem toKey_run (a : Rho × Mat) (b : Vec 6 Fq) : (Inner.toKey C qs S).run B (a, b) =
    sample (r.spareLaw S) >>= fun sp => sample (r.othersLaw S) >>= fun x =>
      (fun v => v = true) <$> innerRun C qs call (B (Inner.begin C a (b + image a.2 sp) x).1) (Inner.begin C a (b + image a.2 sp) x).2 := by
  conv_rhs => rw [← aside_upper (sample (r.spareLaw S) >>= fun sp => sample (r.othersLaw S) >>= fun x =>
      (fun v => v = true) <$> innerRun C qs call (B (Inner.begin C a (b + image a.2 sp) x).1) (Inner.begin C a (b + image a.2 sp) x).2)]
  rw [Layer.run]
  congr 1
  · funext e; exact e.elim
  · dsimp only [Inner.toKey]
    simp only [Inner.upper, innerRun, Common.via_bind, Common.via_sample, Common.via_map, Common.Hop.via_serve,
      _root_.map_bind, bind_assoc, pure_bind]
    rfl
theorem map_eq_true (μ : PMF Bool) : μ.map (fun v => v = true) True = μ true := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
theorem lazy_sample_bind {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : PMF α) (f : α → Prog Z V β) (T) :
    lazy ν (sample p >>= f) T = p.bind fun b => lazy ν (f b) T := rfl
theorem lazy_toKey (a : Rho × Mat) (b : Vec 6 Fq) :
    lazy (fun _ => unif Out) ((Inner.toKey C qs S).run B (a, b)) (fun _ => none) True =
      avg (r.spareLaw S) fun sp => avg (r.othersLaw S) fun x => value C qs B (Inner.begin C a (b + image a.2 sp) x) := by
  rw [toKey_run, lazy_sample_bind, PMF.bind_apply]
  refine tsum_congr fun sp => congrArg _ ?_
  rw [lazy_sample_bind, PMF.bind_apply]
  refine tsum_congr fun x => congrArg _ ?_
  rw [lazy_map, map_eq_true]; rfl
theorem ofReal_pr (p : P Prop) : ENNReal.ofReal (World.rom.Pr p) = lazy (fun _ => unif Out) p (fun _ => none) True := by
  show ENNReal.ofReal (((Env.random fun _ : Bytes => unif Out).law p True).toReal) = _
  rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  exact congrArg (· True) (Env.law_random _ p)
/-- The distinguisher's chance on a key with secret `s` and on a uniform key. -/
theorem ofReal_real (χ : PMF Pair) : ENNReal.ofReal (World.rom.Pr (do
      let a ← World.rom.matrix; (Inner.toKey C qs S).run B (a, image a.2 (← sample χ)))) =
    avg (unif (Rho × Mat)) fun a => avg χ fun s => avg (r.spareLaw S) fun sp => avg (r.othersLaw S) fun x =>
      value C qs B (Inner.begin C a (image a.2 s + image a.2 sp) x) := by
  refine (ofReal_pr _).trans ?_
  show ((unif (Rho × Mat)).bind fun a => χ.bind fun s => lazy _ ((Inner.toKey C qs S).run B (a, image a.2 s)) _) True = _
  rw [PMF.bind_apply]; refine tsum_congr fun a => congrArg _ ?_
  rw [PMF.bind_apply]; refine tsum_congr fun s => congrArg _ ?_
  exact lazy_toKey C qs S B a _
theorem ofReal_ideal : ENNReal.ofReal (World.rom.Pr (do
      let a ← World.rom.matrix; (Inner.toKey C qs S).run B (a, ← sample (unif (Vec 6 Fq))))) =
    avg (unif (Rho × Mat)) fun a => avg (unif (Vec 6 Fq)) fun b => avg (r.othersLaw S) fun x =>
      value C qs B (Inner.begin C a b x) := by
  refine (ofReal_pr _).trans ?_
  show ((unif (Rho × Mat)).bind fun a => (unif (Vec 6 Fq)).bind fun b => lazy _ ((Inner.toKey C qs S).run B (a, b)) _) True = _
  rw [PMF.bind_apply]; refine tsum_congr fun a => congrArg _ ?_
  rw [PMF.bind_apply]
  simp only [lazy_toKey]
  change avg (unif (Vec 6 Fq)) (fun b => avg (r.spareLaw S) fun sp => _) = _
  rw [avg_swap]
  rw [show (fun sp => avg (unif (Vec 6 Fq)) fun b => avg (r.othersLaw S) fun x =>
      value C qs B (Inner.begin C a (b + image a.2 sp) x)) = fun _ => avg (unif (Vec 6 Fq)) fun b =>
        avg (r.othersLaw S) fun x => value C qs B (Inner.begin C a b x) from
    funext fun sp => avg_unif_add (image a.2 sp) fun b => avg (r.othersLaw S) fun x => value C qs B (Inner.begin C a b x)]
  exact avg_const _ _
theorem ofReal_keyless : ENNReal.ofReal ((keyless C qs S).chance B) =
    avg (unif (Rho × Mat)) fun a => avg (unif (Vec 6 Fq)) fun b => avg (r.othersLaw S) fun x =>
      value C qs B (Inner.begin C a b x) := by
  rw [keyless, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rfl
end AllLive.Proof.Steps
