import Graupel.Proof.Gauss.Core.Dom
import Graupel.Proof.Gauss.Core.ManyJoinShift
import Graupel.Proof.SignBase
import Graupel.Proof.SignCoreLaw
open Common.Hop Graupel.Lock Graupel.Proof.Hops Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Graupel.Proof.Games Common
open Graupel (RealPair)
open Graupel.Proof.Figures (gaussAt)
open Graupel.Proof.Hops.Core (avg_le_of_le avg_mul avg_bind')
open Graupel.Lock (Stage)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q β : Type} {R : Q → Type} (C : Caps) (E : Engine) (g : (z : Inner) → z.Ans)

theorem law_pure {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
def Alike : Stage (Vec 5 Fq) → Stage (Vec 5 Fq) → Prop
  | .new, .new | .over, .over => True
  | .ready _ a z, .ready _ a' z' => a.v = a'.v ∧ a.accepts (rangeOf a.v) = a'.accepts (rangeOf a.v) ∧ (a.accepts (rangeOf a.v) → z = z')
  | _, _ => False
theorem released_iff (x : Close) (h : Held) : Released x h ↔ x.l' = h.2.1.v ∧ h.2.1.accepts (rangeOf h.2.1.v) := by
  unfold Released Picked.delta Picked.rejected
  constructor
  · rintro ⟨a, b⟩
    have e : x.l' = h.2.1.v := Fin.ext (by omega)
    exact ⟨e, by by_contra c; rw [e, if_neg c] at b; exact one_ne_zero b⟩
  · rintro ⟨a, b⟩; rw [a, if_pos b]; exact ⟨sub_self _, rfl⟩
theorem unlocked_alike (up : (z : Inner) → Prog Q R z.Ans) (x : Close) {n n' a a' z z'}
    (h : Alike (.ready n a z) (.ready n' a' z')) : unlocked C up true x (n, a, z) = unlocked C up true x (n', a', z') := by
  have e : Released x (n, a, z) ↔ Released x (n', a', z') := by
    rw [released_iff, released_iff]; dsimp only; rw [← h.1, h.2.1]
  unfold unlocked
  by_cases r : Released x (n, a, z)
  · have r' := e.1 r
    obtain rfl : z = z' := h.2.2 ((released_iff ..).1 r).2
    simp only [r, r']
  · have r' := mt e.2 r
    simp only [r, r', not_false_eq_true, and_self, if_true]

theorem fixed_late (k : Holder) (cl) (x : Open) (mu b set) : fixed g ((late C E k cl).opens x mu b set) =
    values.bind fun o => (dither E x b).map fun y => (image k.pk.A y,
      keepOf (seen g set) k.s y o (armOf E (seen g set) b x.k k.s k.γ o), set.put (x.cells k.pk.A mu (image k.pk.A y)) o) := by
  have r {δ : Type} := yields_read (ev := (fixed g : Prog Inner Inner.Ans δ → _)) (Yields.call g) set
  refine congrArg values.bind (funext fun o => ?_)
  refine (yields_arm r E b x.k k.s k.γ o _).trans ?_
  exact congrArg (dither E x b).bind (funext fun y => ((yields_keep r k.s y o _).map _).fixed)
def kept (o : Fin 16 → Out) (j : Fin 16) (v : Outcome) : Held :=
  (short (o j), ⟨j, v.1, fun _ => v.2.isSome⟩, modq (v.2.getD 0).1)
def after (A : Mat) (T : Vec 6 Fq) (o : Fin 16 → Out) (c : Fin 16 → Challenge) (out : Challenge → PMF Outcome) :
    PMF (Vec 6 Fq × Option Held) := (firstGood c).elim ((unif _).map (·, none)) fun j =>
  (out (c j)).bind fun v => (shownW A T (c j) v.2).map (·, some (kept o j v))
theorem fixed_shooting (shot : E.Shot) (k : Holder) (x : Open) (mu b set) :
    fixed g ((shooting C E shot k).opens x mu b set) = values.bind fun o =>
      (after k.pk.A k.T o (ballsOf (seen g set) o) fun c => shot b x.k c x.dev x.u).map fun r =>
        (r.1, r.2, set.put (x.cells k.pk.A mu r.1) o) := by
  have r {δ : Type} := yields_read (ev := (fixed g : Prog Inner Inner.Ans δ → _)) (Yields.call g) set
  refine congrArg _ (funext fun o => (yields_balls r _ _).trans ((fixed_map ..).trans (congrArg _ ?_)))
  unfold after
  cases firstGood (ballsOf (seen g set) o) <;> rfl

variable {A : Mat} (G : Smooth A) {dev : ℝ × ℝ} (W : WideEnough dev)
include G W in
theorem avg_image (μ : RealPair) (F : Vec 6 Fq → ℝ≥0∞) :
    avg (gaussAt dev.1 dev.2 μ) (fun y => F (image A y)) ≤ .ofReal phi * avg (unif (Vec 6 Fq)) F :=
  (Core.avg_map _ _ _).symm.le.trans (avg_le_of_le (image_le G W μ) F)
include W in
theorem avg_shift (μ : RealPair) (c : Challenge) (s : Pair) (F : Pair → ℝ≥0∞) :
    avg (gaussAt dev.1 dev.2 μ) (fun y => F (y + (scale c s.1, scale c s.2))) ≤
      .ofReal phi * avg (noisyResponse dev (μ + challengeTimes c s)) F := by
  refine le_trans (le_of_eq ?_) (avg_le_of_le (gaussAt_le W (μ + challengeTimes c s)) F)
  generalize e : (scale c s.1, scale c s.2) = v
  rw [show challengeTimes c s = Core.Join.cast v from e ▸ rfl]
  refine Eq.trans (tsum_congr fun y => ?_)
    ((Equiv.addRight v).tsum_eq fun Z => gaussAt dev.1 dev.2 (μ + Core.Join.cast v) Z * F Z)
  rw [Equiv.coe_addRight, Core.Join.gaussAt_shift W.pos.1.ne' W.pos.2.ne']
theorem opens_le (k : Holder) (T : k.T = image k.pk.A k.s) (G : Smooth k.pk.A) (cl) (x : Open) (mu b set) (c : ℝ≥0∞)
    {F F' : Vec 6 Fq × Option Held × Cover → ℝ≥0∞} (h : ∀ w a a' s, Alike (staged a) (staged a') →
      a.map (·.2.1.v) = a'.map (·.2.1.v) → F (w, a, s) ≤ c * F' (w, a', s)) :
    avg (fixed g ((late C E k cl).opens x mu b set)) F ≤
      .ofReal phi * c * avg (fixed g ((shooting C E (E.shot k.s k.γ) k).opens x mu b set)) F' := by
  rw [fixed_late, fixed_shooting, avg_bind', avg_bind', ← avg_mul]
  refine avg_le_avg fun o _ => ?_
  rw [Core.avg_map, Core.avg_map, after, armOf, mul_assoc, ← avg_mul]
  have flat (a : Pair → Option Held) (a'' : Option Held) (u : ∀ y, Alike (staged (a y)) (staged a'') ∧
      (a y).map (·.2.1.v) = a''.map (·.2.1.v)) :
      avg (dither E x b) (fun y => F (image k.pk.A y, a y, set.put (x.cells k.pk.A mu (image k.pk.A y)) o)) ≤ .ofReal phi *
        avg ((unif _).map (·, a'')) fun r => c * F' (r.1, r.2, set.put (x.cells k.pk.A mu r.1) o) := by
    rw [Core.avg_map]
    exact (avg_le_avg fun y _ => h _ _ _ _ (u y).1 (u y).2).trans
      (avg_image G x.wide _ fun w => c * F' (w, a'', set.put (x.cells k.pk.A mu w) o))
  cases firstGood (ballsOf (seen g set) o) with
  | none => exact flat (fun _ => none) none fun _ => ⟨trivial, rfl⟩
  | some j =>
    simp only [Option.elim, Option.map, keepOf, Engine.shot, outcome]
    generalize E.gate b x.k (ballsOf (seen g set) o j) k.s k.γ = v
    cases acc : v.2 (rangeOf v.1) with
    | false =>
      rw [if_neg Bool.false_ne_true, law_pure, PMF.pure_bind]
      exact flat (fun y => some (short (o j), ⟨j, v.1, v.2⟩, modq (y.1 + scale (ballsOf (seen g set) o j) k.s.1)))
        (some (kept o j (v.1, none))) fun _ => ⟨⟨rfl, acc, fun e => absurd (acc.symm.trans e) Bool.false_ne_true⟩, rfl⟩
    | true =>
      rw [if_pos rfl, PMF.bind_map, avg_bind', ← sub_add_eq_add_sub]
      refine le_trans (avg_le_avg fun y _ => ?_) (avg_shift x.wide _ _ k.s _)
      have e : image k.pk.A (y + (scale (ballsOf (seen g set) o j) k.s.1, scale (ballsOf (seen g set) o j) k.s.2)) -
          scale (ballsOf (seen g set) o j) k.T = image k.pk.A y := by
        rw [Figures.image_add, Core.Join.image_scale, T, add_sub_cancel_right]
      simp only [comp, shownW, Option.elim, law_pure, PMF.pure_map, avg_pure, e]
      exact h _ (some (_, ⟨j, v.1, v.2⟩, _)) (some (kept o j (v.1, some _))) _ ⟨rfl, acc, fun _ => rfl⟩ rfl
end Graupel.Proof.Sign
