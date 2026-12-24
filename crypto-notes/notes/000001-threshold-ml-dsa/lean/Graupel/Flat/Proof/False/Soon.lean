import Graupel.Flat.Proof.False.Ahead
import Graupel.Flat.Proof.False.Cover
import Graupel.LockHides.Proof.Each
/-! # Flat Graupel: the challenge and the verdict come first, at one call fix -/
open Common.Hop
noncomputable section
namespace Graupel.Flat.Signer.Swap
open Classical Function Common Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Held Cover Yields Smooth values phi ballsOf avg_image avg_shift law_pure)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul)
open Graupel.Proof.Hops.Tool.Hyb (avg_comm)
open Graupel.Rejection (Outcome outcome)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood
variable (C : Caps) (k : Holder) (g : (z : Inner) → z.Ans)

abbrev Values := Fin 16 → Out
theorem values_eq : values = unif Values := (Lock.unif_each ..).symm
/-- The opening on the values o. -/
def opening (o : Values) (d : Try) (μ : Bytes) (W : Rounded) (s : Cover × Unit) :
    Prog Inner Inner.Ans (GateKey × Try × Cover × Unit) :=
  (fun h => (d.gk, { d with μ := μ, W := W, held := h }, s.1.put (points k.toGiven μ W d.gk) o, s.2)) <$>
    picked k (read call s.1) d o
theorem opens_eq (d μ W s) : (lateCode C .blinded k).opens d μ W s = sample (unif Values) >>= fun o => opening k o d μ W s := by
  rw [← values_eq]
  exact congrArg (Prog.draw values) (funext fun o => Functor.map_map (f := Prog Inner Inner.Ans) ..)
/-- The game blinded, with the 16 values drawn at fix. -/
def moved16 := ahead 0 (lateCode C .blinded k) (opening k)
abbrev sooner := shooting C (Rejection.real k.s k.Γ) k.toGiven
/-- No value is written at an input of 48 bytes. -/
def Short (set : Cover) : Prop := ∀ y : Bytes, y.length = 48 → set y = none
theorem Short.pick {set : Cover} (h : Short set) (o) : pickOf (seen g set) o = pickOf (fun y => g (.inl (.H y))) o := by
  have : ballsOf (seen g set) o = ballsOf (fun y => g (.inl (.H y))) o :=
    funext fun j => by rw [ballsOf, ballsOf, seen, h _ (length_take (by decide) _)]; rfl
  rw [pickOf, pickOf, this]
theorem Short.put {set : Cover} (h : Short set) {y : Fin 16 → Bytes} (long : ∀ j, (y j).length ≠ 48) (o) : Short (set.put y o) := by
  unfold Proof.Sign.Cover.put
  induction List.finRange 16 generalizing set with
  | nil => exact h
  | cons j l ih => exact ih fun x e => (update_of_ne (fun c : x = y j => long j (c ▸ e)) ..).trans (h x e)
theorem points_long (G : Given) (μ W gk j) : (points G μ W gk j).length ≠ 48 := by
  rw [points, rankedPoints, List.length_append, length_w1Encode]; omega
/-- A fixed attempt in the two games: the later pick of the first shows what the second keeps. -/
def Ahead (d : Try × Values) (d' : Try) : Prop := d.1.gk = d'.gk ∧ d.2 = d'.values ∧
  Option.Rel Same ((pickOf (fun y => g (.inl (.H y))) d.2).map (heldOf k d.1)) d'.held
def kept (c : Pick) (v : Outcome) : Held := (c.1, ⟨0, v.1, fun _ => v.2.isSome⟩, modq (v.2.getD 0).1)
theorem fixed_moved (x : Fix) (b s) : fixed g ((moved16 C k).fixes x b s) = (unif Values).bind fun o => gateKeys.bind fun gk =>
    (dither k.toGiven x b gk).map fun y =>
      (image k.A y + wMask k.wMatrix gk, { τ := x.τ, block := b, gk := gk, y := y }, o) := rfl
theorem fixed_sooner (x : Fix) (b set) : fixed g ((sooner C k).fixes x b set) = gateKeys.bind fun gk => values.bind fun o =>
    (pickOf (seen g set) o).elim ((unif _).map (·, { τ := x.τ, gk := gk, values := o })) fun c =>
      (Rejection.real k.s k.Γ b x.k c.2 x.dev (x.shift k.toGiven gk)).bind fun v =>
        (v.2.elim (unif _) fun Z => pure (image k.A Z - scale c.2 k.t + wMask k.wMatrix gk)).map
          (·, { τ := x.τ, gk := gk, values := o, held := some (kept c v) }) := by
  refine congrArg gateKeys.bind (funext fun gk => congrArg values.bind (funext fun o => ?_))
  refine (yields_firstPick (fixed_read g set) o _).trans ?_
  cases pickOf (seen g set) o <;> rfl
theorem avg_add_unif (m : Vec 6 Fq) (F : Vec 6 Fq → ℝ≥0∞) : avg (unif _) (fun w => F (w + m)) = avg (unif _) F := by
  conv_rhs => rw [← unif_map_add m, avg_map']
  simp only [add_comm]
theorem fixes_le (T : k.t = image k.A k.s) (G : Smooth k.A) (x : Fix) (b) {set} (hs : Short set) (c : ℝ≥0∞)
    {F : Vec 6 Fq × Try × Values → ℝ≥0∞} {F' : Vec 6 Fq × Try → ℝ≥0∞}
    (h : ∀ w d d', Ahead k g d d' → F (w, d) ≤ c * F' (w, d')) :
    avg (fixed g ((moved16 C k).fixes x b (set, ()))) F ≤
      .ofReal phi * c * avg (fixed g ((sooner C k).fixes x b set)) F' := by
  rw [fixed_moved, fixed_sooner, PMF.bind_comm, values_eq, avg_bind', avg_bind', ← avg_mul]
  refine avg_le_avg fun gk _ => ?_
  rw [avg_bind', avg_bind', ← avg_mul]
  refine avg_le_avg fun o _ => ?_
  rw [avg_map', hs.pick, mul_assoc, ← avg_mul]
  have flat (d' : Try) (u : ∀ y, Ahead k g ({ τ := x.τ, block := b, gk := gk, y := y }, o) d') :
      avg (dither k.toGiven x b gk) (fun y => F (image k.A y + wMask k.wMatrix gk,
        { τ := x.τ, block := b, gk := gk, y := y }, o)) ≤ .ofReal phi * avg ((unif _).map (·, d')) fun r => c * F' r := by
    rw [avg_map', ← avg_add_unif (wMask k.wMatrix gk)]
    exact (avg_le_avg fun y _ => h _ _ _ (u y)).trans
      (avg_image G x.wide _ fun w => c * F' (w + wMask k.wMatrix gk, d'))
  cases p : pickOf (fun y => g (.inl (.H y))) o with
  | none => exact flat _ fun _ => ⟨rfl, rfl, by rw [p]; exact .none⟩
  | some a =>
    simp only [Option.elim_some, Rejection.real, outcome]
    cases acc : (rejectionTest b x.k a.2 k.s k.Γ).2 (rangeOf (rejectionTest b x.k a.2 k.s k.Γ).1) with
    | false =>
      rw [if_neg Bool.false_ne_true, law_pure, PMF.pure_bind]
      exact flat _ fun _ => ⟨rfl, rfl, by
        rw [p]; exact .some ⟨rfl, acc, fun e => absurd (acc.symm.trans e) Bool.false_ne_true⟩⟩
    | true =>
      rw [if_pos rfl, PMF.bind_map, avg_bind', ← sub_add_eq_add_sub]
      refine le_trans (avg_le_avg fun y _ => ?_) (avg_shift x.wide _ _ k.s _)
      have e : image k.A (y + (scale a.2 k.s.1, scale a.2 k.s.2)) - scale a.2 k.t = image k.A y := by
        rw [Proof.Figures.image_add, Proof.Hops.Core.Join.image_scale, T, add_sub_cancel_right]
      simp only [comp, Option.elim, law_pure, PMF.pure_map, avg_pure, e]
      exact h _ _ _ ⟨rfl, rfl, by rw [p]; exact .some ⟨rfl, acc, fun _ => rfl⟩⟩
end Graupel.Flat.Signer.Swap
