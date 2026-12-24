import Model.LF.LinkA
import Model.Ideal
import Model.Lighter.Round
import Model.Lighter.GaMass
/-! The laws of rounding and of kits. -/
namespace E2E.LF
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PF2 Lighter
open Sig (sumTo sumTo_congr NP)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifNat sumTo

theorem row_G (n : Nat) : 0 < (rowL.part n).G ∧ 1944 % (rowL.part n).G = 0 := by unfold Row.part; split <;> decide
attribute [local irreducible] draws List.range prodF in
/-- The sum of the rounded shares. -/
theorem lifted_law (f : Nat) (x xa : Nat → Int) (G : (Nat → Int) → Rat) :
    (dtLaw f).E (fun d => G fun n => if n < 3840 then lifted f (fun m => x m - xa m) d n else 0) =
      (rowL.rounded f x xa).E fun y => G fun n => y n % 8380417 := by
  have e := rowL.literal_eq row_G f x xa G
  rw [E_map] at e
  refine Eq.trans ?_ e
  let D : Nat → Dist ((Nat → Int) × (Nat → Nat)) := fun n =>
    (draws (rowL.dither f n) 0 (f + 1)).bind fun e => (draws (unifNat 16291530649) 0 f).map fun u => (e, u)
  let g : Nat → (Nat → Int) × (Nat → Nat) → Int := fun n z => lifted f (fun m => x m - xa m) (fun _ => z) n
  have a := Sm2.prodF_map D (fun _ => 0, fun _ => 0) g 3840 G
  refine Eq.trans a.symm (prodF_congr _ (fun n _ Φ => ?_) G)
  simp only [D, E_map, E_bind]
  rfl
theorem E_draws2 {α : Type} (d : Dist α) (a : α) (G : α → α → Rat) :
    (draws d a 2).E (fun e => G (e 0) (e 1)) = d.E fun x => d.E fun y => G x y := by
  show (prodF _ _ [0, 1]).E _ = _
  simp only [prodF, E_bind, E_map, E_pure]
  rfl
/-- The scalar and the bit of one side. -/
def sc (T : Int) (t : KitDraw) (s : Nat) : Nat := ((T + t.kept s) % 16291530649).toNat
def bt (T : Int) (t : KitDraw) (s : Nat) : Bool := decide (liveU (sideU t.u s) ∧ rowL.Admits (sc T t s) (t.r s))
theorem side_law (T : Int) (u e : Nat) (Ψ : Nat → Bool → Rat) :
    (unifNat 16291530649).E (fun r => Ψ ((T + (rawE u e + r)) % 16291530649).toNat
      (decide (liveU u ∧ rowL.Admits ((T + (rawE u e + r)) % 16291530649).toNat r))) =
    (unifNat 16291530649).E fun r => Ψ ((T + (rowL.level u e).getD 0 + r) % 16291530649).toNat
      ((rowL.level u e).isSome && decide (rowL.Admits ((T + (rowL.level u e).getD 0 + r) % 16291530649).toNat r)) := by
  by_cases h : above rowL.F u = 0
  · have l : rowL.level u e = none := if_pos h
    have n : ¬ liveU u := fun c => c h
    simp only [l, n, false_and, decide_false, Option.isSome_none, Bool.false_and, ← Int.add_assoc]
    exact (unif_shiftP (T + rawE u e) fun v _ => Ψ v false).trans (unif_shiftP (T + (0 : Nat)) fun v _ => Ψ v false).symm
  · have l : rowL.level u e = some (134217728 * (above rowL.F u - 1) + e) := if_neg h
    have n : liveU u := h
    have c : rawE u e = ((134217728 * (above rowL.F u - 1) + e : Nat) : Int) := by unfold rawE; omega
    simp only [l, n, true_and, Option.isSome_some, Bool.true_and, Option.getD_some, c, Int.add_assoc]
attribute [local irreducible] draws Row.fine rawE liveU Row.Admits Row.level above
theorem E_kit (Φ : Nat → Nat → Nat → Nat → Nat → Rat) : kitDraw.E (fun t => Φ t.u (t.e 0) (t.e 1) (t.r 0) (t.r 1)) =
    (unifNat 1125899906842624).E fun u => rowL.fine.E fun e => rowL.fine.E fun e' => (unifNat 16291530649).E fun r => (unifNat 16291530649).E fun r' =>
      Φ u e e' r r' := by
  unfold kitDraw
  simp only [E_bind, E_map]
  refine E_congr _ fun u => ?_
  rw [← E_draws2 rowL.fine 0]
  exact E_congr _ fun e => E_draws2 _ 0 (Φ u (e 0) (e 1))
theorem both {d : Dist Nat} {p p' P P' : Nat → Nat} {q q' Q Q' : Nat → Bool}
    (h1 : ∀ Ψ : Nat → Bool → Rat, d.E (fun r => Ψ (p r) (q r)) = d.E fun r => Ψ (p' r) (q' r))
    (h2 : ∀ Ψ : Nat → Bool → Rat, d.E (fun r => Ψ (P r) (Q r)) = d.E fun r => Ψ (P' r) (Q' r)) (H : Nat → Bool → Nat → Bool → Rat) :
    (d.E fun r => d.E fun r' => H (p r) (q r) (P r') (Q r')) = d.E fun r => d.E fun r' => H (p' r) (q' r) (P' r') (Q' r') :=
  (E_congr _ fun r => h2 (H (p r) (q r))).trans (h1 fun a b => d.E fun r' => H a b (P' r') (Q' r'))
/-- A kit gives the law of a trial. -/
theorem trial_law (T T' : Int) (G : (Nat × Nat) × Option Bool → Rat) :
    kitDraw.E (fun t => G ((sc T t 0, sc T' t 1), Row.pick (bt T t 0) (bt T' t 1))) = (rowL.trial T T').E G := by
  have s0 : ∀ u, sideU u 0 = u := fun _ => rfl
  have s1 : ∀ u, sideU u 1 = 1125899906842624 - 1 - u := fun _ => rfl
  simp only [sc, bt, KitDraw.kept, s0, s1]
  refine (E_kit fun u e e' r r' => G ((((T + (rawE u e + r)) % 16291530649).toNat, ((T' + (rawE (1125899906842624 - 1 - u) e' + r')) % 16291530649).toNat),
      Row.pick (decide (liveU u ∧ rowL.Admits ((T + (rawE u e + r)) % 16291530649).toNat r))
        (decide (liveU (1125899906842624 - 1 - u) ∧ rowL.Admits ((T' + (rawE (1125899906842624 - 1 - u) e' + r')) % 16291530649).toNat r')))).trans ?_
  unfold Row.trial Row.noiseLaw
  simp only [E_bind, E_map]
  refine E_congr _ fun u => E_congr _ fun e => E_congr _ fun e' => ?_
  exact both (side_law T u e) (side_law T' _ e') fun a b c d => G ((a, c), Row.pick b d)
theorem val_cast (z : Int) : ((z : FP)).val = (z % 16291530649).toNat := by
  have : ((Zp.val (z : FP) : Nat) : Int) = z % 16291530649 := Sig.ZP.val_intCast (p := P) z
  omega
theorem cast_sc (z : Int) : (nat (z % 16291530649).toNat : FP) = (z : FP) := by
  apply Zp.ext
  rw [val_cast]
  show (z % 16291530649).toNat % 16291530649 = _
  omega
end E2E.LF
