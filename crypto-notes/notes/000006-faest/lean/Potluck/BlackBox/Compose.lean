import Potluck.Spec.BlackBoxThreshold
import Potluck.BlackBox.Main
import Potluck.BlackBox.PredMain
import Potluck.Compose
import Potluck.Checks.Textbook
/-! Composition with any reduction that holds for every fixed hash function. -/
namespace Faest
namespace BlackBox
open Prog hiding pure bind
variable {C : Ctx} {α β : Type} {m : Nat}

theorem mean_probMixed (H₀ : Hash m) (p) : Mean (fun H => probWith (merge H₀ H) p) (probMixed H₀ p) := by
  simp only [probWith_eq_val, probMixed_eq]; exact mean_mixed ..

theorem collision_mixed (H : Hash C.P.M) {B : Prog C.O (Bits × Bits)} {n} (hB : B.AtMost (fun x : Query => x.tag = .H20) n) :
    probMixed H (C.collisionGame B) ≤ epsDigest C (n + 2) := by
  have e : mixed H (C.collisionGame B) = C.collisionGame (mixed H B) := lift_bind ..
  rw [probMixed, e]
  refine Compose.collision_le C (hB.lift fun q => ?_)
  split
  · exact atMost_ask (S := C.O) (p := fun x : Query => x.tag = .H20) q
  · trivial

theorem composed (s T b) (hT : (faest s T b).TablesOK) (hW : (faest s T b).WtreeInjective) {p B F q qs qp n} {ε η : Rat} {strong}
    (h : ∀ H, probWith H p ≤ probWith H ((faest s T b).preGame strong B) + probWith H ((faest s T b).collisionGame F) + ε)
    (hB : (faest s T b).PreBounded B q qs qp) (hF : F.AtMost (fun x : Query => x.tag = .H20) n)
    (H det N) [NeZero N] (hN : qs + qp ≤ N) (hη : 0 ≤ η) :
    probMixed H p ≤ bound (faest s T b) H N strong det B q η + epsDigest (faest s T b) (n + 2) + ε := by
  refine Rat.le_trans ((mean_probMixed H p).le (((mean_probMixed H _).add (mean_probMixed H _)).add (.const ε)) fun _ => h _) ?_
  refine Rat.add_le_add_right.2 (Rat.le_trans (Rat.add_le_add_left.2 (collision_mixed H hF)) (Rat.add_le_add_right.2 ?_))
  exact Rat.le_trans (preToOrdinary s T b strong det hT H B q qs qp hB N hN) (Rat.add_le_add_right.2 (Rat.add_le_add_left.2
    (unpredictable s T b hT hW H N _ _ (preToOrdinaryResources _ strong B q qs qp hB N hN).1 η hη)))

private theorem shift {a x r e : Rat} : a ≤ x + (a - r) + e ↔ r ≤ x + e := by grind

theorem static_of (h₁ : Static.Unforgeable) (h₂ : Static.Resources) : StaticFromOrdinary := by
  intro s T b n t f rec hn G E hE hS A q hA hT hW H F strong det N _ η hN hη
  have r := h₂ s T b n t f rec hn E hE hS A q hA
  exact shift.2 (composed s T b hT hW (fun H => shift.1 (h₁ s T b n t f rec hn E hE hS A q hA H F strong)) r.1 r.2.1 H det N hN hη)

theorem askRandom_cma (det k pk s) : (askRandom C).simulate (Checks.cmaOracles C det k pk) (Checks.encAll s) =
    (signRandom C det k pk).bind fun x => .pure (x, Checks.encAll (x :: s)) := by
  have e (σ : Option (Signature C.P)) : (σ.map Signature.toBits).map (Signature.read C.P) = σ := by
    cases σ <;> simp [Signature.read_toBits]
  simp only [askRandom, signRandom, bind_eq, pure_eq, simulate_bind, simulate_bits, simulate_pure, bind_assoc', pure_bind']
  congr 1; funext m
  rw [simulate_ask (S := C.WSig)]
  simp only [Checks.cmaOracles, bind_eq, pure_eq, bind_assoc', pure_bind', e, Checks.encAll, List.map_cons]

theorem asCma_signs {N} (B : RmaForger C N) (pk) : (asCma C B pk).AtMost Ctx.WQ.isSign N := by
  have a : (askRandom C).AtMost Ctx.WQ.isSign 1 := fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩
  have := (atMost_vec a N).bind fun v =>
    atMost_lift_zero (S := C.O) (fun x => atMost_ask (S := C.WSig) (p := Ctx.WQ.isSign) (.ro x)) (B pk v)
  rw [Nat.mul_one] at this; exact this

end BlackBox
open BlackBox Prog

theorem randomIsChosen : RandomIsChosen := fun C strong det N B => by
  refine ⟨?_, asCma_signs B⟩
  have e k pk n : (vec (askRandom C) n).simulate (Checks.cmaOracles C det k pk) [] =
      (vec (signRandom C det k pk) n).bind fun v => .pure (v, Checks.encAll v.toList.reverse) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [vec, simulate_bind, ih, bind_assoc', pure_bind', askRandom_cma, simulate_pure, Vector.toList_push,
        List.reverse_concat]
  have r (s : C.Signed) : C.isFresh strong s.reverse = C.isFresh strong s := by
    funext _ _; simp only [Ctx.isFresh, List.any_reverse]
  have l k pk s (p : Prog C.O (Bits × Bits)) := Checks.simulate_lift_fwd (S := C.WSig)
    (g := fun q => ask (S := C.WSig) (.ro q)) (h := Checks.cmaOracles C det k pk) (s := s) (fun _ => rfl) p
  simp only [rmaGame, Checks.cmaGame, asCma, bind_eq, pure_eq, simulate_bind, e, l, bind_assoc', pure_bind', ← Checks.isFresh_eq, r]

end Faest
