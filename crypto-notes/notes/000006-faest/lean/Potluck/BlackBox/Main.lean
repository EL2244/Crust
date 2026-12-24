import Potluck.BlackBox.Move
import Faest.Proof.CSMain
import Faest.Proof.Padm
/-! The theorems of `Potluck/Spec/BlackBox.lean`. -/
namespace Faest
namespace BlackBox
open Prog hiding pure bind
open Ctx (tg hasTag)
variable {C : Ctx} {α : Type} {N : Nat} {t : Tag}

theorem half_pow {a b : Nat} {δ : Rat} (h : a ≤ b) (hδ : δ ≤ (1 / 2) ^ b) : ((2 ^ a : Nat) : Rat) * δ ≤ 1 := by
  have e (b : Nat) : ((2 ^ b : Nat) : Rat) * (1 / 2) ^ b = 1 := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ]; generalize ((2 ^ b : Nat) : Rat) = x at ih; generalize (1 / 2 : Rat) ^ b = y at ih; clear hδ; grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hδ Rat.natCast_nonneg) (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.pow_le_pow_right (by decide) h))
      (Rat.pow_nonneg (by decide +kernel))) (by rw [e]; exact Rat.le_refl))

theorem rare (s T b) (hT : (faest s T b).TablesOK) :
    (2 ^ (14 * (faest s T b).P.lam + 64) : Nat) * (1 - (faest s T b).padm) ^ 2 ^ 32 ≤ 1 :=
  half_pow (by have := (faest_OK s T b hT).params.lam_le; omega) (padm_pow_le s T b)

theorem fixed_none (ht : isRandom t = true) {p : Prog C.O α} (h : Single.Detach.Det Fixed p) : AtMost (S := C.O) (hasTag t) p 0 :=
  det_none h fun q (e : _ = _) => decide_eq_false fun e' => by rw [e', ht] at e; cases e

theorem count_grind (ch2 a mu fuel ctr) : AtMost (S := C.O) (hasTag t) (C.grind' ch2 a mu fuel ctr) (fuel * tg .H23 t) := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ fuel ih =>
    rw [Ctx.grind', Nat.succ_mul, Nat.add_comm (fuel * _)]
    refine (Ctx.atMost_hash ..).bind fun _ => ?_
    split
    · trivial
    · exact ih _

theorem count_sign (ht : isRandom t = true) (k pk msg rho) :
    AtMost (S := C.O) (hasTag t) (C.sign' k pk msg rho) (tg .H20 t + (tg .H3 t + (tg .H7 t + (0 + 2 ^ 32 * tg .H23 t)))) := by
  simp only [Ctx.sign', finish_eq, Ctx.challenge, Ctx.digest, bind_eq]
  generalize 2 ^ 32 = fuel
  exact (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_hash ..).bind fun _ => (Ctx.atMost_hash ..).bind fun _ =>
    (fixed_none ht (fixed_preSign ..)).bind fun _ => (count_grind ..).map _

theorem count_parse (ht : isRandom t = true) (pk msg σ) : AtMost (S := C.O) (hasTag t) (parse C pk msg σ) (tg .H20 t + 0) := by
  simp only [parse, Ctx.digest, bind_eq, pure_eq]
  exact (Ctx.atMost_hash ..).bind fun _ => (fixed_none ht (fixed_rebuild ..)).map _

theorem count_each {S : Sig} {b} {f : Fin N → Prog S α} {c} (h : ∀ j, AtMost b (f j) c) : AtMost b (each N f) (N * c) := by
  induction N with
  | zero => trivial
  | succ n ih => rw [Nat.succ_mul]; exact (ih fun _ => h _).bind fun _ => (h _).map _

theorem count_conclude (ht : isRandom t = true) (pk msgs T o) (l : Log C N) :
    AtMost (S := C.O) (hasTag t) (conclude C pk msgs T o l) (tg .H20 t + (tg .H3 t + (tg .H7 t + (0 + 2 ^ 32 * tg .H23 t)))) := by
  unfold conclude; split
  · exact (count_sign ht ..).map _
  · exact ((count_parse ht ..).map _).mono (Nat.add_le_add_left (Nat.zero_le _) _)

end BlackBox
open BlackBox Prog

theorem preToOrdinary : PreToOrdinary := fun s T b strong det hT H _ _ _ _ hA _ _ hN =>
  move_abstract (faest_OK s T b hT) (rare s T b hT) hA hN H strong det

theorem preToOrdinaryResources : PreToOrdinaryResources := by
  intro C strong A q qs qp hA N _ hN
  refine ⟨fun k pk pubs => ?_, fun pk signed t ht => ?_⟩
  · have z {α : Type} (p : Prog C.O α) : AtMost (S := PredSig C N) PredQ.isGuess (p.lift (S := C.O) (askRO C)) 0 :=
      atMost_lift_zero (S := C.O) (fun x => atMost_ask (S := PredSig C N) (.ro x)) p
    have g a : AtMost (S := PredSig C N) PredQ.isGuess (askGuess C a) 1 := atMost_ask (S := PredSig C N) (.guess a)
    simp only [predictor, bind_eq, pure_eq]
    refine ((pool_atMost (S := PredSig C N) (c := 0 + (0 + (1 + 0))) _ (fun _ x => ?_) (fun j mu => ?_) (play_random hA hN strong pk .H23 rfl)
      (Single.play_fin hA strong pk) _).map _).mono (by simp; omega)
    · unfold guessingRO; split
      · exact (g _).bind (m := 0) fun _ => atMost_ask (S := PredSig C N) (.ro x)
      · exact atMost_ask (S := PredSig C N) (.ro x)
    · simp only [revealingFin, bind_eq, pure_eq]
      exact AtMost.bind (n := 0) (atMost_ask (S := PredSig C N) (.reveal j)) fun _ => (z _).bind fun _ => (g _).bind fun _ => (z _).map _
  · simp only [forger, bind_eq]
    refine ((count_each fun _ => count_parse ht ..).bind fun T => (pool_atMost (S := C.O) (c := 0) _ (fun l x => ?_)
      (fun _ _ => atMost_pure _ _) (play_random hA hN strong pk t ht) (Single.play_fin hA strong pk) _).bind
      fun _ => count_conclude ht ..).mono ?_
    · exact (atMost_ask (S := C.O) _).mono (by simp [(redirect_same l x).1])
    · cases t <;> simp [isRandom, Ctx.tg] at ht ⊢ <;> omega

theorem boxIsOracleFree : BoxIsOracleFree := fun _ H _ _ _ _ => ⟨_, mixed_fixed H (fixed_preSign ..)⟩

end Faest
