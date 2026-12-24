import Faest.Spec.QIdealCipher
import Faest.QProof.IcmInj
import Faest.QProof.IcmInjCube
import Faest.QProof.IcmSpr
import Faest.QProof.IcmForgeBase
/-! A second preimage gives a value with two keys. -/
namespace Faest.QI.Spr
open Prog hiding pure bind
open Ideal Ideal.Spr Ideal.Inj Ctx SimBad Forge Ideal.Forge
variable {C : Ctx} {H : Fn C.P.M} {d : Nat}

def window (C : Ctx) (k : C.Key) (X : Block) : C.Adv C.O (List Block) :=
  mapList (fun j => ask (S := C.O.cipher C.P.lam 128) (.inr ⟨true, k, ivAdd X 0 j⟩)) (List.range (nb C))

def base (H : Fn C.P.M) (o : Out C) : Block := ivAdd ((h4 H (o.1.ivpre, o.1.mu)).setWidth 128) o.2.1.2 0

/-- Answer `new`, then compute the value under the output key. -/
def toInj (H : Fn C.P.M) (B : C.QAdv C.SprSig d (Out C)) : C.QAdv C.O d Pairs :=
  (B.simulate (extQ fun q s => up (C.sprOracles q s)) (fun _ _ => none) []).bind fun r =>
    .ofProg (upQ ((window C r.1.2.2 (base H r.1)).bind fun ys => .pure [(base H r.1, ys)]))

theorem given_window (E : C.Ciph) (k X) :
    (window C k X).given E = .pure ((List.range (nb C)).map fun j => E.enc k (ivAdd X 0 j)) := by
  unfold window
  induction List.range (nb C) with
  | nil => rfl
  | cons j l ih => simp only [mapList, Ideal.given_bind, ih]; rfl

theorem calls_window (k X) : (window C k X).Calls (nb C) := by
  have (l : List Nat) : Prog.Calls (mapList (fun j => ask (S := C.O.cipher C.P.lam 128) (.inr ⟨true, k, ivAdd X 0 j⟩)) l)
      l.length := by
    induction l with
    | nil => trivial
    | cons j l ih => exact ⟨by simp, fun r => AtMost.map ih _⟩
  have := this (List.range (nb C))
  rwa [List.length_range] at this

theorem toInj_calls {B : C.QAdv C.SprSig d (Out C)} {p c} (hB : B.Calls p c) : QProg.Calls (toInj H B) p (c + nb C) :=
  calls_bind (p' := 0) (calls_extQ (a := 0) (P := fun _ => false) (fun _ _ => calls_up _) (asks_false B) hB _ _)
    fun _ => calls_upQ ((calls_window _ _).map _)

theorem spr_of_val (hb : nb C ≤ 4) (hm : 2 * C.P.lam = 128 * nb C) (B : C.QAdv C.SprSig d (Out C)) {a : Rat}
    (h : ∀ H, injVal hb 1 H (toInj H B) id ≤ a) : C.qsprIdeal B.given ≤ a := by
  obtain ⟨N, e⟩ := adv_eq B.given
  obtain ⟨L, -, hL⟩ := exists_covers N
  rw [e L hL]
  refine Es_le fun H => Rat.le_trans (expect_mono _ fun E => ?_) (h H)
  rw [← run_given H E (toInj H B) (qinit d) fun l χ => ind (Wins hb 1 E (id l)) * qnorm χ, toInj, QI.given_bind, given_extQ, runK_bind]
  simp only [given_up, given_upQ, Ideal.given_bind, given_window]
  refine runK_mono H _ (fun r χ => Rat.mul_le_mul_of_nonneg_right (ind_mono fun w => ?_) (qnorm_nonneg χ)) _
  have w := w.2.2
  simp only [secondPreimage, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at w
  refine ⟨Nat.le_refl _, _, List.mem_singleton.2 rfl, _, _, w.1.2, ?_, ?_⟩
  · simp only [gE, Inj.val, counter, List.map_map]; rfl
  · show gE hb E _ (base H r.1) = _
    rw [gE, base, val_of_prg E hm, ← w.2, ← val_of_prg (hb := hb) E hm]
    simp only [Inj.val, counter, List.map_map]; rfl

end Faest.QI.Spr

namespace Faest
open QI

theorem qIdealSPRInj : QIdealSPRInj := by
  intro s T sk d B p c η hη hB
  have hb : Ctx.nblk (2 * s.params.lam) ≤ 4 := by clear B hB T; cases s <;> decide
  have h2 : 2 ≤ Ctx.nblk (2 * s.params.lam) := by clear hb B hB T; cases s <;> decide
  have hm : 2 * s.params.lam = 128 * Ctx.nblk (2 * s.params.lam) := by clear h2 hb B hB T; cases s <;> decide
  refine ⟨Spr.spr_of_val hb hm B fun H => ?_, Spr.spr_of_val hb hm B fun H => ?_⟩
  · have := Cube.cube_le (H := H) hb h2 hm 1 (Spr.toInj_calls (H := H) hB) id hη
    simp only [Rat.natCast_add, Rat.natCast_ofNat, Rat.mul_one, ← Rat.add_assoc (p : Rat)] at this
    exact this
  · have := injVal_le hb h2 hm 1 H (Spr.toInj_calls (H := H) hB) id hη
    simp only [Rat.natCast_add, Rat.natCast_ofNat, Rat.mul_one] at this
    exact this

end Faest
