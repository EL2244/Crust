import Faest.Spec.QStatement
import Faest.Main
import Faest.QProof.Assemble
import Faest.QProof.HopColl
import Faest.QProof.HopH3
import Faest.QProof.HopFS
import Faest.QProof.HopAmb
import Faest.QProof.HopFind
import Faest.QProof.Range
import Faest.QProof.QRes
import Faest.QProof.QSanityExt
import Faest.QProof.QSanityNum
import Faest.QProof.QSanityDeutsch
import Faest.QProof.QSanityTotal
namespace Faest
open Prog Ctx
variable {C : Ctx} {q : Tag → Nat} {qs d : Nat} {rt : Rat → Rat}

theorem omegaEuf_bound (hC : C.OK) {F : C.QFam d (Bits × Bits)} (hF : ∀ sel pk, C.QBnd (F sel pk) q qs)
    (hrt : IsRoot rt) {mode} (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128)
    {η g : Rat} (h0 : 0 ≤ η) (hρ : (1 + η) * C.qRho < 1) (hg : C.Unguessable g) :
    0 < C.qOmegaEuf rt q qs mode η g F ∧
    (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (C.finEuf pk))) ≤
      C.qOmegaEuf rt q qs mode η g F ^ 2 := by
  refine omega_bound hC hF hrt hm h0 hρ hg ?_
  have fs0 : 0 ≤ C.qEpsFS rt q qs := pow_two_nonneg _
  have a : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finEuf ⟨x, y⟩))) ≤
      avg (fun x => avg fun y => C.qEpsFS rt q qs +
        probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finAmb C.finEuf ⟨x, y⟩))) := by
    refine avg_mono fun x => avg_mono fun y => ?_
    by_cases h : ∀ k, C.validKey ⟨x, y⟩ k = false
    · rw [ind_true h, Rat.one_mul]; exact hop_fs hC (hF _ _) hrt h
    · rw [ind_false h, Rat.zero_mul]; exact Rat.add_nonneg fs0 (hk_nonneg _)
  simp only [avg_add, avg_const] at a
  refine Rat.le_trans a (Rat.add_le_add_left.2 ?_)
  cases hem : C.P.em
  · exact avg_le fun x => avg_le fun y => hop_amb hC hem (hF _ _) hrt _
  · exact hop_amb_em hC hem

theorem omegaFind_bound (hC : C.OK) {F : C.QFam d Bool} (hF : ∀ sel pk, C.QBnd (F sel pk) q qs)
    (hrt : IsRoot rt) {mode} (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128)
    {η g : Rat} (h0 : 0 ≤ η) (hρ : (1 + η) * C.qRho < 1) (hg : C.Unguessable g)
    (hz : ∀ pk, probQROM (C.G6 pk (F (fun _ => false) pk) (C.finBit pk)) = 0) :
    0 < C.qOmega rt q qs mode η g F C.finBit 0 ∧
    (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (C.finBit pk))) ≤
      C.qOmega rt q qs mode η g F C.finBit 0 ^ 2 :=
  omega_bound hC hF hrt hm h0 hρ hg (avg_le fun x => avg_le fun y => by rw [hz, Rat.mul_zero]; exact Rat.le_refl)

theorem zeta_nn (hrt : IsRoot rt) (n : Nat) {x : Rat} (hx : 0 ≤ x) (l : Nat) : 0 ≤ 2 * (n : Rat) * rt (x / 2 ^ l) :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (rt_pos hrt (qdiv_nn hx _))

theorem qEufCma : QEufCma := fun s T b hT A q qs hA mode hm η g h0 h8 hg rt hrt qrep hq => by
  have hC := faest_OK s T b hT
  have hρ := qRho_lt s T b h0 h8
  generalize faest s T b = C at *
  have w := omegaEuf_bound hC (qbnd_famRand hA) hrt hm h0 hρ hg
  have f := omegaFind_bound hC (qbnd_famPick hA (q .H3)) hrt hm h0 hρ hg fun pk => find_zero_pick _
  have t := EK_tri (C := C) (e := C.qEpsColl rt q qs)
    (f := fun k pk => probQROM (C.qEufWith (bits _) A k pk)) fun k pk =>
      ⟨_, hop_coll hC hA hrt (bits _) (fun _ => trivial) k pk,
        hop_h3 hC (hA.bnd pk) hrt (hq pk) (noH3_finEuf pk) (setFin_finEuf pk) k pk⟩
  have e : C.advQEUF A = EK C fun k pk => probQROM (C.qEufWith (bits _) A k pk) := hk_keyGen _
  have z := zeta_nn hrt (q .H3) (Rat.natCast_nonneg (a := qrep)) C.P.lam
  have r1 := t.finish (y := 1) (EK_nn _) w.1 w.2 z (by decide)
    (Rat.le_trans (expect_le _ fun _ => (qProbRange _ _ _).2) (by decide +kernel))
  have r2 := t.finish (EK_nn _) w.1 w.2 z (Rat.le_of_lt f.1) f.2
  rw [Rat.mul_one] at r1
  intro ζ ω
  rw [e]
  exact ⟨by show _ ≤ _ + (_ + _) ^ 2; grind, by show _ ≤ _ + (_ + _) ^ 2; grind⟩

theorem qEufCmaDet : QEufCmaDet := fun s T b hT A q qs hA mode hm η g h0 h8 hg rt hrt ρ => by
  have hC := faest_OK s T b hT
  have hρ := qRho_lt s T b h0 h8
  generalize faest s T b = C at *
  have w := omegaEuf_bound hC (qbnd_famPunct hA) hrt hm h0 hρ hg
  have f := omegaFind_bound hC (qbnd_famFind hA) hrt hm h0 hρ hg fun pk => find_zero_punct
  have t := EK_tri (C := C) (e := C.qEpsColl rt q qs)
    (f := fun k pk => probQROM (C.qEufWith (.pure ρ) A k pk)) fun k pk =>
      ⟨_, hop_coll hC hA hrt (.pure ρ) trivial k pk,
        hop_h3_det hC (hA.bnd pk) hrt (noH3_finEuf pk) (setFin_finEuf pk) ρ k pk ([], [])⟩
  have e : C.advQEUFDet ρ A = EK C fun k pk => probQROM (C.qEufWith (.pure ρ) A k pk) := hk_keyGen _
  have r := t.finish (EK_nn _) w.1 w.2 (rt_pos hrt Rat.natCast_nonneg) (Rat.le_of_lt f.1) f.2
  show _ ≤ _
  rw [e]; grind

theorem qEufCmaSecret : QEufCmaSecret := fun s T b hT A q qs hA mode hm η g h0 h8 hg rt hrt => by
  have hC := faest_OK s T b hT
  have hρ := qRho_lt s T b h0 h8
  generalize faest s T b = C at *
  have w := omegaEuf_bound hC (qbnd_famFixed hA) hrt hm h0 hρ hg
  have t := EK_tri (C := C) (e := C.qEpsColl rt q qs) (h := fun _ _ => 1)
    (f := fun k pk => avg fun ρ : C.Key => probQROM (C.qEufWith (.pure ρ) A k pk)) fun k pk =>
      ⟨_, by
        have h1 := avg_mono fun ρ : C.Key => hop_coll hC hA hrt (.pure ρ) trivial k pk
        rwa [avg_add, avg_const] at h1,
        hop_h3_secret hC (hA.bnd pk) hrt (noH3_finEuf pk) (setFin_finEuf pk) k pk⟩
  have e : C.advQEUFSecret A =
      EK C fun k pk => avg fun ρ : C.Key => probQROM (C.qEufWith (.pure ρ) A k pk) := by
    unfold advQEUFSecret
    rw [hk_keyGen]
    exact congrArg _ (funext fun kp => hk_bits _ _)
  have r := t.finish (y := 1) (EK_nn _) w.1 w.2 (zeta_nn hrt _ (by decide) _) (by decide)
    (Rat.le_trans (expect_le _ fun _ => Rat.le_refl) (by decide +kernel))
  show _ ≤ _
  rw [e]; grind

end Faest
