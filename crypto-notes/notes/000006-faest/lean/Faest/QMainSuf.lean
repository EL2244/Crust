import Faest.QMain
import Faest.QProof.SufColl
import Faest.QProof.SufFS
import Faest.QProof.SufSpr
import Faest.QProof.SufAmb
import Faest.QProof.SufMiscQ
import Faest.QProof.SufRes
namespace Faest
open Prog Ctx
variable {C : Ctx} {q : Tag → Nat} {qs d : Nat} {rt : Rat → Rat}

theorem qEpsFSSuf_nn : 0 ≤ C.qEpsFSSuf rt q qs :=
  Rat.add_nonneg (Rat.add_nonneg (qdiv_nn Rat.natCast_nonneg _) (qdiv_nn Rat.natCast_nonneg _)) (pow_two_nonneg _)

theorem omegaSuf_bound (hC : C.OK) {F : C.QFam d (Bits × Bits)} (hF : ∀ sel pk, C.QBnd (F sel pk) q qs)
    (hrt : IsRoot rt) {mode} (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128)
    {η g : Rat} (h0 : 0 ≤ η) (hρ : (1 + η) * C.qRho < 1) (hg : C.Unguessable g) :
    0 < C.qOmegaSuf rt q qs mode η g F ∧
    (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (C.finSuf pk))) ≤
      C.qOmegaSuf rt q qs mode η g F ^ 2 := by
  refine omega_bound hC hF hrt hm h0 hρ hg ?_
  have fs0 : 0 ≤ C.qEpsFSSuf rt q qs := qEpsFSSuf_nn
  have a : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finSuf ⟨x, y⟩))) ≤
      avg (fun x => avg fun y => C.qEpsFSSuf rt q qs +
        probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finSpr ⟨x, y⟩)) +
        probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finAmb C.finSuf ⟨x, y⟩))) := by
    refine avg_mono fun x => avg_mono fun y => ?_
    by_cases h : ∀ k, C.validKey ⟨x, y⟩ k = false
    · rw [ind_true h, Rat.one_mul]; exact suf_fs hC (hF _ _) hrt h
    · rw [ind_false h, Rat.zero_mul]
      exact Rat.add_nonneg (Rat.add_nonneg fs0 (hk_nonneg _)) (hk_nonneg _)
  simp only [avg_add, avg_const] at a
  have s := suf_spr (F := F) hC
  have b : avg (fun x => avg fun y =>
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finAmb C.finSuf ⟨x, y⟩))) ≤
      if C.P.em then C.advQInj (C.qInjAdv F C.finSuf) else C.qEpsAmb rt q qs := by
    cases hem : C.P.em
    · exact avg_le fun x => avg_le fun y => suf_amb hC hem (hF _ _) hrt _
    · exact hop_amb_em hC hem
  grind

theorem qSufCma : QSufCma := fun s T b hT A q qs hA mode hm η g h0 h8 hg rt hrt qrep hq => by
  have hC := faest_OK s T b hT
  have hρ := qRho_lt s T b h0 h8
  generalize faest s T b = C at *
  have w := omegaSuf_bound hC (qbnd_famRand hA) hrt hm h0 hρ hg
  have f := omegaFind_bound hC (qbnd_famPick hA (q .H3)) hrt hm h0 hρ hg fun pk => find_zero_pick _
  have t := EK_tri (C := C) (e := C.qEpsColl rt q qs)
    (f := fun k pk => probQROM (C.qSufWith (bits _) A k pk)) fun k pk =>
      ⟨_, suf_coll hC hA hrt (bits _) (fun _ => trivial) k pk,
        hop_h3 hC (hA.bnd pk) hrt (hq pk) noH3_finSuf setFin_finSuf k pk⟩
  have e : C.advQSUF A = EK C fun k pk => probQROM (C.qSufWith (bits _) A k pk) := hk_keyGen _
  have z := zeta_nn hrt (q .H3) (Rat.natCast_nonneg (a := qrep)) C.P.lam
  have r1 := t.finish (y := 1) (EK_nn _) w.1 w.2 z (by decide)
    (Rat.le_trans (expect_le _ fun _ => (qProbRange _ _ _).2) (by decide +kernel))
  have r2 := t.finish (EK_nn _) w.1 w.2 z (Rat.le_of_lt f.1) f.2
  rw [Rat.mul_one] at r1
  intro ζ ω
  rw [e]
  exact ⟨by show _ ≤ _ + (_ + _) ^ 2; grind, by show _ ≤ _ + (_ + _) ^ 2; grind⟩

theorem qSufCmaDet : QSufCmaDet := fun s T b hT A q qs hA mode hm η g h0 h8 hg rt hrt ρ => by
  have hC := faest_OK s T b hT
  have hρ := qRho_lt s T b h0 h8
  generalize faest s T b = C at *
  have w := omegaSuf_bound hC (qbnd_famPunct hA) hrt hm h0 hρ hg
  have f := omegaFind_bound hC (qbnd_famFind hA) hrt hm h0 hρ hg fun pk => find_zero_punct
  have t := EK_tri (C := C) (e := C.qEpsColl rt q qs)
    (f := fun k pk => probQROM (C.qSufWith (.pure ρ) A k pk)) fun k pk =>
      ⟨_, suf_coll hC hA hrt (.pure ρ) trivial k pk,
        hop_h3_det hC (hA.bnd pk) hrt noH3_finSuf setFin_finSuf ρ k pk ([], [])⟩
  have e : C.advQSUFDet ρ A = EK C fun k pk => probQROM (C.qSufWith (.pure ρ) A k pk) := hk_keyGen _
  have r := t.finish (EK_nn _) w.1 w.2 (rt_pos hrt Rat.natCast_nonneg) (Rat.le_of_lt f.1) f.2
  rw [e]; grind

theorem qSufCmaSecret : QSufCmaSecret := fun s T b hT A q qs hA mode hm η g h0 h8 hg rt hrt => by
  have hC := faest_OK s T b hT
  have hρ := qRho_lt s T b h0 h8
  generalize faest s T b = C at *
  have w := omegaSuf_bound hC (qbnd_famFixed hA) hrt hm h0 hρ hg
  have t := EK_tri (C := C) (e := C.qEpsColl rt q qs) (h := fun _ _ => 1)
    (f := fun k pk => avg fun ρ : C.Key => probQROM (C.qSufWith (.pure ρ) A k pk)) fun k pk =>
      ⟨_, by
        have h1 := avg_mono fun ρ : C.Key => suf_coll hC hA hrt (.pure ρ) trivial k pk
        rwa [avg_add, avg_const] at h1,
        hop_h3_secret hC (hA.bnd pk) hrt noH3_finSuf setFin_finSuf k pk⟩
  have e : C.advQSUFSecret A =
      EK C fun k pk => avg fun ρ : C.Key => probQROM (C.qSufWith (.pure ρ) A k pk) := by
    unfold advQSUFSecret
    rw [hk_keyGen]
    exact congrArg _ (funext fun kp => hk_bits _ _)
  have r := t.finish (y := 1) (EK_nn _) w.1 w.2 (zeta_nn hrt _ (by decide) _) (by decide)
    (Rat.le_trans (expect_le _ fun _ => Rat.le_refl) (by decide +kernel))
  show C.advQSUFSecret A ≤ _ + (_ + _) ^ 2
  rw [e]; grind

end Faest
