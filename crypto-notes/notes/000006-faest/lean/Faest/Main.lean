import Faest.Spec.Statement
import Faest.Proof.CSMain
import Faest.Proof.Padm
import Faest.Proof.Capped
import Faest.Proof.CappedSuf
import Faest.Proof.Wire
import Faest.Proof.Efficiency
import Faest.Proof.TreeMu
import Faest.Proof.Euf
import Faest.Proof.SufEff
import Faest.Proof.Correct
import Faest.Components
import Faest.Proof.Resources
import Faest.Proof.SanityAdm
import Faest.Proof.SanityWire
import Faest.Proof.SanityProb
import Faest.Proof.NoCounter
namespace Faest
open Prog Ctx

theorem eufCma : EufCma := fun s T b det hT A _ _ hA _ hη =>
  Rat.le_trans (advEUFWire_le det A) (euf_capped (faest_OK s T b hT) (adapt_bounded det hA) hη)

theorem eufCmaMU : EufCmaMU := fun s T b det hT A _ _ hA _ hη =>
  Rat.le_trans (advEUFWire_le det A) (euf_from_mu_capped (faest_OK s T b hT) (adapt_bounded det hA) hη)

theorem eufCmaPRP : EufCmaPRP := fun s T b det hT A _ _ hA _ hη hq =>
  Rat.le_trans (advEUFWire_le det A)
    (euf_from_prp_capped (faest_OK s T b hT) (adapt_bounded det hA) hη hq)

theorem eufCmaAES : EufCmaAES := fun s T b det hT A _ _ hA _ hη hs hq _ hη' =>
  Rat.le_trans (advEUFWire_le det A)
    (euf_from_aes_prp s hs T b (faest_OK s T b hT) (adapt_bounded det hA) hη hη' hq)

theorem sufCma : SufCma := fun s T b det hT A _ _ hA _ hη =>
  Rat.le_trans (advSUFWire_le det A) (suf_capped (faest_OK s T b hT) (adapt_bounded det hA) hη)

theorem sufCmaMU : SufCmaMU := fun s T b det hT A _ _ hA _ hη =>
  Rat.le_trans (advSUFWire_le det A) (suf_from_mu_capped (faest_OK s T b hT) (adapt_bounded det hA) hη)

theorem chosenRho : ChosenRho := fun s T b hT _ _ _ hA _ hη =>
  ⟨euf_capped (faest_OK s T b hT) hA hη, suf_capped (faest_OK s T b hT) hA hη⟩

theorem adaptBounded : AdaptBounded := fun _ _ _ det _ _ _ _ hA _ _ => adapt_bounded det hA

theorem resources : Resources := fun s T b hT A _ _ hA _ _ => by
  have hP := (faest_OK s T b hT).params
  have h0 := admissible_zero s T b
  refine ⟨fun B hB => ?_, fun pk => ⟨testedCapped_QB hA pk, (testedCapped_length hA pk).always,
      sufTestedCapped_ro hA pk, (sufTestedCapped_length hA pk).always⟩,
    fun t => ⟨injAdv_QB hA t, sufInjAdv_QB hA t⟩, sprAdv_new hA, sprAdv_ro hA,
    owPrp1_count _ _ _, owPrp2_count _ _ _⟩
  rcases List.mem_cons.1 hB with rfl | hB
  · exact ⟨treeAdv_trees hA, treeAdv_narrow hP h0 A, treeAdv_ro hA,
      hybrids_of hP (treeAdv_trees hA) (treeAdv_ro hA)⟩
  · obtain rfl := List.mem_singleton.1 hB
    exact ⟨sufTreeAdv_tree hA, sufTreeAdv_narrow hP h0 A, sufTreeAdv_ro hA,
      hybrids_of hP (sufTreeAdv_tree hA) (sufTreeAdv_ro hA)⟩

theorem correct_abstract {C : Ctx} (hC : C.OK) (msg : Bits) (rho : C.Key) :
    probROM (C.keyGen.bind fun kp => (C.sign kp.1 kp.2 msg rho).bind fun
      | none => .pure true
      | some σ => C.verifyBits kp.2 msg σ.toBits) = 1 := by
  rw [probROM_eq, wp_keyGen_bind, expect_congr_on (g := fun _ => 1) keyGen_valid, expect_const]
  intro kp hk
  rw [wp_bind, wp_congr_on (g := fun _ => 1) (sign_then_verify hC hk msg rho []), wp_const]
  rintro ⟨o, c⟩ hr
  match o, hr with
  | none, _ => exact ind_true rfl
  | some σ, hr =>
    show wp (C.verifyBits kp.2 msg σ.toBits) c _ = 1
    rw [verifyBits, Signature.parse_toBits]
    show wp (C.verify kp.2 msg σ) c _ = 1
    rw [wp_of_evalIn (hr σ rfl)]
    exact ind_true rfl

theorem correctness' : Correctness := fun s T b hT msg rho =>
  correct_abstract (faest_OK s T b hT) msg rho

theorem Ctx.pAdm_eq (C : Ctx) : C.pAdm = C.padm := by
  unfold Ctx.pAdm Ctx.padm
  rw [prob_eq, expect_bind, expect_bits]; rfl

theorem signFails : SignFails := fun s T b => ⟨by rw [pAdm_eq]; exact padm_ge s T b,
  by rw [pAdm_eq]; exact padm_pow_le s T b, fun k pk msg rho => by
  rw [pAdm_eq, ← sign_none k pk msg rho, probROM_eq, wp_bind]
  congr 1; funext r
  exact ind_congr Option.isNone_iff_eq_none⟩

theorem winnable : Winnable := fun s T b det hT =>
  ⟨_, _, wireForger_bounded, fun t => by
      show (faest s T b).signCost t ≤ _
      have h1 : (faest s T b).P.tau + 1 ≤ 2 ^ 32 := by
        show s.params.tau + 1 ≤ _; clear hT T; cases s <;> decide
      have h2 : 2 * (faest s T b).P.nmult ≤ 2 ^ 32 := by
        show 2 * s.params.nmult ≤ _; clear h1 hT T; cases s <;> decide
      cases t <;> simp only [signCost] <;> omega,
    by rw [pAdm_eq]; exact wireForger_wins (faest_OK s T b hT) det⟩

private def T0 (P : Params) : Tables P :=
  ⟨fun _ => 0, 0, .replicate _ 0, .replicate _ 0, .replicate _ 0, .replicate _ 0, .replicate _ 0⟩

theorem statNumbers : StatNumbers := fun s T b => by
  refine ⟨fun A q qs => ?_, ?_⟩
  · simp only [Ctx.restBound, Ctx.statPart, Ctx.epsAmb]; split <;> grind
  · show let C := faest s (T0 _) false
      C.statPart (2 ^ (C.P.lam - 8)) (2 ^ 64) ≤ (if s = .f128s ∨ s = .f128f then 17 else 9) / 2 ^ 8 ∧
      C.statPart (2 ^ 100) (2 ^ 64) ≤ 25 * 2 ^ 100 / 2 ^ C.P.lam ∧
      C.statPart 0 (2 ^ 64) ≤ 2 ^ 69 / 2 ^ C.P.lam ∧
      C.P.tau * 2 ^ 64 * C.muBlocks ^ 2 < 2 ^ 128 ∧ C.renyi (2 ^ 64) ^ C.nh ≤ 1 + 1 / 2 ^ 40
    clear T; cases s <;> decide +kernel

theorem paramsConsistent : ParamsConsistent := by intro s; cases s <;> decide

open Prog in
theorem oneSignFails : OneSignFails := fun s T b k pk msg rho out => by
  refine ⟨fun _ => ⟨fun _ _ => trivial, Nat.le_refl 1, fun _ => trivial⟩, ?_⟩
  rw [Ctx.epsNone, ← (signFails s T b).2.2 k pk msg rho]
  simp only [Ctx.failsRho, Ctx.realOracles, bind_eq, pure_eq, simulate_query, simulate_pure, bind_assoc', pure_bind', List.any_cons,
    List.any_nil, Bool.or_false]

end Faest
