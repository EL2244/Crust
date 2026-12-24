import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.FindRunAll
import MoulinHelped.Proof.Packed.ProgSem
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Packed.Bits
import MoulinHelped.Witness.Runs.ReadyAll
open Moulin
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset MoulinHelped Shared.Games Moulin.Proof MoulinHelped.Packed.Prog
variable {G : Setup}

theorem signs_c {t : Task G} (ht : Ok t) (h4 : t.attempts = 4) {γ : ℕ → Broadcast G} {o : Party G → PartyState G} {N : ℕ}
    (T : TrueUpTo t γ o N) (hN : 3 ≤ N)
    (ha : ∀ e < roots t, ∀ s < t.slots, values t (pointsOf t o) false (t.slots * (rest t false + e) + s) = ctgt t e s) :
    ∀ n < 62716 * 4, signsOf t (values t (pointsOf t o)) n = if 247808 ≤ n ∧ cbit (n - 247808) then 1 else -1 := by
  intro n hn
  have hp := placed G t ht (sizes G t ht)
  have hn' : n < 62716 * t.attempts := by rw [h4]; exact hn
  obtain ⟨he, hs, -⟩ := hp.1 n hn'
  have hA : aAt t (values t (pointsOf t o)) (aOf t n) (sOf t n) = csign n := by
    show (plainValue t (aOf t n)) (atSlot t (values t (pointsOf t o)) (sOf t n)) = _
    simp only [plainValue, cell, atSlot, LinearMap.coe_toAffineMap, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
      Function.eval, Bool.false_eq_true, if_false]
    rw [ha _ he _ hs, ctgt_at ht hn']
  have hr := Tru.read_square ht T rfl shapes (by omega) he hs
  have hD : deltaAt t (values t (pointsOf t o)) (aOf t n) (sOf t n) = (sqrtLow (csign n * csign n))⁻¹ := by
    rw [deltaAt, Tru.given_plain ht T le_rfl hN (show roots t + aOf t n < gives t false 3 from
      (show gives t false 3 = 2 * roots t from rfl) ▸ by omega) hs, Tru.putAt]
    show (if roots t + aOf t n < roots t then _ else _) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left, hr, hA]
  show aAt t _ _ _ * deltaAt t _ _ _ = _
  rw [hA, hD, csign_sq, csign]
  split
  · exact mul_inv_cancel₀ root1_ne
  · rw [neg_mul, mul_inv_cancel₀ root1_ne]

theorem coin_c {t : Task G} (ht : Ok t) (h4 : t.attempts = 4) {γ : ℕ → Broadcast G} {o : Party G → PartyState G}
    (T : TrueUpTo t γ o 17) (hun : ¬ Unlucky t (values t (pointsOf t o)))
    (ha : ∀ e < roots t, ∀ s < t.slots, values t (pointsOf t o) false (t.slots * (rest t false + e) + s) = ctgt t e s) :
    ((outs t γ).revealed 0).isSome ∧ (outs t γ).shared (.noise 0) 0 (values t (pointsOf t o)) = ((2 ^ 41 : ℕ) : Fp) ∧
      ∀ j, (outs t γ).shared (.noise 0) (1 + j) (values t (pointsOf t o)) = hotOf 0 j := by
  set V := values t (pointsOf t o)
  obtain ⟨-, hg, hmet⟩ := trueRun G t ht γ o 17 (by omega) T hun
  have hg : Goes t γ 17 := hg
  have hs : Shaped t γ := shapes G t ht γ (hg 3 (by omega))
  obtain ⟨hR, hM, hG⟩ := (splits G t ht γ V hs).1 (hmet (by omega))
  obtain ⟨hys, htold, hgood, hval⟩ := means G t ht γ V (sizes G t ht) hs (kinds G t ht) kron (hg 3 (by omega))
    (hg 11 (by omega)) hR hM
  have hE := signs_c ht h4 T (by omega) ha
  obtain ⟨hc, hgate⟩ := coinOf_c (E := signsOf t V) (fun n hn => hE n hn)
  have hk : 0 < t.slots := by have := (sizes G t ht).sizes.2.1; omega
  have hB : ∀ l < 44, signsOf t V (61952 * 4 + (676 + l)) = -1 := fun l hl => by
    rw [hE _ (by omega), if_neg]
    intro h; have h2 := h.2
    rw [show 61952 * 4 + (676 + l) - 247808 = 676 + l by omega] at h2
    simp [cbit] at h2; omega
  have hbits : ∀ l < 44, bitsAt t V 0 0 (676 + l) = false := fun l hl => by
    have e := hB l hl
    have ha' : aOf t (61952 * 4 + (676 + l)) = 22 * polysPerVector t + 764 * 0 + (676 + l) := by
      simp only [aOf, h4, show ¬ (61952 * 4 + (676 + l) < 61952 * 4) by omega, if_false]
      rw [show 61952 * 4 + (676 + l) - 61952 * 4 = 676 + l by omega, Nat.div_eq_of_lt (show 676 + l < 764 by omega),
        Nat.zero_div, Nat.mod_eq_of_lt (show 676 + l < 764 by omega)]
    have hs' : sOf t (61952 * 4 + (676 + l)) = 0 := by
      simp only [sOf, h4, show ¬ (61952 * 4 + (676 + l) < 61952 * 4) by omega, if_false]
      rw [show 61952 * 4 + (676 + l) - 61952 * 4 = 676 + l by omega, Nat.div_eq_of_lt (show 676 + l < 764 by omega),
        Nat.zero_mod]
    unfold signsOf at e
    rw [ha', hs'] at e
    unfold bitsAt isOne
    rw [e]; simp [Prog.neg_one_ne_one']
  have hgate0 : Prog.gateB (bitsAt t V 0) 0 = 0 := by
    unfold Prog.gateB Prog.numB
    refine sum_eq_zero fun l hl => ?_
    have := mem_range.1 hl
    simp [hbits l this]
  have hgood0 : goodOf (ysOf t γ) 0 = 1 := by
    rw [goodOf_ys (by omega)]
    simp only [Nat.zero_div, Nat.zero_mod, mul_zero, add_zero]
    rw [(hgood.1 hG) 0 hk 0 (by have := (sizes G t ht).units; omega), hgate0, if_pos (by norm_num)]
  have hsel : selOf (ysOf t γ) 0 = some 0 := by simp [selOf, hgood0]
  have htold0 : toldOf t.attempts (ysOf t γ) 0 := ⟨by omega, by rw [hsel]; rfl⟩
  have hz : (zOf t.attempts (ysOf t γ) (signsOf t V) (.ofNat 8 (0 / 4))).2 (.ofNat 4 0) = (ccoin, 0) := by
    rw [h4]
    show (MoulinHelped.coinOf 4 (signsOf t V) 0, (((selOf (ysOf t γ) 0).elim 0 (gateVal 4 (signsOf t V)) : ℕ) : Fp)) = _
    rw [hc, hsel, Option.elim_some, hgate, Nat.cast_zero]
  refine ⟨(htold 0).2 htold0, ?_, fun j => ?_⟩
  · rw [hval hG]; simp only [withSpare, batchFirst, if_pos htold0, hz, gn_ccoin, add_zero]
  · rw [hval hG, add_comm 1 j]; simp only [withSpare, batchFirst, if_pos htold0, hz]
end MoulinHelped.Packed.Wit
