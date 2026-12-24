import MoulinMajority.Sealed.Adaptive.Keys.Witness.Falls
import MoulinMajority.Sealed.Adaptive.Keys.Same.Proof
import MoulinMajority.Sealed.Keys.Witness.Decodes
import MoulinMajority.Sealed.Keys.RealKem.Witness.Transfer
import MoulinMajority.Adaptive.Main
import MoulinMajority.Adaptive.Witness.Falls
import MoulinMajority.Witness.Runs.LiarsChance
import MoulinMajority.Threshold.Proof.Top
/-! # A code that decodes, the premises at 128 machines, and chances above 0 -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Given Room
open MoulinMajority.Adaptive.Witness (large large_fit large_members)
open MoulinMajority.Sealed.Keys.Seen.Stand (stand stand_dec stand_fail toBytes_length)
open scoped ENNReal
variable {G : Setup} {α : Type} {W : Gear G}
set_option exponentiation.threshold 600

theorem some_head (G : Setup) : ∃ head : Task G × Party G × Party G → Bytes, Injective head := by
  have : Countable KeyInfo := Injective.countable (f := fun k : KeyInfo => (k.runNo, k.keyNo, k.committee, k.rho, k.t)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have : Countable Size := Injective.countable (f := fun k : Size => (k.attempts, k.slots, k.signerCount)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have : Countable (Task G) := Injective.countable (β := ℕ ⊕ (Finset (Party G) × KeyInfo × Size) ⊕ Finset (Party G) × KeyInfo × ℕ)
    (f := fun | .keygen ρ => .inl ρ | .batch S k K => .inr (.inl (S, k, K)) | .reshare S k ρ => .inr (.inr (S, k, ρ))) (by rintro (_ | _ | _) (_ | _ | _) ⟨⟩ <;> rfl)
  obtain ⟨f, i⟩ := exists_injective_nat (Task G × Party G × Party G)
  exact ⟨fun x => List.replicate (f x) 0, fun x y e => i (by simpa using congrArg List.length e)⟩
theorem some_gear (G : Setup) (h : G.n ≤ 128) (K) : ∃ (W : Gear G) (dec : _), W.K = K ∧ Undoes W dec := by
  obtain ⟨D, dec, u⟩ := MoulinMajority.Sealed.Keys.undoes (G := G.static ∅) h
  obtain ⟨head, inj⟩ := some_head G
  refine ⟨⟨((MoulinMajority.Sealed.Keys.formOf D).up (.ret ((), fun _ => false))).wire, K, head, inj⟩, fun b => ((dec b).1.up, (dec b).2), rfl, fun t i past x n s => ?_⟩
  exact congrArg (fun y : MoulinMajority.Sealed.Inner (G.static ∅) => ((y.1.up, y.2) : Inner G)) (u (t.down ∅) i (past.map (·.down ∅)) (x.1.down ∅, x.2) n s)

/-! ## The stand-in for the KEM -/
theorem stand_clash : stand.clash = 1 / 2 ^ 256 := by
  let S : Set (Dig × MoulinMajority.Coins × MoulinMajority.Coins) := {x | (stand.enc (stand.gen x.1).1 x.2.1).1 = (stand.enc (stand.gen x.1).1 x.2.2).1}
  have mem {x} : x ∈ S ↔ x.2.1 = x.2.2 := ⟨fun h => (stand_dec [] _ _).symm.trans ((congrArg _ h).trans (stand_dec [] _ _)), fun h => congrArg (fun m => (stand.enc _ m).1) h⟩
  have e : Fintype.card S = Fintype.card (Dig × MoulinMajority.Coins) := Fintype.card_congr
    ⟨fun x => (x.1.1, x.1.2.1), fun y => ⟨(y.1, y.2, y.2), mem.2 rfl⟩, fun ⟨⟨_, a, b⟩, h⟩ => by obtain rfl : a = b := mem.1 h; rfl, fun _ => rfl⟩
  have c : (Fintype.card MoulinMajority.Coins : ℝ) = 2 ^ 256 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  have d : (Fintype.card Dig : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [MoulinMajority.Kem.clash, unif, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [show (Fintype.card ↑{x : Dig × MoulinMajority.Coins × MoulinMajority.Coins | (stand.enc (stand.gen x.1).1 x.2.1).1 = (stand.enc (stand.gen x.1).1 x.2.2).1} : ℝ) =
    Fintype.card (Dig × MoulinMajority.Coins) from congrArg Nat.cast (Eq.trans (by congr) e)]
  simp only [Fintype.card_prod, Nat.cast_mul, c]
  field_simp
theorem stand_decaps (h : W.K = stand) (x pk m) : decaps W x (encaps W pk m).1 = (encaps W pk m).2 := by
  have e (b : Bytes) (u : b.length = 1568) : List.ofFn (asCt b) = b :=
    List.ext_getElem (by rw [List.length_ofFn, u]) fun n _ v => by rw [List.getElem_ofFn, asCt, List.getD_eq_getElem _ _ v]
  unfold decaps encaps
  rw [h]
  exact (congrArg _ (e _ (toBytes_length _))).trans (stand_dec _ pk m)

/-! ## The premises at 128 machines -/
theorem large_ready : Ready large := ⟨large_fit, large_members ▸ ⟨⟨0, by decide⟩, mem_univ _⟩, by decide⟩
theorem fits_large : ∃ (W : Gear large) (dec : _), Undoes W dec ∧ (∀ n ≤ 2 ^ 129, Fits W n (2 ^ 56)) ∧ W.K.fail = 0 ∧ W.K.clash = 1 / 2 ^ 256 ∧
    (∀ o h x, Unfailing W o h x) ∧ ∀ x pk m, decaps W x (encaps W pk m).1 = m ∧ (encaps W pk m).2 = m := by
  obtain ⟨W, dec, k, u⟩ := some_gear large (by decide) stand
  exact ⟨W, dec, u, fun n hn => ⟨⟨large_fit, by decide, by decide, by decide⟩, ⟨large_fit, le_rfl, le_rfl, le_rfl, by norm_num [moves]⟩,
    (Nat.add_le_add_right hn _).trans (by norm_num [own, large]), fun _ _ => k ▸ toBytes_length _⟩, k ▸ stand_fail, k ▸ stand_clash,
    fun _ _ _ _ _ => stand_decaps k .., fun x pk m => by rw [stand_decaps k, and_self, encaps, k]; rfl⟩
theorem met : Met := by
  have root {x : ℝ} {k : ℕ} (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  have pairs : #(univ : Finset (Party large)).offDiag = 128 * 128 - 128 := by rw [offDiag_card, card_univ, show Fintype.card (Party large) = 128 from Fintype.card_fin 128]
  refine ⟨large_ready, ?_, ?_, ?_, ?_, ?_, fun W r a b c => ⟨?_, ?_⟩⟩
  · obtain ⟨W, dec, u, f, a, b, -, c⟩ := fits_large
    exact ⟨W, dec, f _ (by norm_num), u, a, b, c⟩
  · exact (figure large large_fit).2.trans (by norm_num [large])
  · unfold addedTerm own secrets
    dsimp only [Gains.counted, large]
    norm_num
  · unfold rootTerm own secrets
    dsimp only [Gains.quantum, large]
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root (k := 120) ?_) zero_le_two) (by norm_num)) (root (k := 99) ?_ |>.trans_eq' rfl))
      (mul_le_mul_of_nonneg_left (root (k := 112) ?_) zero_le_two)) ?_ <;> norm_num
  · have : √(2 * (1 * (2 : ℝ) ^ 32 + 1 * 2 ^ 64) * (1 * 2 ^ 128 + 1 * 2 ^ 64)) ≤ 2 ^ 97 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have e (n : ℕ) : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).collide 1 n (1 / 2 ^ 512) ≤
        (2 * 2 ^ 97 + n) ^ 2 * ((1 * 2 ^ 128 + 1 * 2 ^ 64 + n) * (1 / 2 ^ 512)) := by
      simp only [Gains.quantum, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, Nat.cast_pow, Nat.cast_ofNat]
      gcongr
    unfold addedTerm
    refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (e _) zero_le_two)) le_rfl) ?_
    unfold own secrets
    dsimp only [Gains.quantum, large]
    norm_num
  · have c : (r : ℝ) ≤ 2 ^ 20 := by exact_mod_cast c
    have a₀ : 0 ≤ W.K.fail := ENNReal.toReal_nonneg
    have b₀ : 0 ≤ W.K.clash := ENNReal.toReal_nonneg
    show (#(univ : Finset (Party large)).offDiag * r : ℝ) * W.K.fail + (#(univ : Finset (Party large)).offDiag * r : ℝ) ^ 2 * W.K.clash ≤ _
    rw [pairs]
    refine le_trans (b := (((128 * 128 - 128 : ℕ) : ℝ) * 2 ^ 20) * (1 / 2 ^ 174) + (((128 * 128 - 128 : ℕ) : ℝ) * 2 ^ 20) ^ 2 * (1 / 2 ^ 255)) (by gcongr) (by norm_num)
  · rw [sum_const, pairs, nsmul_eq_mul]
    unfold own
    dsimp only [large]
    norm_num

/-! ## Chances above 0 -/
theorem full_support (o : Tables G) (z) : o z ∈ (Oracle.law G z).support := by
  rcases z with (z | x) | x
  · cases z <;> exact PMF.mem_support_uniformOfFintype _
  · cases x with
    | keyed _ u => cases u <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
  · cases x <;> exact PMF.mem_support_uniformOfFintype _
/-- A path on which the goal is reached gives a chance above 0. -/
theorem chance_pos {win : Goal (layered W) α} {A : Threshold.Adversary (layered W) α} {o : Tables G} {K h x a z}
    (m : (a, z) ∈ outcomes o (A (([], ()), fun _ => none)) (opening W K h x)) (u : fixed o (win a z) = .pure True) : 0 < chance W win A := by
  rw [chance, Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full_support o)
    (MoulinMajority.Witness.walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, z), play_opening.2 ⟨K, h, x, m⟩, ?_⟩, by simp⟩
  dsimp only
  rw [u]; exact (PMF.mem_support_pure_iff ..).2 rfl
end MoulinMajority.Adaptive.Sealed.Keys.Witness
