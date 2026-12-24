import Refine.Ogive.Witness.NarrowRun
import Refine.Ogive.Witness.Pick
import Refine.AllLive.Proof.Steer
/-! # A pick of three signers on real SHAKE, under the key t = 0 -/
noncomputable section
namespace Refine.Ogive.Witness
open Classical Rust Finset Fips204.Twin ShortLived.Packed
open Common hiding fixed
open Fips204 (ml65 real toMat expandA integerToBytes)
open Rime (times conj)
open RimeTwin (rests phasesOf nonceOf ballOf)
open Worked (dealt try0)
open RimeTwin.Pick
set_option maxRecDepth 100000

/-- The filter of three signers on the challenge that C holds. -/
def tight (C : ℕ) : Bool :=
  now (fold 65536 (straight C * mirrored C)) fun g => Nat.ble (sumN 127 fun k => squareN (dig 64 g (Nat.succ k))) 1250
theorem tight_spec {C : ℕ} (h : tight C = true) : AllLive.Filter (ballOf C) := by
  have small (m) : |times (ballOf C) (conj (ballOf C)) m| ≤ 1024 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * 2) fun e _ => ?_).trans (by simp))
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num)
    · split_ifs; exacts [ball_small .., (abs_neg _).trans_le (ball_small ..)]
    · rw [conj]; split_ifs; exacts [ball_small .., (abs_neg _).trans_le (ball_small ..)]
  have prod := ((has_straight C).mul (has_mirrored C)).fold wide16 (by norm_num)
  have third : ((sumN 127 fun k => squareN (dig 64 (fold 65536 (straight C * mirrored C)) (Nat.succ k)) : ℕ) : ℤ) =
      ∑ m : Fin 256 with 1 ≤ m.val ∧ m.val ≤ 127, times (ballOf C) (conj (ballOf C)) m ^ 2 := by
    rw [sumN_eq, Nat.cast_sum]
    refine sum_bij' (fun k hk => (⟨k + 1, by have := mem_range.1 hk; omega⟩ : Fin 256)) (fun m _ => m.val - 1) (fun k hk => ?_) (fun m hm => ?_)
      (fun _ _ => rfl) (fun m hm => Fin.ext ?_) fun k hk => ?_
    · have := mem_range.1 hk; simp only [mem_filter, mem_univ, true_and]; omega
    · have := (mem_filter.1 hm).2; rw [mem_range]; omega
    · have := (mem_filter.1 hm).2; dsimp only; omega
    · rw [← squareN_eq (small _)]
      refine congrArg (fun x => (squareN x : ℤ)) ((prod.dig ⟨k + 1, by have := mem_range.1 hk; omega⟩).trans (congrArg ZMod.val ?_))
      simp only [times, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ZMod 65536), Int.cast_neg]
  rw [tight, now_eq, Nat.ble_eq] at h
  rw [AllLive.Filter, ← third]
  exact_mod_cast h
/-- The challenge of the first candidate passes the filter. -/
theorem first_check : (Fips204.Twin.hash (dealt.rho ++ integerToBytes 0 1920) 64 fun tr => Fips204.Twin.hash (tr ++ [0, 0, 1]) 64 fun mu =>
    now (mk 16 (placeN try0.opened dealt.column0 dealt.column1 3387) 1536) fun V => now (mk 4 (fun p => Nat.div (dig 16 V p) 4096) 1536) fun H =>
      Fips204.Twin.hash (mu ++ integerToBytes H 768) 48 fun ct => now (ballN ct) tight) = true := by decide +kernel
theorem first_high {A W w a0 a1 hid} {κ : Fin 4096} (hP : Rime.phases A W = phasesOf w a0 a1) (hκ : (phasesOf w a0 a1).best hid = κ) :
    (Rime.cells A hid W).w1 0 = rests 16 6 4 (mk 4 (fun p => Nat.div (dig 16 (mk 16 (placeN w a0 a1 κ) 1536) p) 4096) 1536) := by
  have v (p : Fin (6 * 256)) := (placeN_eq w a0 a1 κ p).trans
    (dig_made (w := 16) (n := 1536) (f := placeN w a0 a1 κ) (fun _ _ => Nat.mod_lt _ (by decide)) p.isLt).symm
  generalize mk 16 _ 1536 = V at v ⊢
  funext p
  rw [rests, dig_made (fun i _ => by have := dig_below 16 V i; show dig 16 V i / 4096 < _; omega) p.isLt]
  simp only [Rime.cells, hP, hκ, Fin.getElem_fin, Vector.getElem_ofFn, v, Rime.flip, Fin.val_zero, Nat.zero_testBit, Bool.false_eq_true,
    false_and, exists_false, if_false, Int.cast_zero, add_zero]
  rfl
theorem pick_three : ∃ rho B ctx msg, ∃ x : List ℕ, rho.length = 32 ∧ expandA ml65 real Mldsa.used rho = some B ∧
    ctx.length < 256 ∧ msg.length < 2 ^ 10 ∧ x.length = 1536 ∧ (∀ v ∈ x, v < 1024) ∧
    ∀ g : Group, g.τ.form = .three → g.τ.row = row₁ → g.rho = rho → g.A = toMat B → g.t = 0 →
      (g.steer (muOf g.tr ctx msg) (g.τ.row.opened x)).isSome := by
  obtain ⟨B, e, -, o, -⟩ := Worked.finished
  have len : dealt.rho.length = 32 := by simp [dealt, Fips204.Witness.hex, Fips204.integerToBytes]
  have bits : 2 ^ Rime.bits 1 = 1024 := by decide +kernel
  unfold Worked.Opens at o
  generalize (Rime.cellOf (image (toMat B) (nonceOf try0.nonce1))).wrap + (Rime.cellOf (image (toMat B) (nonceOf try0.nonce2))).wrap = w at o
  refine ⟨dealt.rho, B, [], [1], List.ofFn fun p => (w p).val, len, e, by decide, by decide,
    List.length_ofFn, fun v hv => ?_, fun g hf hr h1 h2 h3 => ?_⟩
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hv
    exact bits ▸ ZMod.val_lt _
  have eW : g.τ.row.opened (List.ofFn fun p => (w p).val) = Rime.openSum 2 w := funext fun p => by
    rw [hr, Row.opened, if_pos (show row₁.L = 0 from rfl), getElem!_pos _ _ (by rw [List.length_ofFn]; exact p.isLt), List.getElem_ofFn]; rfl
  have pk : g.pk = dealt.rho ++ integerToBytes 0 1920 := by
    rw [Group.pk, PK.encode_form, show List.ofFn (PK.of (fix 32 g.rho, g.A) g.t).rho = g.rho from ofFn_fix _ _ (by rw [h1, len]), h1, h3]
    refine congrArg _ (Fips204.Pack.eq_bitPack _ (fun _ => 0) (fun i => ?_) _ (by simp [integerToBytes]) ?_).symm
    · simp [PK.of, high_form, modpm]
    · rw [integerToBytes, Fips204.number_digits, Nat.zero_mod]; simp [Fips204.Pack.joined]
  have h (x : Bytes) : Mldsa.read (Shake.h x) 0 64 = real.h x 64 := by
    simp only [Mldsa.read, Fips204.Xof.h, Nat.zero_add]; rfl
  have c := first_check
  simp only [Fips204.Twin.hash_eq, now_eq] at c
  replace c := tight_spec c
  have f := first_high (κ := 3387) o Narrow.best
  rw [show ((3387 : Fin 4096) : ℕ) = 3387 from rfl] at f
  rw [← RimeTwin.Pick.ballN_spec, ← take_out, ← encode_rests, ← f, ← pk] at c
  rw [eW, Group.steer, if_pos hf, hr, h2, Option.isSome_map, muOf, Group.tr, h, h, AllLive.Tie.choose_score]
  generalize hl : List.filter _ _ = l
  obtain ⟨k, -, ek, -⟩ := AllLive.Tie.SteerModel.least_first _ l (hl ▸ (List.pairwise_lt_finRange 8).filter _)
    (List.ne_nil_of_mem (a := 0) (hl ▸ List.mem_filter.2 ⟨List.mem_finRange _, AllLive.Tie.filters_iff.2 c⟩))
  exact Option.isSome_iff_exists.2 ⟨k, ek⟩
end Refine.Ogive.Witness
