import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Starts
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Limits
import MoulinHelped.Witness.OnBytes.Kit
/-! # The goal on secrets after a move, full sizes, and one start that ends each goal -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Refine.Helped (Tables Laid keyHashAt)
set_option exponentiation.threshold 2100

theorem exposed_holds : ChosenMoves.Exposed := fun G K w key ρ no rid h i hi honest => by
  obtain ⟨-, bud, cap, -, -, -, -, new, -⟩ := h
  obtain ⟨x, m, e⟩ := new i hi
  refine ⟨fun c => (Keys.pointsOf x.2 c).2, ?_⟩
  have k : Keeps w.read i { key with runNo := no, committee := ρ } fun v => ∀ c : Fin _, (fun c => (Keys.pointsOf x.2 c).2 : Vec 5 Fq) c = (v c).2 :=
    ⟨honest, (x.1, Keys.pointsOf x.2, ⟨fun _ => none, ∅⟩), List.mem_map.2 ⟨_, List.mem_map.2 ⟨x, m, rfl⟩, rfl⟩, e, fun _ => rfl⟩
  show (pure (_ ∧ _ ∧ _) : Prog _ _ Prop) = _
  exact congrArg pure (eq_true ⟨k, bud, cap⟩)
theorem big_off {ρ} (h : ¬ ρ ≤ 1) : Limits.big.members ρ = ∅ := eq_empty_of_forall_notMem fun j m => h (by
  have a : j.val / 128 = ρ := (mem_filter.1 m).2
  have : j.val < 256 := j.2
  omega)
theorem big_laid : Laid Limits.big := ⟨Limits.big_ok, fun ρ => by
  by_cases h : ρ ≤ 1
  · interval_cases ρ <;> decide +kernel
  · rw [big_off h]; simp⟩
theorem one_point {β : Type} [Fintype β] [Nonempty β] (s : Set β) (h : s.Subsingleton) : (unif β).toOuterMeasure s ≤ (Fintype.card β : ENNReal)⁻¹ := by
  rcases h.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · simp
  · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
theorem plain_spread : RealKem.spread ByteMove.Wit.plainKem ≤ 1 / 2 ^ 256 := by
  have h (d : Dig) : (⨆ ct, (unif MoulinHelped.Coins).toOuterMeasure {c | (ByteMove.Wit.plainKem.enc (ByteMove.Wit.plainKem.gen d).1 c).1 = ct}) ≤ (Fintype.card MoulinHelped.Coins : ENNReal)⁻¹ :=
    iSup_le fun ct => one_point _ fun a ha b hb => List.ofFn_injective (List.append_cancel_right (Eq.trans ha (Eq.symm hb)))
  have c : Fintype.card MoulinHelped.Coins = 2 ^ 256 := by simp [MoulinHelped.Coins]
  have m : mean (unif Dig) (fun d => ⨆ ct, (unif MoulinHelped.Coins).toOuterMeasure {c | (ByteMove.Wit.plainKem.enc (ByteMove.Wit.plainKem.gen d).1 c).1 = ct}) ≤
      (Fintype.card MoulinHelped.Coins : ENNReal)⁻¹ := by
    refine le_trans (ENNReal.tsum_le_tsum fun d => mul_le_mul' le_rfl (h d)) ?_
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine le_trans (ENNReal.toReal_mono (by rw [c]; simp) m) ?_
  rw [c, ENNReal.toReal_inv]; norm_num
theorem roomy_holds : Roomy := fun wide => by
  have len (x : Dig) : (ByteMove.Wit.plainKem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  refine ⟨Limits.big, ⟨.ofNat 256⟩, ByteMove.Wit.plainKem, ⟨big_laid,
    ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩,
    fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_, ByteMove.Wit.plain_fail, plain_spread,
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e), fun ρ h => ?_, rfl,
    ⟨⟨Limits.big_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, Limits.big]⟩, by norm_num [own, Limits.big]⟩⟩
  · have := Limits.big_mem hi; have := Limits.big_mem hj; have : i.val < 256 := i.2; have : j.val < 256 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
  · interval_cases ρ
    exacts [⟨Limits.big_card.1, rfl, Limits.big_card.2.2.1⟩, ⟨Limits.big_card.2.1, rfl, Limits.big_card.2.2.2⟩]
theorem voids_of (starts : Starts) : ChosenMoves.Voids := fun G X seeds hedge S key ρ named old new i period u hS ok tk apart differ hl hi hc => by
  intro w
  obtain ⟨y, b, s, st, n, e, -, tr, -⟩ := (starts G X seeds (hedge i) S key ρ named old new i period u hS hc ok tk apart differ hl).1 hi
  obtain ⟨sl, dc⟩ := Start.short (M := Start.machine X seeds i (hedge i)) hS.laid.ok ok hl fun r => X.hashOf "cohort" [if r = ρ then new else old]
  have sh : Short (G := G) (.inr (.open 0 (moveTask X S key ρ named old new) period u (some key) old new)) := ⟨sl, fun _ => by rw [Refine.Helped.part, moveTask]; erw [dc]; exact hl,
    by have := hS.laid.card_le key.committee; rw [show old.length = 100 + 1568 * #(G.members key.committee) from tk.1.2.1]; omega,
    by have := hS.laid.card_le ρ; rw [show new.length = 100 + 1568 * #(G.members ρ) from tk.2.1.2.1]; omega⟩
  have nc : ¬ (⟨([], ()), G.corrupt.toList.map .corrupt⟩ : Log (layered (wire X.K G))).Corrupt i := by simp [Log.Corrupt, hc]
  have hw : w.broke = false ∧ w.log.events = .step i 0 (.inr (.copy 0 0)) y [] :: G.corrupt.toList.map (fun j => (Event.corrupt j : Event (layered (wire X.K G)))) := by
    simp only [w, ends, List.foldl, World.move]
    rw [if_pos ⟨sh, nc, by simp⟩]
    erw [e]
    exact ⟨rfl, rfl⟩
  refine ⟨hw.1, fun v l hv => ?_⟩
  rw [hw.2] at hv
  exact Limits.void v l _ i 0 _ y [] (named, key) hv tr fun j r x y' n' m => by simp at m
end Refine.MoulinHelpedSealed.ChosenMoves
