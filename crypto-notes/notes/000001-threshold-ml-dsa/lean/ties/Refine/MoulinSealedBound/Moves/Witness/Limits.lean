import Refine.MoulinSealedBound.Moves.Witness.Starts
import MoulinMajority.Sealed.OnBytes.Moves.Witness.Limits
import MoulinMajority.Witness.OnBytes.Kit
/-! # The goal on secrets after a move, full sizes, and one start that ends each goal -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open Refine.Moulin (Tables Laid keyHashAt)
set_option exponentiation.threshold 2100

theorem exposed_holds : Moves.Exposed := fun G w key ρ no rid h i hi honest => by
  obtain ⟨-, bud, cap, -, -, -, -, new, -⟩ := h
  obtain ⟨x, m, e⟩ := new i hi
  refine ⟨.modQ i x.1 fun c => (Keys.pointsOf x.2 c).2, ?_⟩
  have k : Keeps w.read i x.1 fun v => ∀ c : Fin _, (fun c => (Keys.pointsOf x.2 c).2 : Vec 5 Fq) c = (v c).2 :=
    ⟨honest, (x.1, Keys.pointsOf x.2, ⟨fun _ => none, ∅⟩), List.mem_map.2 ⟨_, List.mem_map.2 ⟨x, m, rfl⟩, rfl⟩, rfl, fun _ => rfl⟩
  show (pure (_ ∧ _ ∧ _) : Prog _ _ Prop) = _
  exact congrArg pure (eq_true ⟨k, bud, cap⟩)
theorem big_off {ρ} (h : ¬ ρ ≤ 1) : Limits.big.members ρ = ∅ := eq_empty_of_forall_notMem fun j m => h (by
  have a : j.val / 128 = ρ := (mem_filter.1 m).2
  have : j.val < 256 := j.2
  omega)
theorem big_laid : Laid Limits.big := ⟨Limits.big_fits.1.1, fun ρ => by
  by_cases h : ρ ≤ 1
  · interval_cases ρ <;> decide +kernel
  · rw [big_off h]; simp⟩
theorem one_point {β : Type} [Fintype β] [Nonempty β] (s : Set β) (h : s.Subsingleton) : (unif β).toOuterMeasure s ≤ (Fintype.card β : ENNReal)⁻¹ := by
  rcases h.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · simp
  · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
theorem plain_spread : RealKem.spread ByteMove.Wit.plainKem ≤ 1 / 2 ^ 256 := by
  have h (d : Dig) : (⨆ ct, (unif MoulinMajority.Coins).toOuterMeasure {c | (ByteMove.Wit.plainKem.enc (ByteMove.Wit.plainKem.gen d).1 c).1 = ct}) ≤ (Fintype.card MoulinMajority.Coins : ENNReal)⁻¹ :=
    iSup_le fun ct => one_point _ fun a ha b hb => List.ofFn_injective (List.append_cancel_right (Eq.trans ha (Eq.symm hb)))
  have c : Fintype.card MoulinMajority.Coins = 2 ^ 256 := by simp [MoulinMajority.Coins]
  have m : mean (unif Dig) (fun d => ⨆ ct, (unif MoulinMajority.Coins).toOuterMeasure {c | (ByteMove.Wit.plainKem.enc (ByteMove.Wit.plainKem.gen d).1 c).1 = ct}) ≤
      (Fintype.card MoulinMajority.Coins : ENNReal)⁻¹ := by
    refine le_trans (ENNReal.tsum_le_tsum fun d => mul_le_mul' le_rfl (h d)) ?_
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine le_trans (ENNReal.toReal_mono (by rw [c]; simp) m) ?_
  rw [c, ENNReal.toReal_inv]; norm_num
theorem roomy_holds : Roomy := fun wide => by
  have len (x : Dig) : (ByteMove.Wit.plainKem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  refine ⟨Limits.big, ⟨fun _ => List.replicate 96 0, .ofNat 256⟩, ByteMove.Wit.plainKem, ⟨big_laid, fun _ => List.length_replicate,
    ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩,
    ⟨fun _ => List.length_replicate, fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_⟩, ByteMove.Wit.plain_fail, plain_spread,
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e), fun ρ h => ?_, rfl, rfl, rfl, Limits.big_fits⟩
  · have := Limits.big_mem hi; have := Limits.big_mem hj; have : i.val < 256 := i.2; have : j.val < 256 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
  · interval_cases ρ
    exacts [⟨Limits.big_card.1, rfl, Limits.big_card.2.2.1⟩, ⟨Limits.big_card.2.1, rfl, Limits.big_card.2.2.2⟩]
theorem voids_of (starts : Starts) : Moves.Voids := fun G T X seeds hedge S key ρ named i period u hS ok inj apart hl hi hc => by
  intro w
  obtain ⟨y, b, s, st, n, e, -, tr, -⟩ := (starts G T X seeds (hedge i) S key ρ named i period u hS ok inj apart hl).1 hi
  obtain ⟨sl, dc⟩ := Start.short (M := Start.machine T X seeds i (hedge i)) hS.laid.ok ok hl fun ρ => X.hashOf "cohort" [T.bytes (fun j => (X.K.gen (seeds j)).1) ρ]
  have sh : Short (G := G) (.inr (.open 0 (encode (written (fun ρ => List.ofFn (X.hashOf "cohort" [T.bytes (fun j => (X.K.gen (seeds j)).1) ρ])) named (keyHashAt X key)
      (MoulinMajority.Task.reshare (G := G) S key ρ))) period u (some key))) := ⟨sl, fun _ => by rw [Refine.Moulin.part]; erw [dc]; exact hl⟩
  have nc : ¬ (⟨([], ()), G.corrupt.toList.map .corrupt⟩ : Log (layered (wire G))).Corrupt i := by simp [Log.Corrupt, hc]
  have hw : w.broke = false ∧ w.log.events = .step i 0 (.inr (.copy 0 0)) y [] :: G.corrupt.toList.map (fun j => (Event.corrupt j : Event (layered (wire G)))) := by
    simp only [w, ends, List.foldl, World.move]
    rw [if_pos ⟨sh, nc, by simp⟩]
    erw [e]
    exact ⟨rfl, rfl⟩
  refine ⟨hw.1, fun v l hv => ?_⟩
  rw [hw.2] at hv
  exact Limits.void v l _ i 0 _ y [] (named, key) hv tr fun j r x y' n' m => by simp at m
end Refine.MoulinSealedBound.Moves
