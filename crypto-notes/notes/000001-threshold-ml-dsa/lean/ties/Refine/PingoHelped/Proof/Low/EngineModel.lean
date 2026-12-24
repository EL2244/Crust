import Refine.Pingo.Proof.Engine.Model
import Refine.PingoHelped.Proof.Low.EngineSizes
import Refine.PingoHelped.Statement.Engine
/-! # Rigs, and the step beside the model's engine -/
noncomputable section
namespace Refine.PingoHelped.Eng
open Refine.Pingo Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Engine.Setting (last advance send toward shownCoins)
variable {Γ : Family}

theorem rigs : Rigs := fun Γ p K turns τ hp hn => by
  have hk := (of_serves hp.row).1
  obtain ⟨f1, f2, f3, f4, -⟩ := row_facts hk
  have f5 : 1 ≤ Γ.row.f ∧ 2 * Γ.row.f + 1 ≤ Γ.row.T := (by decide : ∀ r ∈ PingoHelped.rows, 1 ≤ r.f ∧ 2 * r.f + 1 ≤ r.T) _ hk.2
  have inj (b : ℕ) : Function.Injective (Γ.seat K.j b) := fun a a' e => by
    have := a.2; have := a'.2
    have e : (b % Γ.turns + a.val) % Γ.row.T = (b % Γ.turns + a'.val) % Γ.row.T := congrArg Fin.val e
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e) (by omega) (by omega))
  let R : Rig Γ := ⟨K, τ, pointsFor τ _ f4, fun _ => rfl⟩
  refine ⟨R, ⟨K.S, (List.range (K.blocks * K.size)).map (Fin.ofNat _), ?_, fun n => ⟨_, inj (n / K.size % turns)⟩⟩, rfl, rfl, ⟨rfl, ?_, fun _ _ _ => rfl⟩,
    f5.1, f5.2, f1, by simp, ?_, ?_, ?_⟩
  · refine (List.nodup_range).map_on fun a ha b hb e => ?_
    have := congrArg Fin.val e
    rw [List.mem_range] at ha hb
    simp only [Fin.ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · show List.map _ (List.map _ _) = _
    rw [List.map_map]
    exact (List.map_congr_left fun a ha => Nat.mod_eq_of_lt ((List.mem_range.1 ha).trans_le hn)).trans (List.map_id' _)
  · show τ.bit 1 = 1
    rw [← byte_one, bit_byte]; rfl
  · exact fun a ha b hb e => byte_inj τ (ha.trans (by norm_num)) (hb.trans (by norm_num)) e
  · intro L p a p' a' ha ha' e
    have h3 := (counts hk).2.2.1
    have ne : Γ.row.nE ≤ 21 := (by decide : ∀ r ∈ PingoHelped.rows, r.nE ≤ 21) _ hk.2
    have mem (p : R.G.circ.P) : p ∈ (Rig.circuit Γ).order := Engine.Proof.Wires.order_mem ne p
    have m (p : R.G.circ.P) := @List.idxOf_lt_length_of_mem R.G.circ.P _ _ _ _ (mem p)
    have l : L.atts.length ≤ 2 ^ 16 := by simpa using L.nodup.length_le_card
    have i1 := List.idxOf_lt_length_of_mem ha; have i2 := List.idxOf_lt_length_of_mem ha'
    have b (p) (i) (hi : i < L.atts.length) : (Rig.circuit Γ).order.idxOf p * L.atts.length + i < 2 ^ 32 := by
      have : (Rig.circuit Γ).order.idxOf p * L.atts.length ≤ 2 ^ 10 * 2 ^ 16 := Nat.mul_le_mul ((m p).le.trans h3) l
      omega
    have e : (Rig.circuit Γ).order.idxOf p * L.atts.length + L.atts.idxOf a = (Rig.circuit Γ).order.idxOf p' * L.atts.length + L.atts.idxOf a' := by
      have := congrArg Fin.val e
      simp only [Fin.ofNat] at this
      rwa [Nat.mod_eq_of_lt (b _ _ i1), Nat.mod_eq_of_lt (b _ _ i2)] at this
    have e2 : L.atts.idxOf a = L.atts.idxOf a' := by
      have := congrArg (· % L.atts.length) e
      simpa [Nat.mod_eq_of_lt i1, Nat.mod_eq_of_lt i2] using this
    have e1 := Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel (e2 ▸ e))
    exact ⟨(@List.idxOf_inj R.G.circ.P _ _ _ _ _ (mem p)).1 e1, (List.idxOf_inj ha).1 e2⟩

end Refine.PingoHelped.Eng
