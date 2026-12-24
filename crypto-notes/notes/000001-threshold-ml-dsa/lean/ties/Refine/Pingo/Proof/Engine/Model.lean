import Refine.Pingo.Proof.Engine.Sizes
import Refine.Pingo.Proof.Engine.Exists
import Refine.Pingo.Proof.Claim
/-! # Rigs, and the step beside the model's engine -/
noncomputable section
namespace Refine.Pingo.Eng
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

def pointsFor (τ : Tower) (T : ℕ) (h : T ≤ 17) : Places T τ.E where
  x j := τ.byte (j + 1)
  inj a b e := Fin.ext (by have := byte_inj τ (x := a + 1) (y := b + 1) (by omega) (by omega) e; omega)
  ne j e := by have := byte_inj τ (x := j + 1) (y := 0) (by omega) (by omega) (e.trans (byte_zero τ).symm); omega

theorem towers : Towers := ⟨tower, fun Γ key K τ hk hn => by
  obtain ⟨f1, f2, f3, f4, -⟩ := row_facts hk.row.1
  have f5 : 1 ≤ Γ.row.f ∧ 2 * Γ.row.f + 1 ≤ Γ.row.T := (by decide : ∀ r ∈ Coin.rows.take 10, 1 ≤ r.f ∧ 2 * r.f + 1 ≤ r.T) _ hk.row.1.2
  have inj (b : ℕ) : Function.Injective (Γ.seat K.j b) := fun a a' e => by
    have := a.2; have := a'.2
    have e : (b % Γ.turns + a.val) % Γ.row.T = (b % Γ.turns + a'.val) % Γ.row.T := congrArg Fin.val e
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e) (by omega) (by omega))
  let R : Rig Γ := ⟨K, τ, pointsFor τ _ f4, fun _ => rfl⟩
  refine ⟨R, ⟨K.S, (List.range (K.blocks * K.size)).map (Fin.ofNat _), ?_, fun n => ⟨_, inj (n / K.size)⟩⟩, rfl, rfl, ⟨rfl, ?_, fun _ _ _ => rfl⟩,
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
    have h3 := (counts hk.row.1).2.2.1
    have ne : Γ.row.nE ≤ 21 := (by decide : ∀ r ∈ Coin.rows.take 10, r.nE ≤ 21) _ hk.row.1.2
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
    exact ⟨(@List.idxOf_inj R.G.circ.P _ _ _ _ _ (mem p)).1 e1, (List.idxOf_inj ha).1 e2⟩⟩

theorem advance_pure (R : Rig Γ) (L v e) : ∃ o, Common.fixed R.chain (advance Common.call L v e) = pure o := by
  unfold advance
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem fixed_then {Q : Type} {A : Q → Type} {α β : Type} (g : (q : Q) → A q) (p : Common.Prog Q A α) (f : α → Common.Prog Q A β) (a : α)
    (h : Common.fixed g p = pure a) : Common.fixed g (p >>= f) = Common.fixed g (f a) := by
  have : ∀ p : Common.Prog Q A α, Common.fixed g (p >>= f) = (Common.fixed g p).bind fun a => Common.fixed g (f a) := fun p => by
    induction p with
    | ret a => exact (PMF.pure_bind a fun a => Common.fixed g (f a)).symm
    | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
    | ask z k ih => exact ih _
  rw [this, h]; exact PMF.pure_bind ..

theorem asModel : AsModel := by
  intro Γ R L v e i ν s hs hr next
  have t : s.table = R.table L := by
    rw [← hs]
    have p {β : Type} (a b : R.G.Group → β) : Engine.Setting.pick a b = a := funext fun A => if_pos (Finset.disjoint_empty_right _)
    simp only [Engine.Setting.Real.table, Engine.Setting.Table.mix, p]
  constructor
  · intro h
    obtain ⟨o, ho⟩ := advance_pure R L v e
    simp only [Engine.Setting.engine, hr, if_pos h, Rig.stepOn, t, sure_pure ho]
    refine (fixed_then _ _ _ _ ho).trans ?_
    cases o
    · rfl
    · rfl
  · intro h he
    simp only [Engine.Setting.engine, hr, if_neg h.not_gt, Rig.stepOn, he, t, ne_eq, not_true_eq_false, if_false]
    split <;> rfl

end Refine.Pingo.Eng
