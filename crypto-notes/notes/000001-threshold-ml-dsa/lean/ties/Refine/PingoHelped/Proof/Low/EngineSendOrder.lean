import Refine.Pingo.Proof.Engine.Send.Order
import Refine.PingoHelped.Proof.Low.EngineSizes
import Refine.PingoHelped.Statement.Engine
/-! # The order of places, and the points of drawn values -/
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
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch fairAt)
open Engine.Setting (last replies claim toward shownCoins points delta keep padOf termOf message send group pair)
namespace Sn
open Refine.Pingo.Eng.Sn
variable {Γ : Family}

variable {R : Rig Γ} {L : R.G.Lay} {p : Parts} {n : ℕ} (c : Ctx R L p n)
include c
theorem chain_le : Γ.row.nE ≤ 21 ∧ Γ.row.T ≤ 17 ∧ Γ.row.far < 2 ^ 16 := by
  have : ∀ r ∈ PingoHelped.rows, r.nE ≤ 21 ∧ r.T ≤ 17 ∧ r.far < 2 ^ 16 := by decide +kernel
  exact this _ c.parts.row.2
theorem nodup : (Rig.circuit Γ).order.Nodup := (Pingo.Engine.Proof.Wires.coin_reads (chain_le c).1).1
theorem len : L.atts.length = n := by rw [c.atts]; simp
theorem att_val {k} (h : k < n) : (Fin.ofNat (2 ^ 16) k).val = k := Nat.mod_eq_of_lt (h.trans_le c.most)
theorem att_mem {k} (h : k < n) : Fin.ofNat (2 ^ 16) k ∈ L.atts := by rw [c.atts]; exact List.mem_map_of_mem (List.mem_range.2 h)
theorem last_eq : last L = 25 + Engine.levels (batch Γ n) + 1 := by rw [Engine.Setting.last, c.count_eq]; rfl
theorem words_lt : rowsBelow Γ 26 ≤ 2 ^ 11 ∧ wide n ≤ 2 ^ 10 ∧ offset Γ n (Engine.levels (batch Γ n)) ≤ 140 := by
  have := counts c.parts.row; have := chain_le c; have := c.most
  obtain ⟨-, h2, -, h4⟩ := c.plan
  refine ⟨by rw [below_all]; omega, by unfold wide; omega, ?_⟩
  calc _ ≤ ∑ _ ∈ range (Engine.levels (batch Γ n)), 14 := Finset.sum_le_sum fun i hi => by
        have := (h4 i (Finset.mem_range.1 hi)).1; unfold shown; omega
    _ ≤ 140 := by simp; omega
variable (v : R.G.View)
theorem mu_eq {k} (h : k < n) (q) : (pointsOf R L v).μ k q = R.π.point (fun U => ((bitsOf (R.K.ofSet "pingo/coin-draw" (List.ofFn v.pid) U)
    (64 * ((94 + Γ.row.nE + (maskedPlaces Γ).idxOf q) * wide n) + k)).toNat : R.τ.E)) R.K.j := by
  show R.π.point (fun U => up _ ((R.drawn L (R.ofGroup L _ _ (group L U))).mask _ q)) _ = _
  simp only [Ctx.ofGroup, Rig.drawn, len c, att_val c h, up_toNat]
  congr; funext U; congr 3; unfold wide; ring
theorem fair_eq {k} (h : k < n) (i) : (pointsOf R L v).x k (.inl i) = R.π.point (fun U =>
    ((bitsOf (R.K.ofSet "pingo/coin-draw" (List.ofFn v.pid) U) (64 * (fairAt i * wide n) + k)).toNat : R.τ.E)) R.K.j := by
  show R.π.point (fun U => up _ ((R.drawn L (R.ofGroup L _ _ (group L U))).fair _ i)) _ = _
  simp only [Ctx.ofGroup, Rig.drawn, len c, att_val c h, up_toNat]
  congr; funext U; congr 3; unfold wide; ring
theorem bits_eq {k} (h : k < n) (a : Slot Γ) (l) : (pointsOf R L v).x k (.inr (a, l)) = R.π.point (without (Γ.seat R.K.j (k / R.K.size % turnsOf p.d) a) fun U =>
    ((R.K.bit (List.ofFn v.pid) (k / R.K.size) (k % R.K.size) a l U).toNat : R.τ.E)) R.K.j := by
  show R.π.point (without (L.act _ a) fun U => (((R.table L).bits v.pid (group L U) _ a l).toNat : R.τ.E)) _ = _
  rw [c.lays.2.2 _ (att_mem c h)]
  simp only [Rig.table, Ctx.ofGroup, att_val c h, Signer.bit]
omit v in
theorem top_lt {i} (hi : i < Engine.levels (batch Γ n)) : i < R.G.top := by
  have card : n ≤ @Fintype.card R.G.Att R.G.att :=
    (Fintype.card_fin n).symm.trans_le (@Fintype.card_le_of_injective _ _ _ R.G.att (Fin.castLE c.most) (Fin.castLE_injective _))
  have mono (a b k : ℕ) (h : a ≤ b) : Engine.levels (k * a + 1) ≤ Engine.levels (k * b + 1) :=
    Nat.clog_mono_right _ (Nat.succ_le_succ (Nat.mul_le_mul_left _ h))
  exact hi.trans_le (mono _ _ _ card)
theorem level_eq {i m} (hi : i < Engine.levels (batch Γ n)) (hm : m < 14) : (mine R L v).level (i + 1) (m + 1) = R.π.point (fun U =>
    R.τ.get (read (R.K.ofSet "pingo/coin-draw" (List.ofFn v.pid) U) (8 * (rowsBelow Γ 26 * wide n + 4 * offset Γ n i + 4 * m)) 32)) R.K.j := by
  have top := top_lt c hi
  have en {β : Type} [Zero β] {k : ℕ} (t : Fin k → β) (i) (h : i < k) : Engine.entry t i = t ⟨i, h⟩ := dif_pos h
  have e0 : (mine R L v).level (i + 1) (m + 1) = R.π.point (fun U => Engine.entry (Engine.entry
    ((R.table L).draw v.pid (group L U)).level (i + 1 - 1)) (m + 1 - 1)) R.K.j := rfl
  rw [e0]
  refine congrArg (R.π.point · R.K.j) (funext fun U => ?_)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, en _ i top, en _ m hm]
  have e : ∀ f, (R.drawn L f).level ⟨i, top⟩ ⟨m, hm⟩ = R.τ.get (read f (8 * ((L.atts.length + 63) / 64) * (94 + Γ.row.nE + (maskedPlaces Γ).length) +
    32 * (∑ k ∈ Finset.range i, shown Γ L.atts.length (k + 1) + m)) 32) := fun _ => rfl
  refine (e _).trans ?_
  rw [Ctx.ofGroup, len c, below_all]
  refine congrArg (fun x => R.τ.get (read _ x 32)) ?_
  unfold wide offset; ring
end Sn

end Refine.PingoHelped.Eng
