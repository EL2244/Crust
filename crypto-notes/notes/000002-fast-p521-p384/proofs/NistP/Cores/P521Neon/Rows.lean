-- Split by tools-kernel/intree.py.
import NistP.Kernel.For.ArmLift
import NistP.Arith.LanesPlan
import NistP.Cores.Common.Spec
import NistP.Word.Embed
import NistP.Cores.P521Neon.RowsData
import NistP.Cores.P521Neon.Rowsx0
/-! # P-521 in NEON lanes: elements as halves of ten words, and the look-up of sixteen rows -/
namespace NistP.Cores.P521Neon
open Isa NistP.Arith NistP.Arith.Lanes NistP.Arith.Net NistP.Word Isa.Word

section
variable {n k : Nat} {top : Int} (h : rowsOk n k top = true) (y : List W)
end

theorem select_eval (F : Calls) (y : List W) {i u : Nat} (hi : i < 16) (hu : u < 40) :
    ((select 40).eval F y).getD (40 * i + u) 0 = y.getD (40 * ((y.getD (1280 + i) 0).toNat % 32) + u) 0 :=
  select_eval' 40 (by cert_decide) F y hi hu
    ((by cert_decide : ∀ i < 16, ∀ u < 40, (select 40).outs[40 * i + u]? = some (.n (32 * 40 + 16 + (40 + 1) * i + 1 + u))) i hi u hu)

theorem look_meets (F : Calls) : Meets params521.p (rows 64 16) (rows 32 0) ((select 40).eval F) Look := by
  have hi : rowsOk 64 16 31 = true := by cert_decide
  have ho : rowsOk 32 0 31 = true := by cert_decide
  intro y hy
  have sel := fun i u => @select_eval F y i u
  generalize (select 40).eval F y = z at sel
  obtain ⟨h1, h2⟩ := (rows_inRange hi y).1 hy
  have lt : ∀ i < 16, (y.getD (1280 + i) 0).toNat < 32 := fun i h => by
    have : ((y.getD (1280 + i) 0).toNat : Int) ≤ 31 := h2 i h
    omega
  have e : ∀ i < 16, ∀ c < 2, ∀ u < 20, z.getD (20 * (2 * i + c) + u) 0 =
      y.getD (20 * (2 * (y.getD (1280 + i) 0).toNat + c) + u) 0 := fun i h c hc u hu => by
    rw [show 20 * (2 * i + c) + u = 40 * i + (20 * c + u) by omega, sel _ _ h (by omega), Nat.mod_eq_of_lt (lt i h)]
    exact congrArg (y.getD · 0) (by omega)
  refine ⟨(rows_inRange ho _).2 ⟨fun j hj => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun i h => ?_⟩
  · have := lt (j / 2) (by omega)
    rw [show j = 2 * (j / 2) + j % 2 by omega]
    exact (row_congr (e _ (by omega) _ (by omega))).1 (h1 _ (by omega))
  · have := lt i h
    have big : 32 < params521.p := by decide +kernel
    have e0 := rows_idx hi y params521.p h
    simp only [Nat.reduceMul] at e0
    rw [e0, ZMod.val_natCast_of_lt (this.trans big)]
    refine ⟨this, fun c hc => ?_⟩
    rw [rows_el ho _ _ (by omega), rows_el hi _ _ (by omega), (row_congr (e i h c hc)).2]

end NistP.Cores.P521Neon
