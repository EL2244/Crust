import Refine.MoulinHelped.Core.Proof.Shamir.SpecRead
/-! # Fit::open -/
noncomputable section
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core
variable [X : moulin_core.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

/-- open computes FitL.open. -/
@[step] theorem points_Fit_open_spec (L : Laws I m) (F' : shamir.Fit F) (FL : FitL (ZMod m)) (hF : FitIs L F' FL)
    (rows : Slice F) (hg : Goods L rows.val) (hs : 0 < F'.parties.val) (hso : F'.parties.val + F'.opens.val ≤ Usize.max)
    (h64 : 64 * F'.parties.val ≤ Usize.max)
    (hr : rows.val.length = rows.val.length / F'.parties.val * F'.parties.val) (hc : rows.val.length < 2 ^ 32)
    (hm : rows.val.length * F'.weights.val.length ≤ Usize.max) :
    shamir.Fit.open I F' rows ⦃ o => (o.map fun v => v.val.map L.val) = FL.open (rows.val.map L.val) ∧
      ∀ v ∈ o, Goods L v.val ⦄ := by
  unfold shamir.Fit.open
  refine spec_bind (points_Fit_read_spec L F' FL hF rows hg hs hso h64 hr hc hm) ?_
  rintro ⟨opened, misfit⟩ ⟨h1, h2, h3⟩
  cases misfit with
  | none =>
    have e : FL.open (rows.val.map L.val) = some (FL.read (rows.val.map L.val)).1 := by
      simp only [FitL.open, ← h3, Option.map_none, if_true]
    simp only [core.option.Option.is_none]
    refine ⟨by rw [e, ← h2]; rfl, fun v hv => ?_⟩
    simp only [Option.mem_def, Option.some.injEq] at hv
    exact hv ▸ h1
  | some k =>
    have e : FL.open (rows.val.map L.val) = none := by
      simp only [FitL.open, ← h3, Option.map_some, reduceCtorEq, if_false]
    simp only [core.option.Option.is_none, secret.Secret.new, core.mem.drop, bind_tc_ok]
    exact ⟨by rw [e]; rfl, fun v hv => by simp at hv⟩

end Refine.Helped
