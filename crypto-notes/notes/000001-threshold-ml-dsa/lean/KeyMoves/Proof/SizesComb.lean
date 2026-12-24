import KeyMoves.Proof.SizesCount

/-! # The maps on products of check rings exist and meet the premises -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {ι : Type}

section Across
variable {A M N : ι → Type} [∀ i, CommRing (A i)] [∀ i, AddCommGroup (M i)] [∀ i, Module (A i) (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module (A i) (N i)]
/-- Linear maps in each factor give one map over the product of the rings. -/
def along (f : ∀ i, M i →ₗ[A i] N i) : (∀ i, M i) →ₗ[∀ i, A i] ∀ i, N i where
  toFun x i := f i (x i)
  map_add' x y := funext fun i => (f i).map_add (x i) (y i)
  map_smul' a x := funext fun i => (f i).map_smul (a i) (x i)
@[inherit_doc along] def across {W : Type} (f : ∀ i, (W → M i) →ₗ[A i] N i) : (W → ∀ i, M i) →ₗ[∀ i, A i] ∀ i, N i where
  toFun x i := f i fun h => x h i
  map_add' x y := funext fun i => (f i).map_add (fun h => x h i) fun h => y h i
  map_smul' a x := funext fun i => (f i).map_smul (a i) fun h => x h i
end Across

namespace Check
variable (c : Check)
/-- A weighted sum of the elements. -/
def sumL (ω : Fin c.m → c.Λ) : c.V →ₗ[c.A] c.Λ where
  toFun v := ∑ l, ω l * c.row v l
  map_add' x y := by simp [row, mul_add, sum_add_distrib]
  map_smul' a x := by simp [row, smul_sum]
/-- The layouts in one check ring. -/
def glueL (w : ℕ) : (Fin w → c.V) →ₗ[c.A] c.V := LinearMap.pi fun φ => (layL c.A).comp (LinearMap.compLeft (LinearMap.proj φ) _)
@[inherit_doc glueL] def cutL {w : ℕ} (h : Fin w) : c.V →ₗ[c.A] c.V := LinearMap.pi fun φ => (groupsL c.A h).comp (LinearMap.proj φ)
@[inherit_doc glueL] def coinL (w : ℕ) : (Fin w → c.Λ) →ₗ[c.A] c.Λ :=
  c.basis.equivFun.symm.toLinearMap.comp ((layL c.A).comp (LinearMap.compLeft c.basis.equivFun.toLinearMap _))
end Check

variable [Fintype ι] (c : ι → Check) (X Prof Name : Type) [AddCommGroup X] [Fintype X]
/-- The maps that `Rings.Reads` states, among them `Comb` and the deal of specs/moulin-majority-ahead.md. -/
def ringsOf (room : ℕ) : Rings (sorts c X Prof Name) :=
  let glue (w : ℕ) : (Fin w → (sorts c X Prof Name).V) →ₗ[(sorts c X Prof Name).A] (sorts c X Prof Name).V := across fun i => (c i).glueL w
  let coin (w : ℕ) : (Fin w → (sorts c X Prof Name).B) →ₗ[(sorts c X Prof Name).A] (sorts c X Prof Name).B := across fun i => (c i).coinL w
  { pt j i := (c i).pt j, room, inv := Ring.inverse
    comb γ := along fun i => (c i).sumL fun l => γ i ^ (l.val + 1)
    weigh α := along fun i => (c i).sumL fun l => (α.1 i).1 ((c i).pair l).1 * (α.1 i).2 ((c i).pair l).2
    glue, joinCoin := coin
    cut _ := LinearMap.pi fun h => along fun i => (c i).cutL h
    joinCell w := ((glue w).comp (LinearMap.compLeft (LinearMap.fst ..) _)).prod ((coin w).comp (LinearMap.compLeft (LinearMap.snd ..) _)) }
theorem reads_ringsOf (room : ℕ) : (ringsOf c X Prof Name room).Reads where
  pt _ _ := rfl
  inv := rfl
  comb _ _ _ := rfl
  weigh _ _ _ := rfl
  glue _ x i φ := laid_lay (x · i φ)
  cut _ _ _ _ _ _ := rfl
  joinCoin w x i := by
    have : (ringsOf c X Prof Name room).joinCoin w x i = (c i).basis.equivFun.symm (lay fun h => (c i).basis.equivFun (x h i)) := rfl
    rw [this, LinearEquiv.apply_symm_apply]; exact laid_lay _
  joinCell _ _ := rfl

theorem le_rate (a : Check → ℕ) (i : ι) : (a (c i) : ℝ) / (c i).k ≤ rate c a :=
  single_le_sum (f := fun i => (a (c i) : ℝ) / (c i).k) (fun _ _ => by positivity) (mem_univ i)
variable {c X Prof Name}
namespace Rings.Reads
variable {R : Rings (sorts c X Prof Name)} (h : R.Reads)
include h
theorem parts (w) (hw : 0 < w) (v) : R.glue w (R.cut w v) = v := funext fun i => funext fun φ => by
  have := h.glue w (R.cut w v) i φ
  rw [show (fun t => R.cut w v t i φ) = groups w (v i φ) from funext fun t => funext fun a => h.cut w v t i φ a] at this
  exact this.groups hw
theorem coins (w) (hw : 0 < w) : Surjective (R.joinCoin w) := fun y => by
  refine ⟨fun t i => (c i).basis.equivFun.symm (groups w ((c i).basis.equivFun (y i)) t), funext fun i => (c i).basis.equivFun.injective ?_⟩
  have := h.joinCoin w (fun t i => (c i).basis.equivFun.symm (groups w ((c i).basis.equivFun (y i)) t)) i
  simp only [LinearEquiv.apply_symm_apply] at this
  exact this.groups hw
theorem cells (w) (hw : 0 < w) : Surjective (R.joinCell w) := fun y => by
  obtain ⟨x, hx⟩ := h.coins w hw y.2
  exact ⟨fun t => (R.cut w y.1 t, x t), by rw [h.joinCell, h.parts w hw, hx]⟩
omit h in
theorem share_at (i : ι) (p : (c i).Λ → Prop) : share (sorts c X Prof Name).B (fun γ => p (γ i)) = share (c i).Λ p :=
  share_onto' (Pi.evalAddMonoidHom (fun i => (c i).Λ) i) (surjective_eval i) p
variable (ok : ∀ i, (c i).Ok R.room)
include ok
theorem comb_rare (v) (hv : v ≠ 0) (b) : share (sorts c X Prof Name).B (fun γ => R.comb γ v = b) ≤ rate c Check.m := by
  obtain ⟨i, hi⟩ := ne_iff.1 hv
  have := share_at (X := X) (Prof := Prof) (Name := Name) i fun γ => ∑ l : Fin (c i).m, γ ^ (l.val + 1) * (c i).row (v i) l = b i
  refine (share_mono fun γ e => ?_).trans (this.trans_le (((c i).powers_rare ((c i).row_ne (ok i) hi) _).trans (le_rate c Check.m i)))
  rw [← h.comb, e]
theorem weigh_rare (v) (hv : v ≠ 0) : share (sorts c X Prof Name).S (fun α => R.weigh α v = 0) ≤ rate c fun _ => 2 := by
  obtain ⟨i, hi⟩ := ne_iff.1 hv
  have := share_onto' (X := (sorts c X Prof Name).S)
    ((Pi.evalAddMonoidHom (fun i => (Fin (c i).side → (c i).Λ) × (Fin (c i).side → (c i).Λ)) i).comp (AddMonoidHom.fst _ X))
    ((surjective_eval i).comp Prod.fst_surjective) fun α => ∑ l, α.1 ((c i).pair l).1 * α.2 ((c i).pair l).2 * (c i).row (v i) l = 0
  refine (share_mono fun α e => ?_).trans (this.trans_le (((c i).weights_rare ((c i).row_ne (ok i) hi)).trans (le_rate c (fun _ => 2) i)))
  exact (h.weigh α v i).symm.trans (congrFun e i)
theorem meets : R.Ok (rate c Check.m) (rate c fun _ => 2) (rate c fun _ => 1) := by
  have pos (a : Check → ℕ) : 0 ≤ rate c a := sum_nonneg fun _ _ => by positivity
  refine ⟨⟨pos _, pos _, pos _⟩, funext fun i => (h.pt 0 i).trans (ok i).zero, fun a ha b hb ne => ?_, h.cells, h.coins, h.parts,
    h.comb_rare ok, h.weigh_rare ok, fun z hz y => ?_⟩
  · rw [h.inv]
    exact Ring.inverse_mul_cancel _ (Pi.isUnit_iff.2 fun i => by rw [Pi.sub_apply, h.pt, h.pt]; exact (ok i).units a ha b hb ne)
  · obtain ⟨i, hi⟩ := ne_iff.1 hz
    have := share_at (X := X) (Prof := Prof) (Name := Name) i fun b => b * z i = y i
    exact (share_mono fun b e => congrFun e i).trans (this.trans_le (((c i).blind_rare hi _).trans (le_rate c (fun _ => 1) i)))
end Rings.Reads

theorem combSound : CombSound := fun _ _ c X Prof Name _ _ room ok =>
  ⟨⟨ringsOf c X Prof Name room, reads_ringsOf c X Prof Name room, rfl⟩, fun _ h e => h.meets (e ▸ ok)⟩

end KeyMoves
