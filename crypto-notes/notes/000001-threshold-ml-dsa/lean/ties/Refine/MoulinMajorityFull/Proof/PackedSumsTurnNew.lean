import Refine.MoulinMajorityFull.Proof.PackedSumsTurn
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

structure TurnIs (L : Laws I m) (seats others : List U8) (tl : List U8) (own : ZMod m) («at» : List F) (tn : packed.sums.Turn F) : Prop where
  fixing : tn.fixing.val.map (·.val) = (List.range others.length).filter (fun k => decide (others.getD k 0#u8 ∉ tl))
  parties_at : tn.parties_at.val.map (·.val) = tl.map (fun x => if x ∈ seats then seats.idxOf x else seats.length)
  told_at : tn.told_at.val.map (·.val) = tl.map (fun x => if x ∈ others then others.idxOf x else others.length)
  own_good : Goods L tn.to_own.val
  own_val : tn.to_own.val.map L.val = lagrL ((others.filter (fun x => decide (x ∉ tl))).map (fun x => ((x.val : ℕ) : ZMod m))) own
  told_good : ∀ v ∈ tn.to_told.val, Goods L v.val
  told_val : tn.to_told.val.map (fun v => v.val.map L.val) =
    tl.map (fun x => lagrL ((others.filter (fun x => decide (x ∉ tl))).map (fun x => ((x.val : ℕ) : ZMod m))) ((x.val : ℕ) : ZMod m))
  at_good : ∀ v ∈ tn.to_at.val, Goods L v.val
  at_val : tn.to_at.val.map (fun v => v.val.map L.val) =
    «at».map (fun x => lagrL ((others.filter (fun x => decide (x ∉ tl))).map (fun x => ((x.val : ℕ) : ZMod m))) (L.val x))

theorem turn_new_spec (L : Laws I m) (seats others : Slice U8) (hsn : seats.val.Nodup) (hon : others.val.Nodup)
    (degree : Usize) (dealer : U8) (g0 : Usize) (own : F) (hown : L.good own) («at» : Slice F) (ha : ∀ x ∈ «at».val, L.good x)
    (hdeg : degree.val + 1 ≤ Usize.max) (hg0 : g0.val + seats.val.length ≤ Usize.max) :
    packed.sums.Turn.new I seats others degree dealer g0 own «at» ⦃ tn =>
      TurnIs L seats.val others.val (toldB seats.val degree.val g0.val dealer) (L.val own) «at».val tn ⦄ := by
  unfold packed.sums.Turn.new
  step with sums_told_spec seats degree dealer g0 hdeg hg0 as ⟨tl, htl⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with turn_fix_spec others tl i i1 as ⟨fx, fd, hfx, hfd⟩
  step with points_numbers_spec L (alloc.vec.Vec.deref fd) as ⟨pts, hp1, hp2⟩
  step with turn_told_spec L seats others hsn hon tl pts hp1 _ _ _ as ⟨tt, sa, ta, h1, h2, h3, h4⟩
  step with turn_at_spec L «at» ha pts hp1 _ as ⟨tat, h5, h6⟩
  step with points_lagrange_spec L (alloc.vec.Vec.deref pts) (by rw [Check.deref_val]; exact hp1) own hown as ⟨tow, h7, h8⟩
  have hP : pts.val.map L.val = (others.val.filter (fun x => decide (x ∉ tl.val))).map (fun x => ((x.val : ℕ) : ZMod m)) := by
    rw [hp2, Check.deref_val, hfd]; simp [numL]
  refine ⟨?_, ?_, ?_, h7, ?_, h1, ?_, h5, ?_⟩
  · rw [hfx, htl]
  · rw [h3, htl]
  · rw [h4, htl]
  · rw [h8, Check.deref_val, hP, htl]
  · rw [h2, hP, htl]
  · rw [h6, hP, htl]
end Refine.MoulinMajorityFull.Packed
