import Refine.MoulinMajorityFull.Proof.PackedShapeCalls
import Refine.MoulinMajorityFull.Proof.PointsSpecMixAll
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
import Rust.MoulinMajorityFull.Funs.PackedGiven
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset Refine.MoulinMajorityFull
variable {K : Type} [_root_.Field K]

def pointsUpTo (tab : List K) (c w f place first : ℕ) (vals : List K) (p : ℕ) : List K :=
  ((List.range p).filter fun i => f ≤ turnPlace c place (first + i)).map fun i =>
    weighL ((vals.drop (w * i)).take w) ((tab.drop (w * (c * ((first + i) % c) + place))).take w)
theorem pointsUpTo_succ (tab : List K) (c w f place first : ℕ) (vals : List K) (p : ℕ) :
    pointsUpTo tab c w f place first vals (p + 1) = pointsUpTo tab c w f place first vals p ++
      if f ≤ turnPlace c place (first + p) then
        [weighL ((vals.drop (w * p)).take w) ((tab.drop (w * (c * ((first + p) % c) + place))).take w)] else [] := by
  unfold pointsUpTo
  rw [List.range_succ, List.filter_append, List.map_append]
  split <;> simp [*]

theorem dotOf_weighL {F : Type} {m : ℕ} [Fact m.Prime] (val : F → ZMod m) (a b : List F) :
    dotOf val a b = weighL (a.map val) (b.map val) := by
  rw [weighL_eq]; simp [dotOf]

variable [X : Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit [X : Rust.Ext] in
theorem points_loop_spec (L : Laws I m) (T : packed.given.GivenTable F) (place first : Usize)
    (values : Slice F) (out : alloc.vec.Vec F) (hT : Goods L T.weights.val) (hv : Goods L values.val)
    (ho : Goods L out.val) (hc : 0 < T.count.val) (hp : place.val < T.count.val) (hw : 0 < T.width.val)
    (hlen : T.width.val * (T.count.val * T.count.val) ≤ T.weights.val.length) (hm : T.count.val ≤ 256)
    (hwm : T.width.val ≤ 256) (n : Usize) (hn : T.width.val * n.val ≤ values.val.length)
    (hb : first.val + values.val.length + out.val.length ≤ Usize.max) :
    packed.given.GivenTable.points_loop I T ⟨0#usize, n⟩ T.count T.f T.weights place first values out ⦃ r =>
      Goods L r.val ∧ r.val.map L.val = out.val.map L.val ++
        pointsUpTo (T.weights.val.map L.val) T.count.val T.width.val T.f.val place.val first.val (values.val.map L.val) n.val ⦄ := by
  unfold packed.given.GivenTable.points_loop
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec F) => Goods L r.val ∧ r.val.length ≤ out.val.length + p ∧
    r.val.map L.val = out.val.map L.val ++
      pointsUpTo (T.weights.val.map L.val) T.count.val T.width.val T.f.val place.val first.val (values.val.map L.val) p)
    _ _ _ _ (by simp) ⟨ho, by simp, by simp [pointsUpTo]⟩ ?_ ?_
  · intro i it it' r hi en ⟨I1, I2, I3⟩
    have hin : i.val < n.val := hi
    have hwi : T.width.val * (i.val + 1) ≤ values.val.length := (Nat.mul_le_mul_left _ hin).trans hn
    have hwi' : T.width.val * i.val + T.width.val ≤ values.val.length := by rw [Nat.mul_add, Nat.mul_one] at hwi; exact hwi
    have hvlm : values.val.length ≤ Usize.max := by scalar_tac
    have hiv : i.val ≤ values.val.length := by
      have : i.val + 1 ≤ T.width.val * (i.val + 1) := Nat.le_mul_of_pos_left _ hw
      omega
    simp only [packed.given.GivenTable.points_loop.body, en, bind_tc_ok]
    step as ⟨g, hg⟩
    step with is_zero_party_spec T.count T.f place g hc (by scalar_tac) as ⟨b, hb'⟩
    split
    · rename_i hz
      have hz' : turnPlace T.count.val place.val g.val < T.f.val := by simpa [hb'] using hz
      refine ⟨_, rfl, I1, by omega, ?_⟩
      rw [I3, pointsUpTo_succ, if_neg (by rw [← hg]; omega)]; simp
    · rename_i hz
      have hz' : ¬ turnPlace T.count.val place.val g.val < T.f.val := by simpa [hb'] using hz
      have hgm := Nat.mod_lt g.val hc
      have hcg : T.count.val * (g.val % T.count.val) + place.val + 1 ≤ T.count.val * T.count.val := by
        have : T.count.val * (g.val % T.count.val + 1) ≤ T.count.val * T.count.val := Nat.mul_le_mul_left _ hgm
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have hat : T.width.val * (T.count.val * (g.val % T.count.val) + place.val) + T.width.val ≤ T.weights.val.length := by
        have := Nat.mul_le_mul_left T.width.val hcg
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      step as ⟨i3, hi3⟩
      have : T.count.val * i3.val ≤ Usize.max := by rw [hi3]; scalar_tac
      step as ⟨i4, hi4⟩
      have : i4.val + place.val ≤ Usize.max := by rw [hi4, hi3]; scalar_tac
      step as ⟨i5, hi5⟩
      have : T.width.val * i5.val ≤ Usize.max := by rw [hi5, hi4, hi3]; scalar_tac
      step as ⟨at1, hat1⟩
      have : T.width.val * i.val ≤ Usize.max := by omega
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      have : i7.val + T.width.val ≤ Usize.max := by rw [hi7]; omega
      step as ⟨i8, hi8⟩
      step as ⟨s, hs⟩
      have : at1.val + T.width.val ≤ Usize.max := by rw [hat1, hi5, hi4, hi3]; scalar_tac
      step as ⟨i9, hi9⟩
      step as ⟨s1, hs1⟩
      have gs : ∀ x ∈ s.val, L.good x := fun x hx => hv x (by rw [hs] at hx; simp [List.slice] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx))
      have gs1 : ∀ x ∈ s1.val, L.good x := fun x hx => hT x (by rw [hs1] at hx; simp [List.slice] at hx; exact List.mem_of_mem_drop (List.mem_of_mem_take hx))
      have hsl : s.val.length = T.width.val := by rw [hs]; simp [List.slice, hi8, hi7, hi6]; omega
      step with L.dot s s1 gs gs1 (by rw [hsl]; omega) as ⟨t, gt, et⟩
      have hnv : n.val ≤ values.val.length := le_trans (Nat.le_mul_of_pos_left _ hw) hn
      have hrl : r.val.length < Usize.max := by omega
      step as ⟨r', er'⟩
      refine ⟨_, rfl, ?_, by rw [er', List.length_append, List.length_singleton]; omega, ?_⟩
      · intro x hx; rw [er', List.mem_append] at hx
        rcases hx with hx | hx
        · exact I1 x hx
        · simp at hx; exact hx ▸ gt
      · rw [er', List.map_append, I3, pointsUpTo_succ, if_pos (by rw [← hg]; omega), List.append_assoc]
        simp only [List.map_cons, List.map_nil]
        have hsv : s.val = (values.val.drop (T.width.val * i.val)).take T.width.val := by
          rw [hs, List.slice, hi6, hi8, hi7, Nat.add_sub_cancel_left]
        have hs1v : s1.val = (T.weights.val.drop (T.width.val * (T.count.val * ((first.val + i.val) % T.count.val) +
            place.val))).take T.width.val := by
          rw [hs1, List.slice, hi9, Nat.add_sub_cancel_left, hat1, hi5, hi4, hi3, hg]
        rw [et, dotOf_weighL, hsv, hs1v, List.map_take, List.map_drop, List.map_take, List.map_drop]
  · intro it it' r en ⟨I1, I2, I3⟩
    simp only [packed.given.GivenTable.points_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I1, I3⟩
end Refine.MoulinMajorityFull.Packed
