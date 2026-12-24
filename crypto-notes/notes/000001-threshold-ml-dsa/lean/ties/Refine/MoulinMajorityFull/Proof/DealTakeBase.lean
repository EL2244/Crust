import Refine.MoulinMajorityFull.Proof.DealTakeHeld
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Bits
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

section
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

def dealsOf (t : MoulinMajority.Task G) (b : Bool) (me : ℕ) (k : ℕ) : Bool :=
  decide (k < dealersEnd t ∧ inSide t (dealSide t b) me ∧ k ≠ me ∧ me ∉ seededOf t (dealSide t b) k)

def dealDraw (H : Here G) (w : String) (b : Bool) (m k g : ℕ) : ZMod m :=
  ((runStream H.l.task H.runs H.l.party w (placeParty H.l.task k H.l.party) H.l.party (dealMore b (m == q))).draw m g : ZMod m)

def heldFin (L : Laws I m) (H : Here G) (b : Bool) (bits me size start length : ℕ) (got : Bytes) (own : List F)
    (k g : ℕ) : ZMod m :=
  heldRow L bits me (dealsOf H.l.task b me) size start length got own k g +
    (if k ≠ me ∧ !dealsOf H.l.task b me k then dealDraw H "point" b m k g else 0) -
    (if k ≠ me ∧ dealsOf H.l.task b me k then dealDraw H "deal" b m k g else 0)

omit X in
theorem pts_usize_big : 4294967295 ≤ Usize.max := by scalar_tac

omit X in
theorem pts_lenAll_take (l : List wire.Vector) (n : ℕ) : lenAll (l.take n) ≤ lenAll l := by
  rw [lenAll, lenAll, List.map_take]
  exact List.Sublist.sum_le_sum (List.take_sublist _ _) (by simp)

def dealVec (m : ℕ) : ℕ := if m = Moulin.P then 0 else 1
def dealSize (t : MoulinMajority.Task G) (b : Bool) : ℕ := Form.size (dealForm t b)
def dealStart (t : MoulinMajority.Task G) (b : Bool) (m : ℕ) : ℕ := if m = Moulin.P then 0 else Form.size [(false, ceilDiv (t.plan.count t b).1 t.width)]
def dealLength (t : MoulinMajority.Task G) (b : Bool) (m : ℕ) : ℕ := Form.size [(decide (m = q), ceilDiv (dealCount t b m) t.width)]

omit X in
theorem pts_width_two (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) : 2 ≤ t.width := by
  have h1 := olds_length_ge ok ht
  have hf := (f_bounds ok ht).1
  have hd : t.dealers.length = dealersEnd t := by
    rw [dealers_eq, List.length_take]; exact min_eq_left (dealersEnd_le t)
  rw [Task.width, hd]; cases t <;> simp only [dealersEnd] <;> omega

omit X in
theorem pts_per_small {c w : ℕ} (hc : c ≤ 4194302) (hw : 2 ≤ w) : ceilDiv c w ≤ 2097152 := by
  unfold ceilDiv; exact Nat.div_le_of_le_mul (by omega)

omit X in
theorem pts_olds_le (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) : Finset.card t.parties ≤ 128 := by
  have := Finset.card_le_card_of_injOn (s := t.parties) (t := Finset.Icc 1 128) G.point (fun j _ => by simpa using point_le hG j)
    ((point_injOn hG t.committee).mono (by simpa using old_subset ht))
  simpa using this

end
end Refine.MoulinMajorityFull
