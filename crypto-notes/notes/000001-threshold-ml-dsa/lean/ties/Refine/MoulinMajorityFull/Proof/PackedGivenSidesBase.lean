import Refine.MoulinMajorityFull.Proof.PackedGivenGaveDefs
import Refine.MoulinMajorityFull.Proof.PackedShapeUnits
import Refine.MoulinMajorityFull.Proof.WireBits
open Moulin MoulinMajority.Check
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset MoulinMajority Refine.MoulinMajorityFull

def addTo (a b : List Fp × List Fp × List Fp) : List Fp × List Fp × List Fp :=
  (a.1 ++ b.1, a.2.1 ++ b.2.1, a.2.2 ++ b.2.2)

theorem sidesL_take_succ (k : ℕ) (shows : List Reveal) (xs : List (List Fp)) (p : ℕ)
    (hp : p < shows.length) (hx : p < xs.length) :
    sidesL k (shows.take (p + 1)) (xs.take (p + 1)) = addTo (sidesL k (shows.take p) (xs.take p)) (contrib k (shows[p]).kind xs[p]) := by
  unfold sidesL
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hx]
  simp only [Option.toList_some]
  rw [List.zip_append (by simp; omega), List.map_append, List.foldl_append]
  simp [addTo]

theorem rootedL_take_succ (shows : List Reveal) (xs : List (List Fp)) (p : ℕ)
    (hp : p < shows.length) (hx : p < xs.length) :
    rootedL (shows.take (p + 1)) (xs.take (p + 1)) ↔ rootedL (shows.take p) (xs.take p) ∧
      ((shows[p]).kind = .Square → firstBad xs[p] = none) := by
  unfold rootedL
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hx]
  simp only [Option.toList_some]
  rw [List.zip_append (by simp; omega)]
  simp [or_imp, forall_and]

theorem unitPlace_inv {k y : ℕ} (hk : 0 < k) (hc : 0 < ceilDiv 256 k) :
    let c := ceilDiv 256 k; let q := y % (c * k)
    unitPlace k (c * k * (y / (c * k)) + (c * (q % k) + q / k)) = y := by
  intro c q
  have hck : 0 < c * k := Nat.mul_pos hc hk
  have hq : q < c * k := Nat.mod_lt _ hck
  have hqk : q / k < c := by rw [Nat.div_lt_iff_lt_mul hk]; exact hq
  have hp : c * (q % k) + q / k < c * k := by
    have := Nat.mod_lt q hk
    have : c * (q % k + 1) ≤ c * k := Nat.mul_le_mul_left _ this
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  unfold unitPlace
  simp only []
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  have e1 : (c * (q % k) + q / k) % c = q / k := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqk]
  have e2 : (c * (q % k) + q / k) / c = q % k := by
    rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hqk, Nat.add_zero]
  rw [e1, e2]
  have := Nat.div_add_mod y (c * k)
  have := Nat.div_add_mod q k
  omega

theorem mix_units_list (k : Usize) (x : Slice field.Fp) (hk : 2 ≤ k.val) (hk' : k.val ≤ 256)
    (hx : x.val.length % (ceilDiv 256 k.val * k.val) = 0) (r : List field.Fp) (hrl : r.length = x.val.length)
    (hr : ∀ U p, U < x.val.length / (ceilDiv 256 k.val * k.val) → p < ceilDiv 256 k.val * k.val →
        fpAt r (unitPlace k.val (ceilDiv 256 k.val * k.val * U + p)) =
          if p < 256 then 1 * Packed.mix (fun v => fpAt x.val (unitPlace k.val (ceilDiv 256 k.val * k.val * U + v))) p
          else fpAt x.val (unitPlace k.val (ceilDiv 256 k.val * k.val * U + p))) :
    r.map fpOf = mixUnitsL k.val (x.val.map fpOf) := by
  have hc : 0 < ceilDiv 256 k.val := by
    unfold ceilDiv; exact Nat.div_pos (by omega) (by omega)
  apply List.ext_getElem (by simp [mixUnitsL, hrl])
  intro y h1 h2
  have hy : y < x.val.length := by simpa [hrl] using h1
  have hck : 0 < ceilDiv 256 k.val * k.val := Nat.mul_pos hc (by omega)
  set c := ceilDiv 256 k.val
  set q := y % (c * k.val)
  set p := c * (q % k.val) + q / k.val
  have hp : p < c * k.val := by
    have := Nat.mod_lt q (show 0 < k.val by omega)
    have hq : q < c * k.val := Nat.mod_lt _ hck
    have hqk : q / k.val < c := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hq
    have : c * (q % k.val + 1) ≤ c * k.val := Nat.mul_le_mul_left _ this
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hU : y / (c * k.val) < x.val.length / (c * k.val) := by
    apply Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero hx) hy
  have e := hr _ _ hU hp
  rw [unitPlace_inv (k := k.val) (y := y) (by omega) hc] at e
  simp only [mixUnitsL, List.getElem_map, List.getElem_range, List.length_map]
  have : fpOf r[y] = fpAt r y := by simp [fpAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show y < r.length by omega)]
  rw [this, e, one_mul]
  rfl

def SidesIs (sides : Std.Array (alloc.vec.Vec field.Fp) 3#usize) (S : List Fp × List Fp × List Fp) : Prop :=
  sides.val.map (fun v => v.val.map fpOf) = [S.1, S.2.1, S.2.2] ∧ ∀ v ∈ sides.val, ∀ w ∈ v.val, FpOk w

theorem sidesIs_set {sides : Std.Array (alloc.vec.Vec field.Fp) 3#usize} {S : List Fp × List Fp × List Fp}
    (h : SidesIs sides S) (d : ℕ) (hd : d < 3) (v : alloc.vec.Vec field.Fp) (new : List Fp)
    (hv : v.val.map fpOf = ([S.1, S.2.1, S.2.2].getD d []) ++ new) (gv : ∀ w ∈ v.val, FpOk w) (i : Usize) (hi : i.val = d) :
    SidesIs (sides.set i v) (addTo S (if d = 0 then (new, [], []) else if d = 1 then ([], new, []) else ([], [], new))) := by
  obtain ⟨h1, h2⟩ := h
  have hl : sides.val.length = 3 := sides.property
  refine ⟨?_, ?_⟩
  · rw [Std.Array.set_val_eq, List.map_set, h1, hi]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp_all [addTo]
  · intro u hu w hw
    rw [Std.Array.set_val_eq] at hu
    rcases List.mem_or_eq_of_mem_set hu with hu | hu
    · exact h2 u hu w hw
    · exact gv w (hu ▸ hw)

theorem contrib_len (k : ℕ) (kind : Kind) (x : List Fp) :
    (contrib k kind x).1.length + (contrib k kind x).2.1.length + (contrib k kind x).2.2.length ≤ 2 * x.length := by
  cases kind <;> simp [contrib, mixUnitsL] <;> omega

theorem sidesL_len (k : ℕ) (shows : List Reveal) (xs : List (List Fp)) (hx : xs.length = shows.length) :
    ∀ p ≤ shows.length, (sidesL k (shows.take p) (xs.take p)).1.length + (sidesL k (shows.take p) (xs.take p)).2.1.length +
      (sidesL k (shows.take p) (xs.take p)).2.2.length ≤ 2 * ((xs.take p).map List.length).sum := by
  intro p
  induction p with
  | zero => intro _; simp [sidesL]
  | succ p ih =>
    intro hp
    rw [sidesL_take_succ k shows xs p (by omega) (by omega)]
    have h1 := ih (by omega)
    have h2 := contrib_len k (shows[p]'(by omega)).kind (xs[p]'(by omega))
    rw [List.take_add_one, List.getElem?_eq_getElem (show p < xs.length by omega), Option.toList_some, List.map_append,
      List.sum_append]
    simp only [addTo, List.length_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem holdsP_vals {l : List U64} {xs : List Fp} (h : HoldsP l xs.length (ofP fun y => xs.getD y 0)) :
    (∀ w ∈ l, FpOk w) ∧ l.map fpOf = xs := by
  obtain ⟨g, e⟩ := Bits.holdsP_iff.1 h
  refine ⟨g, e.trans ?_⟩
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [Bits.wordsOf, ofP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < xs.length by simpa using h1)]

end Refine.MoulinMajorityFull.Packed
