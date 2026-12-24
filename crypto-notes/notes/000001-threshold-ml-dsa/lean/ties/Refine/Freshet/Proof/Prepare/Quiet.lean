import Refine.Freshet.Proof.Prepare.Shape
import Refine.Freshet.Proof.Round
import Refine.Freshet.Proof.DecodeMath
import Refine.RangeKeys.Proof.Lives
/-! # Oracles that answer zero, a group of four, and dealings of zeros -/
noncomputable section
namespace Refine.Freshet.Prepare.Witness
open Common Rust Spec Classical
open Refine.Nilas (label first)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen blend inner addVals subVals lagrange points)
open Refine.RangeKeys.Witness (first_zero cut_zeros take_zeros drop_zeros zeros_len unpack_zeros rep_get verify_ok)

def quiet : Oracles := ⟨Refine.RangeKeys.Witness.quiet, fun _ _ => 0⟩
abbrev nil (n : ℕ) : Vals := .replicate n 0
theorem bytes_quiet (s : String) (x : Bytes) (n : ℕ) : bytesG quiet s x n = zeros n := first_zero n
theorem vals_quiet (s : String) (x : Bytes) (h n : ℕ) : valsG quiet s x h n = nil n := by
  rw [valsG, show quiet.values (label s) x h = fun _ => 0 from rfl, List.map_const', List.length_range]
theorem read_zeros (n : ℕ) : readVals (zeros (packedLen n)) n = .ok (nil n) := by rw [readVals, unpack_zeros]; rfl
/-- All values are zero. -/
def Nil (v : Vals) : Prop := ∀ k : ℕ, v[k]! = 0
theorem nil_nil (n : ℕ) : Nil (nil n) := rep_get n
theorem Nil.eq {v : Vals} (h : Nil v) : v = nil v.length :=
  List.eq_replicate_iff.2 ⟨rfl, fun b hb => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have := h k; rwa [getElem!_pos v k hk] at this⟩
theorem inner_nil {a : Vals} (h : Nil a) (b : Vals) : inner a b = 0 := Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]
theorem inner_nil' (a : Vals) {b : Vals} (h : Nil b) : inner a b = 0 := Finset.sum_eq_zero fun k _ => by rw [h k, mul_zero]
theorem map_range_nil {f : ℕ → Fq} {n : ℕ} (h : ∀ k, f k = 0) : (List.range n).map f = nil n := by
  rw [show f = fun _ => 0 from funext h, List.map_const', List.length_range]
theorem blend_nil {rows : List Vals} (h : ∀ r ∈ rows, Nil r) (w : Vals) (a n : ℕ) : blend rows w a n = nil n := by
  refine map_range_nil fun k => Finset.sum_eq_zero fun j _ => ?_
  have : (rows[j]!)[a + k]! = 0 := by
    by_cases c : j < rows.length
    · rw [getElem!_pos rows j c]; exact h _ (List.getElem_mem c) _
    · rw [getElem!_neg rows j c]; rfl
  rw [this, mul_zero]
theorem cut_nil (n a m : ℕ) : Nil (cut (nil n) a m) := by
  rw [cut, nil, List.drop_replicate, List.take_replicate]; exact rep_get _
theorem masked_nil (n w r m : ℕ) : maskedScores (nil n) w r (nil m) = nil r := by
  refine map_range_nil fun k => ?_
  rw [rep_get, zero_add]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [nil, List.drop_replicate, rep_get, zero_mul]
theorem claimed_nil (n : ℕ) (base : Vals) (m l : ℕ) : claimed (nil n) base m l = nil m :=
  blend_nil (fun r hr => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr; exact cut_nil _ _ _) ..

def grp (ρ : Rho) : Group := ⟨⟨4⟩, ⟨zeros 61, zeros 7808, zeros 64⟩, ρ, 0⟩
def one : Shape := ⟨[1], 0, 1, 1, 0, 0, 0⟩
variable {ρ : Rho}
theorem one_fits : one.Fits (grp ρ) := ⟨⟨1, show keyCount ⟨4⟩ 0 1 1 = .ok 1 by rw [keyCount, if_neg (by decide)]⟩, by decide, by decide, by decide, by decide⟩
theorem gn : (grp ρ).s.n = 4 := rfl
theorem gf : (grp ρ).s.f = 1 := show Setting.f ⟨4⟩ = 1 by decide
theorem gt : (grp ρ).s.t = 3 := show Setting.t ⟨4⟩ = 3 by decide
theorem gok : (grp ρ).s.Ok := show 4 ≤ 4 ∧ 4 ≤ 128 by decide
theorem gj : (grp ρ).shownJoinLen = 5133 := by rw [Group.shownJoinLen, gn]
theorem gh : (grp ρ).headerLen = 755 := by
  simp only [Group.headerLen, Group.scoresAt, Group.rootsAt, Group.scores, gn, gf, packedLen, show (grp ρ).s.degree = 2 from
    show Setting.degree ⟨4⟩ = 2 by decide]
theorem ok1 : one.keys = 1 := by decide
theorem ol : one.keyLots = 1 := by decide
theorem ofr : one.frontLen (grp ρ) = 8038 := by rw [Shape.frontLen, gh, ol]
theorem okept : one.kept (grp ρ) = 1 := by rw [Shape.kept, gn, gf]; decide
theorem olocks : one.locksAt (grp ρ) = 68 := by
  simp only [Shape.locksAt, Shape.masterAt, Shape.openingsAt, Shape.lots, okept, ol]; decide
theorem olow : one.low (grp ρ) = 120 := by rw [Shape.low, olocks]; decide
theorem signed_ok {i : ℕ} (h1 : 1 ≤ i) (h4 : i ≤ 4) (b σ : Bytes) (h : σ.length ≤ 4627) : (grp ρ).m.Signed quiet i b σ :=
  ⟨h1, by show i ≤ (zeros 7808).length / 1952; rw [zeros_len]; omega, verify_ok h⟩
theorem add_nil (n : ℕ) : addVals (nil n) (nil n) = nil n := by rw [addVals, nil, List.zipWith_replicate, add_zero, min_self]
theorem sub_nil (n : ℕ) : subVals (nil n) (nil n) = nil n := by rw [subVals, nil, List.zipWith_replicate, sub_zero, min_self]
/-- A dealing of zeros passes. -/
theorem receive_ok (g : Group) (sh : Shape) (sid : Bytes) (i : ℕ) {l : ℕ} (h1 : 1 ≤ l) (hl : l ≤ g.s.n) (seed : Bytes) :
    ∃ k k', receive quiet g sh sid i l (zeros g.headerLen) (zeros (sh.parcelLen g i l)) seed =
      .ok ⟨nil (sh.low g), nil (sh.high g), k, k'⟩ := by
  have a : ¬ g.Streams i l → readVals ((zeros (sh.parcelLen g i l)).drop 1568) (sh.low g + sh.high g) =
      .ok (nil (sh.low g + sh.high g)) := fun c => by
    rw [Shape.parcelLen, if_neg c, drop_zeros, Nat.add_sub_cancel_left, read_zeros]
  have rt : zeros 48 = cut (zeros (g.scoresAt + packedLen g.scores)) (g.rootsAt + 48 * (l - 1)) 48 :=
    (cut_zeros (by unfold Group.scoresAt; omega)).symm
  rw [receive, drop_zeros, Group.headerLen, Nat.add_sub_cancel_left, read_zeros]
  by_cases c : g.Streams i l
  all_goals
    simp only [c, a, if_true, if_false, not_false_eq_true, bind, Except.bind, stream, vals_quiet, testWeights, root, bytes_quiet, pure,
      Except.pure, Functor.map, Except.map, add_nil]
    simp only [nil, List.take_replicate, List.drop_replicate, masked_nil, claimed_nil, Nat.add_sub_cancel_left,
      min_eq_left (Nat.le_add_right _ _), ← rt, and_self, if_true]
    exact ⟨_, _, rfl⟩

end Refine.Freshet.Prepare.Witness
