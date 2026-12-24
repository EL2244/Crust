import Refine.SeedEngineFirm.Proof.SearchEnds.Algebra
import Refine.SeedEngineFirm.Proof.HonestSearch.Key
import Refine.SeedEngineFirm.Proof.HonestSearch.Parts
import Refine.SeedEngineFirm.Statement.SearchEnds
/-! # Claims that fit lie on curves -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {P : Plan} {v : View R}

/-- The entry of holder j in a list by rank. -/
def fn (P : Plan) (y : List R) (j : ℕ) : R := y.getD (rank P j) 0
/-- The values y of the preparers share β in slot s with degree d. -/
abbrev On (C : Dead R T) (P : Plan) (s d : ℕ) (y : ℕ → R) (β : R) : Prop := Batch.OnCurve C.point (C.slot P.terms s) (preparers P) d y β

theorem range_sum' {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl
theorem mem_of_lt {U k : ℕ} (h : k < (listed U).length) : (listed U)[k] ∈ members U := listed_toFinset U ▸ List.mem_toFinset.2 (List.getElem_mem h)
theorem mem_iff {U j : ℕ} : j ∈ listed U ↔ j ∈ members U := by rw [← listed_toFinset, List.mem_toFinset]
theorem rank_facts {j : ℕ} (h : j ∈ members (preparers P)) : ∃ k : rank P j < (listed (preparers P)).length, (listed (preparers P))[rank P j] = j := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_iff.2 h)
  simp only [rank_of_listed P hk, hk, exists_const]
theorem rank_lt {j : ℕ} (h : j ∈ members (preparers P)) : rank P j < (members (preparers P)).card := listed_length _ ▸ (rank_facts h).1
theorem sum_ranks {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ range (members (preparers P)).card, f k = ∑ j ∈ members (preparers P), f (rank P j) := by
  rw [← Wide.sum_listed, ← listed_length, ← range_sum' _ f]
  exact congrArg _ (List.ext_getElem (by simp) fun k h _ => by simp [rank_of_listed P (show k < _ by simpa using h)])
theorem list_sum (y : List R) : y.sum = ∑ k ∈ range y.length, y.getD k 0 := by
  rw [← range_sum' _ _]
  exact congrArg _ (List.ext_getElem (by simp) fun k h _ => by simp [h])
theorem sum_rank {y : List R} (h : ByRank P y) : y.sum = ∑ j ∈ members (preparers P), fn P y j := by rw [list_sum, h, sum_ranks]; rfl
theorem names_zero {U : ℕ} {bad : ℕ → Prop} (h : names U bad = 0) {j} (hj : j < (members U).card) : ¬ bad j :=
  fun b => names_pos (listed_length U ▸ hj) b h
theorem fn_map {y : List R} (h : ByRank P y) (f : R → R) {j} (hj : j ∈ members (preparers P)) : fn P (y.map f) j = f (fn P y j) :=
  getD_map_lt (h ▸ rank_lt hj) f
theorem fn_column (c : List (List R)) (k j : ℕ) : fn P (column c k) j = cell c (rank P j) k := column_at k
theorem fn_listed (f : ℕ → ℕ → R) {j} (hj : j ∈ members (preparers P)) : fn P ((listed (preparers P)).mapIdx f) j = f (rank P j) j := by
  obtain ⟨k, e⟩ := rank_facts hj
  simp [fn, List.getD_eq_getElem?_getD, k, e]
theorem byRank_column {c : List (List R)} (h : ByRank P c) (k : ℕ) : ByRank P (column c k) := (column_length ..).trans h
theorem sub_of_and {U V : ℕ} (h : U &&& V = U) : members U ⊆ members V := fun j hj => by
  rw [mem_members] at hj ⊢
  have := hj.2
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at this
  exact ⟨hj.1, this.2⟩

section
variable (A : Algebra C P) (hs : Staffed P.terms (preparers P))
include A hs
theorem apart {U : ℕ} (hU : members U ⊆ members (preparers P)) : ∀ i ∈ members U, ∀ j ∈ members U, i ≠ j → IsUnit (C.point i - C.point j) :=
  fun i hi j hj => A.units i (lt_of_member hs.2.2.2.1 (hU hi)) j (lt_of_member hs.2.2.2.1 (hU hj))
/-- The weights of a panel read the value of a curve. -/
theorem interp {U s d : ℕ} (hU : members U ⊆ members (preparers P)) {y β} (h : On C P s d y β) (hd : d < (members U).card) :
    ∑ j ∈ members U, C.weight P.terms U j s * y j = β := by
  simp only [A.weight]
  exact (h.subset hU).interp (apart A hs hU) hd
theorem interp' {s d : ℕ} {y β} (h : On C P s d y β) (hd : d ≤ 2 * P.terms.f.val) :
    ∑ j ∈ members (preparers P), C.weight P.terms (preparers P) j s * y j = β := interp A hs (Subset.refl _) h (hd.trans_lt hs.2.2.2.2)
/-- The first f + 1 preparers. -/
def head (P : Plan) : ℕ := (((listed (preparers P)).take (P.terms.f.val + 1)).map (2 ^ ·)).sum
omit A hs in
theorem mem_head {j : ℕ} : j ∈ members (head P) ↔ j ∈ (listed (preparers P)).take (P.terms.f.val + 1) := by
  have s : ((listed (preparers P)).take (P.terms.f.val + 1)).Pairwise (· < ·) := (List.pairwise_lt_range.filter _).sublist (List.take_sublist ..)
  rw [mem_members, head, bits_sum s]
  exact and_iff_right_of_imp fun m => (mem_listed.1 (List.mem_of_mem_take m)).1
omit A in
theorem head_facts : members (head P) ⊆ members (preparers P) ∧ (members (head P)).card = P.terms.f.val + 1 := by
  refine ⟨fun j hj => mem_iff.1 (List.mem_of_mem_take (mem_head.1 hj)), ?_⟩
  rw [show members (head P) = ((listed (preparers P)).take (P.terms.f.val + 1)).toFinset from by ext; rw [mem_head, List.mem_toFinset],
    List.toFinset_card_of_nodup ((listed_nodup _).sublist (List.take_sublist ..)), List.length_take, listed_length]
  have := hs.2.2.2.2
  have := hs.1.1
  omega
omit A hs in
theorem through_eq (y : List R) (a : R) : C.through P.terms.f.val (preparers P) y a = ∑ j ∈ members (head P), weight C.point a (head P) j * fn P y j := by
  rw [show members (head P) = ((listed (preparers P)).take (P.terms.f.val + 1)).toFinset from by ext; rw [mem_head, List.mem_toFinset],
    List.sum_toFinset _ ((listed_nodup _).sublist (List.take_sublist ..))]
  refine congrArg List.sum (List.ext_getElem (by simp) fun k h _ => ?_)
  simp only [List.length_mapIdx, List.length_take, lt_min_iff] at h
  simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_take, fn, rank_of_listed P h.2]
  rfl
theorem through_on {a d y β} (h : Batch.OnCurve C.point a (preparers P) d (fn P y) β) (hd : d ≤ P.terms.f.val) :
    C.through P.terms.f.val (preparers P) y a = β := by
  obtain ⟨a1, a2⟩ := head_facts hs
  rw [through_eq]
  exact (h.subset a1).interp (apart A hs a1) (by omega)
theorem on_fits {a y β} (h : Batch.OnCurve C.point a (preparers P) P.terms.f.val (fn P y) β) : C.Fit P.terms.f.val (preparers P) y := fun b hb => by
  obtain ⟨g, g1, -, g3⟩ := h
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 (List.mem_of_mem_drop hb))
  rw [through_on A hs ⟨g, g1, rfl, g3⟩ le_rfl, g3 _ (e ▸ mem_of_lt lt), fn, ← e, rank_of_listed P lt]
/-- The curve through the first points. -/
theorem through_curve (y : List R) (a : R) : Batch.OnCurve C.point a (preparers P) P.terms.f.val
    (fun j => C.through P.terms.f.val (preparers P) y (C.point j)) (C.through P.terms.f.val (preparers P) y a) := by
  simp only [through_eq]
  refine Batch.OnCurve.sum _ fun l hl => Batch.OnCurve.mul_right (((Batch.OnCurve.prod ((members (head P)).erase l) fun u _ =>
    Batch.OnCurve.line C.point a (preparers P) (C.point u) (Ring.inverse (C.point l - C.point u)))).mono ?_) _
  rw [card_erase_of_mem hl, (head_facts hs).2, Nat.add_sub_cancel]
theorem through_head (y : List R) {j} (hj : j ∈ members (head P)) : C.through P.terms.f.val (preparers P) y (C.point j) = fn P y j := by
  rw [through_eq, sum_eq_single_of_mem j hj fun l _ ne => by
    rw [weight, prod_eq_zero (mem_erase.2 ⟨ne.symm, hj⟩) (by rw [sub_self, zero_mul]), zero_mul], weight,
    prod_eq_one fun l hl => Ring.mul_inverse_cancel _ (apart A hs (head_facts hs).1 j hj l (mem_of_mem_erase hl) (ne_of_mem_erase hl).symm), one_mul]
theorem through_fit {y : List R} (h : C.Fit P.terms.f.val (preparers P) y) {j} (hj : j ∈ members (preparers P)) :
    C.through P.terms.f.val (preparers P) y (C.point j) = fn P y j := by
  obtain ⟨k, e⟩ := rank_facts hj
  by_cases c : rank P j < P.terms.f.val + 1
  · exact through_head A hs y (mem_head.2 (e ▸ List.mem_take_iff_getElem.2 ⟨_, by omega, rfl⟩))
  · refine h (j, rank P j) (List.mem_drop_iff_getElem.2 ⟨rank P j - (P.terms.f.val + 1), by simp; omega, ?_⟩)
    simp [show P.terms.f.val + 1 + (rank P j - (P.terms.f.val + 1)) = rank P j by omega, e]
end

section
variable (A : Algebra C v.P) (hs : Staffed v.P.terms (preparers v.P))
include A hs
theorem fits_on {y} (h : Fits C v y) (s : ℕ) : On C v.P s v.P.terms.f.val (fn v.P y) (valueAt C v y s) :=
  (through_curve A hs y _).congr (fun _ => through_fit A hs h) rfl
theorem fits_of {s y β} (h : On C v.P s v.P.terms.f.val (fn v.P y) β) : Fits C v y ∧ valueAt C v y s = β :=
  ⟨on_fits A hs h, through_on A hs h le_rfl⟩
theorem fits_map {y} (hy : ByRank v.P y) (h : Fits C v y) (a b : R) : Fits C v (y.map (a * · + b)) :=
  (fits_of A hs ((((fits_on A hs h 0).mul_left a).add (.const _ _ _ _ b)).congr (fun _ hj => (fn_map hy (a * · + b) hj).symm) rfl)).1
/-- The curve through the first claims. Claims that fit times e lie on it, times e. -/
def curve (C : Dead R T) (v : View R) (y : List R) (j : ℕ) : R := C.through v.P.terms.f.val (preparers v.P) y (C.point j)
theorem curve_on (y : List R) (s : ℕ) : On C v.P s v.P.terms.f.val (curve C v y) (valueAt C v y s) := through_curve A hs y _
theorem fits_under {y e} (hy : ByRank v.P y) (h : Fits C v (y.map (e * ·))) {j} (hj : j ∈ members (preparers v.P)) :
    e * fn v.P y j = e * curve C v y j := by
  rw [curve, ← fn_map hy (e * ·) hj, ← through_fit A hs h hj, through_eq, through_eq, mul_sum]
  exact sum_congr rfl fun l hl => by rw [fn_map hy _ ((head_facts hs).1 hl)]; ring
/-- A curve through the points of more than f holders has their value. -/
theorem share_value {U s e y z β γ} (hU : U &&& preparers v.P = U) (many : v.P.terms.f.val < (members U).card) (h : Share C v U s e y β)
    (k : On C v.P s v.P.terms.f.val z γ) (e' : ∀ j ∈ members U, e * y j = e * z j) : e * γ = e * β := by
  obtain ⟨u, h1, h2⟩ := h
  have sub := sub_of_and hU
  rw [← ((k.subset sub).mul_left e).interp (apart A hs sub) many, ← (h1.mul_left e).interp (apart A hs sub) many]
  exact sum_congr rfl fun j hj => by rw [← e' j hj, h2 j hj]
end

end Refine.SeedEngineFirm.Dispute.Ends
