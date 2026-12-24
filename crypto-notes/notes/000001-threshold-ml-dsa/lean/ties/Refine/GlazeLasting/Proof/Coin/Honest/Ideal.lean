import Refine.GlazeLasting.Proof.Coin.Pure
import Refine.GlazeLasting.Proof.Coin.Tape
/-! # A round on true values: each product reads the cells from before the round -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Glaze (F)
open Layout (value)
open Finset

theorem half_two : oneHalf * 2 = 1 := inv_mul_cancel₀ (by decide : (2 : ZMod 16476570255361) ≠ 0)
/-- The value that a product gives on the cells c. -/
def prod (c : ℕ → F) (T : Times) : F := oneHalf * (value c T.sum ^ 2 - value c T.squares)
theorem fold_at {α : Type} (key : α → ℕ) (f : α → F) (G : ℕ → F) (x : ℕ) : ∀ (l : List α) (c : ℕ → F), (∀ T ∈ l, f T = G (key T)) →
    l.foldl (fun c T => Function.update c (key T) (f T)) c x = if ∃ T ∈ l, key T = x then G x else c x
  | [], c, _ => by simp
  | T :: l, c, h => by
    rw [List.foldl_cons, fold_at key f G x l _ fun U hU => h U (.tail _ hU)]
    by_cases q : ∃ U ∈ l, key U = x
    · rw [if_pos q, if_pos (q.imp fun U hU => ⟨.tail _ hU.1, hU.2⟩)]
    · rw [if_neg q]
      by_cases e : key T = x
      · rw [if_pos ⟨T, .head _, e⟩, ← e, Function.update_self, h T (.head _)]
      · rw [if_neg (by simpa [e] using q), Function.update_of_ne (Ne.symm e)]
theorem value_congr {c c' : ℕ → F} {s : Terms} (h : ∀ y ∈ s, c y.1 = c' y.1) : value c s = value c' s :=
  congrArg List.sum (List.map_congr_left fun y hy => by rw [h y hy])
theorem fold_ideal (c₀ A : ℕ → F) : ∀ (l : List Times) (k : ℕ) (c : ℕ → F), l.Pairwise (fun x y => ∀ s ∈ y.sum ++ y.squares, s.1 ≠ x.target) →
    (∀ T ∈ l, ∀ s ∈ T.squares, c s.1 = c₀ s.1) → (∀ j (hj : j < l.length), A (k + j) = oneHalf * value c₀ l[j].sum ^ 2) →
    (l.zipIdx k).foldl (fun c (x : Times × ℕ) => Function.update c x.1.target (A x.2 - oneHalf • value c x.1.squares)) c =
      l.foldl (fun c T => Function.update c T.target (prod c₀ T)) c
  | [], _, _, _, _, _ => rfl
  | T :: l, k, c, hp, hc, hA => by
    rw [List.zipIdx_cons, List.foldl_cons, List.foldl_cons]
    have e : A k - oneHalf • value c T.squares = prod c₀ T := by
      rw [value_congr (hc T (.head _)), show A k = _ from hA 0 (by simp), prod, smul_eq_mul, mul_sub]; rfl
    rw [e]
    refine fold_ideal c₀ A l (k + 1) _ hp.of_cons (fun U hU s hs => ?_) fun j hj => ?_
    · rw [Function.update_of_ne ((List.pairwise_cons.1 hp).1 U hU s (List.mem_append_right _ hs))]; exact hc U (.tail _ hU) s hs
    · have := hA (j + 1) (by simpa using hj); rwa [show k + (j + 1) = k + 1 + j by omega] at this

variable {L : Layout} {far : ℕ} {a q t : ℕ → F}
theorem opened_at {r j} (hr : r ≤ L.rounds) (hj : j < L.each r) :
    ((List.range (L.rounds + 1)).flatMap (L.opens far a q t))[L.served r + j]! = (L.opens far a q t r)[j]! := by
  obtain ⟨k, e⟩ : ∃ k, L.rounds + 1 = r + 1 + k := ⟨L.rounds - r, by omega⟩
  have l1 := L.opens_served far a q t hr; have l2 := L.opens_length far a q t r
  rw [e, List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    List.getElem!_append_left _ _ _ (by rw [List.length_append]; omega), List.getElem!_append_right _ _ _ (by omega), l1, Nat.add_sub_cancel_left]
variable (hL : L.Fits) (h1 : a L.one = 1) (h2 : ∀ m < L.masks, a (L.one + 1 + m) = a (L.sources + m) ^ 2)
  (ht : ∀ j ≤ L.masks, t j = ((List.range (L.rounds + 1)).flatMap (L.opens far a q t))[j]!)
include hL h1 h2 ht in
theorem cells_ideal {r} (hr : r < L.rounds) : L.cells far a q t (r + 1) =
    (products L.chain L.index L.tree far (r + 1)).foldl (fun c T => Function.update c T.target (prod (L.cells far a q t r) T)) (L.cells far a q t r) := by
  have mem : (rounds L.chain L.index L.tree far).getD r [] ∈ rounds L.chain L.index L.tree far := by
    rw [List.getD_eq_getElem _ _ (by rw [L.length_rounds]; exact hr)]; exact List.getElem_mem _
  have len := L.length_round far hr
  have le := Layout.served_le (L := L) (r + 1); rw [Layout.served_succ hr] at le
  rw [← rounds_getD L.chain L.index L.tree far (by rwa [← Layout.rounds_eq]), Layout.cells, Layout.take]
  refine fold_ideal _ (fun j => (oneHalf * t (L.served r + j) * t (L.served r + j)) • a L.one + t (L.served r + j) • a (L.sources + (L.served r + j)) +
    oneHalf • a (L.one + 1 + (L.served r + j))) _ 0 _ (apart L far hL _ mem) (fun _ _ _ _ => rfl) fun j hj => ?_
  have e : t (L.served r + j) = value (L.cells far a q t r) ((rounds L.chain L.index L.tree far).getD r [])[j].sum - a (L.sources + (L.served r + j)) := by
    rw [ht _ (by omega), opened_at hr.le (by rw [Layout.each, if_pos hr]; omega), Layout.opens, if_pos hr, getElem!_pos _ j (by simpa using hj)]
    simp [Nat.add_assoc]
  simp only [Nat.zero_add, smul_eq_mul, h1, h2 _ (show L.served r + j < L.masks by omega), e]
  linear_combination (-(value (L.cells far a q t r) ((rounds L.chain L.index L.tree far).getD r [])[j].sum - a (L.sources + (L.served r + j))) *
    a (L.sources + (L.served r + j))) * half_two
include ht in
theorem last_ideal : t L.masks = value (L.cells far a q t L.rounds) (ending L.chain L.index) - a L.squares := by
  have e := Layout.served_of_le (L := L) le_rfl
  have := opened_at (L := L) (far := far) (a := a) (q := q) (t := t) (j := 0) le_rfl (by simp [Layout.each])
  rw [Nat.add_zero (L.served _), e] at this
  rw [ht _ le_rfl, this]
  simp [Layout.opens, e, Layout.squares]

/-! ## Bits, sums and signs -/
def ind (p : Prop) : F := open Classical in if p then 1 else 0
theorem ind_congr {p p' : Prop} (h : p ↔ p') : ind p = ind p' := by rw [propext h]
theorem ind_true {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem prod_and {c : ℕ → F} {x y z p p'} (hx : c x = ind p) (hy : c y = ind p') : prod c (and x y z) = ind (p ∧ p') := by
  simp only [prod, and, value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_smul, add_zero, hx, hy]
  by_cases u : p <;> by_cases v : p' <;> simp [ind, u, v]
  linear_combination half_two
theorem value_along (c : ℕ → F) (x first m) (g : ℕ → F) : value c (along x first ((List.range m).map g)) = c x + ∑ i ∈ range m, g i * c (first + i) := by
  simp only [value, along, List.map_cons, List.sum_cons, one_smul, List.map_map]
  congr 1
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.map_append, List.zipIdx_append, List.map_append, List.sum_append, ih, sum_range_succ]; simp
/-- A bit p times a value v, where the second sum holds the square of v. -/
theorem prod_along {c : ℕ → F} {x first m z p} {g g' : ℕ → F} {v} (hx : c x = ind p) (h : ∑ i ∈ range m, g i * c (first + i) = v)
    (h' : ∑ i ∈ range m, g' i * c (first + i) = v ^ 2) :
    prod c ⟨along x first ((List.range m).map g), along x first ((List.range m).map g'), z⟩ = ind p * v := by
  simp only [prod, value_along, hx, h, h']
  by_cases u : p <;> simp only [ind, u, if_true, if_false]
  · linear_combination v * half_two
  · ring
theorem telescope (g : ℕ → F) {K m} (h : K ≤ m) : ∑ i ∈ range m, (g (i + 1) - g i) * ind (i < K) = g K - g 0 := by
  rw [← sum_range_sub, ← sum_subset (range_subset_range.2 h) fun i _ hi => by rw [ind_false (by simpa using hi), mul_zero]]
  exact sum_congr rfl fun i hi => by rw [ind_true (mem_range.1 hi), mul_one]
def sign (e S T : ℕ) : ℤ := if T &&& S = T then (-1) ^ ((List.range e).filter fun i => S.testBit i ∧ ¬ T.testBit i).length else 0
theorem signs : ∀ e ∈ [3, 4], ∀ h < 2 ^ e, ∀ T < 2 ^ e, ∑ S ∈ range (2 ^ e), (if S &&& h = S then sign e S T else 0) = if T = h then 1 else 0 := by decide +kernel
/-- The signed sums over the subsets of h add up to the value at h. -/
theorem unhat {e h} (he : e ∈ [3, 4]) (hh : h < 2 ^ e) (f : ℕ → F) : ∑ S ∈ range (2 ^ e), hat e f S * ind (S &&& h = S) = f h := by
  have e1 (S) : hat e f S * ind (S &&& h = S) = ∑ T ∈ range (2 ^ e), ((if S &&& h = S then sign e S T else 0 : ℤ) : F) * f T := by
    rw [hat, sum_mul]
    refine sum_congr rfl fun T _ => ?_
    by_cases u : S &&& h = S <;> by_cases v : T &&& S = T <;> simp [ind, sign, u, v]
  simp only [e1]
  rw [sum_comm, sum_congr rfl fun T hT => by rw [← sum_mul, ← Int.cast_sum, signs e he h hh T (mem_range.1 hT)]]
  simp [hh]
theorem lead (p : ℕ → Bool) (m : ℕ) : ((List.range m).takeWhile p).length ≤ m ∧ ∀ x < m, x < ((List.range m).takeWhile p).length ↔ ∀ j ≤ x, p j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.takeWhile_append, List.length_range]
    split
    · rename_i e
      have all : ∀ j < m, p j := fun j hj => (ih.2 j hj).1 (by omega) j le_rfl
      by_cases u : p m
      · refine ⟨by simp [u], fun x hx => ⟨fun _ j hj => ?_, fun _ => by simpa [u] using hx⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (show j < m + 1 by omega) with r | rfl
        exacts [all j r, u]
      · refine ⟨by simp [u], fun x hx => ⟨fun r j hj => all j (by simp [u] at r; omega), fun r => ?_⟩⟩
        have : x ≠ m := fun z => u (r m z.ge)
        simp [u]; omega
    · rename_i e
      refine ⟨by omega, fun x hx => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with r | rfl
      · exact ih.2 x r
      · refine ⟨by omega, fun r => ?_⟩
        have := (ih.2 _ (show ((List.range x).takeWhile p).length < x by omega)).2 fun j hj => r j (by omega)
        omega

end Refine.GlazeLasting.Coin
