import Stateless.Steps.Statement.Party
import Stateless.Steps.Proof.Adder.Fixed
import Nunatak.Engine.Proof.Facts.Sizes
/-! # The list of a session and the tables of its proofs

A session that follows the rules lists at most 64 items. The tables of a proof read the session's coordinates alone, their
relations hold exactly if those of each coordinate hold, and a lane has at most `2^20` products. -/
noncomputable section
namespace Stateless.Steps
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (tablesOf Check.Holds)
open Nunatak.Engine.Facts
open Stateless.Sessions (Index Item)

namespace Sess
variable {s : Sess}

/-! ## The list -/

theorem mem_list {i : Item} : i ∈ s.list ↔ s.S.Lists i := by
  obtain ⟨a, b⟩ := i
  simp [list, List.mem_filter, List.pair_mem_product]

theorem nodup_list : s.list.Nodup := ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _

theorem Valid.length_le (h : s.Valid) : s.list.length ≤ 64 := by
  obtain ⟨-, hne, h⟩ := h
  split at h
  · exact h.2.trans (by norm_num)
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  have some_of {i : Item} (hi : i ∈ s.list) : (s.S.items i.1).isSome := by
    obtain ⟨r, hr, -⟩ := mem_list.1 hi; rw [Option.mem_def.1 hr]; rfl
  obtain ⟨ν₀, h₀, hmin⟩ := exists_min_image (univ.filter fun ν : Index => (s.S.items ν).isSome) id ⟨x.1, by simpa using some_of hx⟩
  simp only [mem_filter, mem_univ, true_and, id] at h₀ hmin
  rw [← List.toFinset_card_of_nodup nodup_list, show 64 = #(range 4 ×ˢ range 16) by simp]
  refine card_le_card_of_injOn (fun i => ((i.1 : ℕ) - ν₀, (i.2 : ℕ) - ((s.S.items i.1).getD 0).1)) (fun i hi => ?_)
    fun i hi j hj e => ?_
  · have hi : i ∈ s.list := by simpa using hi
    obtain ⟨r, hr, h3, h4⟩ := mem_list.1 hi
    have h5 := h1 _ r hr
    have h6 := h2 _ _ (some_of hi) h₀
    simp only [Option.mem_def.1 hr, Option.getD_some, coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  · have hi : i ∈ s.list := by simpa using hi
    have hj : j ∈ s.list := by simpa using hj
    obtain ⟨r, hr, h3, -⟩ := mem_list.1 hi
    obtain ⟨r', hr', h3', -⟩ := mem_list.1 hj
    have h5 : (ν₀ : ℕ) ≤ i.1 := hmin _ (some_of hi)
    have h6 : (ν₀ : ℕ) ≤ j.1 := hmin _ (some_of hj)
    simp only [Prod.mk.injEq] at e
    have e1 : i.1 = j.1 := Fin.ext (by omega)
    rw [← e1, Option.mem_def.1 hr] at hr'
    cases hr'
    rw [← e1, Option.mem_def.1 hr, Option.getD_some] at e
    exact Prod.ext e1 (Fin.ext (by omega))

/-- The place of a listed item. -/
theorem Valid.place (h : s.Valid) {x : Item} (hx : x ∈ s.list) :
    ((Fin.ofNat 64 (s.list.idxOf x) : Fin 64) : ℕ) < s.list.length ∧ s.item (Fin.ofNat 64 (s.list.idxOf x)) = x := by
  have h1 := List.idxOf_lt_length_of_mem hx
  have h2 := h.length_le
  have e : ((Fin.ofNat 64 (s.list.idxOf x) : Fin 64) : ℕ) = s.list.idxOf x := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [e]; exact h1, ?_⟩
  rw [item, e, List.getD_eq_getElem _ _ h1, List.getElem_idxOf]

theorem width_eq (s : Sess) : ∃ m, s.width = 16 * m ∧ 0 < m ∧ m ≤ 96 := by
  unfold width; split
  exacts [⟨80, rfl, by norm_num, by norm_num⟩, ⟨96, rfl, by norm_num, by norm_num⟩]

theorem order (s : Sess) : s.C.Order := Steps.order _ _

/-! ## The tables -/

theorem Valid.uses_iff (h : s.Valid) (p : Fin 64 → Fin 1536 → Prop) :
    (∀ c < s.list.length * s.width, p (Fin.ofNat 64 (c / s.width)) (Fin.ofNat 1536 (c % s.width))) ↔
      ∀ k i, s.Uses k i → p k i := by
  obtain ⟨m, hm, h0, h1⟩ := s.width_eq
  have hl := h.length_le
  constructor
  · intro H k i ⟨hk, hi⟩
    have := H (k * s.width + i) (by nlinarith)
    rwa [(div_mod_lane _ _ _ hi).1, (div_mod_lane _ _ _ hi).2, Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self] at this
  · intro H c hc
    have h2 : c / s.width < s.list.length := (Nat.div_lt_iff_lt_mul (by omega)).2 hc
    have h3 : c % s.width < s.width := Nat.mod_lt _ (by omega)
    refine H _ _ ⟨?_, ?_⟩ <;> rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] <;> assumption

/-- The tables read the session's coordinates alone. -/
theorem Valid.tables_congr (h : s.Valid) {rel rel' : Fin 64 → Fin 1536 → List (List Bit × Bit)}
    (e : ∀ k i, s.Uses k i → rel k i = rel' k i) : tables s rel = tables s rel' := by
  unfold tables
  congr 1
  funext x
  refine flatMap_congr' _ _ _ fun c hc => (h.uses_iff fun k i => rel k i = rel' k i).2 e c ?_
  simp only [List.mem_filter, List.mem_range] at hc
  exact hc.1

theorem lane_eq (s : Sess) (rel : Fin 64 → Fin 1536 → List (List Bit × Bit)) {x : ℕ} (hx : x < 16) :
    (((List.range (s.list.length * s.width)).filter (· % 16 = x)).flatMap fun c =>
      rel (Fin.ofNat 64 (c / s.width)) (Fin.ofNat 1536 (c % s.width))) =
    ((List.range (s.list.length * s.width / 16)).map fun i => 16 * i + x).flatMap fun c =>
      rel (Fin.ofNat 64 (c / s.width)) (Fin.ofNat 1536 (c % s.width)) := by
  obtain ⟨m, hm, -⟩ := s.width_eq
  have e : s.list.length * s.width = 16 * (s.list.length * s.width / 16) := by
    rw [hm, mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [← filter_mod16 _ _ hx, ← e]

/-- The counts of products of a lane, when each coordinate's relations have the counts `sh`. -/
theorem tables_shape (s : Sess) {rel : Fin 64 → Fin 1536 → List (List Bit × Bit)} {sh : List ℕ}
    (h : ∀ k i, (rel k i).map (·.1.length) = sh) :
    (tables s rel).1 = (List.replicate (s.list.length * s.width / 16) sh).flatten := by
  refine (congrArg (List.map (·.1.length)) (lane_eq s rel (x := 0) (by norm_num))).trans ?_
  rw [map_len_flatMap _ _ _ fun _ => h _ _, List.length_map, List.length_range]

theorem hold_iff {a b : List (List Bit × Bit)} (h : a.map (·.1.length) = b.map (·.1.length)) :
    List.Forall₂ Nunatak.Engine.Adder.Holds a b ↔ Circuit.Hold a b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [Circuit.Hold]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq] at h
      have := ih h.2
      simp only [Circuit.Hold] at this
      simp only [List.forall₂_cons, this, Circuit.Hold, List.zip_cons_cons, List.forall_mem_cons, Nunatak.Engine.Adder.Holds, h.1,
        true_and, List.map_uncurry_zip_eq_zipWith.symm]
      rfl

/-- The relations of the tables hold exactly if those of each coordinate of the session hold. -/
theorem Valid.tables_holds (h : s.Valid) {rel₁ rel₂ : Fin 64 → Fin 1536 → List (List Bit × Bit)} {sh : List ℕ}
    (h₁ : ∀ k i, (rel₁ k i).map (·.1.length) = sh) (h₂ : ∀ k i, (rel₂ k i).map (·.1.length) = sh) :
    Check.Holds (tables s rel₁).1 (tables s rel₁).2.1 (tables s rel₂).2.1 (tables s rel₁).2.2 (tables s rel₂).2.2 ↔
      ∀ k i, s.Uses k i → Circuit.Hold (rel₁ k i) (rel₂ k i) := by
  obtain ⟨m, hm, -⟩ := s.width_eq
  have e : 16 * (s.list.length * s.width / 16) = s.list.length * s.width := by
    rw [hm, mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)]
  have sh' {rel : Fin 64 → Fin 1536 → List (List Bit × Bit)} (hr : ∀ k i, (rel k i).map (·.1.length) = sh) (x : ℕ) (hx : x < 16) :=
    ((congrArg (List.map (·.1.length)) (lane_eq s rel hx)).trans (map_len_flatMap _ _ _ fun _ => hr _ _)).trans
      (by rw [List.length_map, List.length_range])
  refine (holdsOn_tablesOf _ _ _ (sh' h₁) (sh' h₂)).trans ?_
  rw [← h.uses_iff, ← e, ← range16_iff]
  refine forall₂_congr fun x hx => ?_
  rw [e, lane_eq s rel₁ hx, lane_eq s rel₂ hx, forall₂_flatMap_iff _ _ _ fun c _ => by
    simpa using congrArg List.length ((h₁ _ _).trans (h₂ _ _).symm)]
  simp only [List.forall_mem_map, List.mem_range, hold_iff ((h₁ _ _).trans (h₂ _ _).symm)]

/-! ## The shapes and sizes of the three proofs -/

/-- The counts of products of the relations of one coordinate in the proof of the party in place `x`. -/
def relShape (s : Sess) (x : Place) : List ℕ :=
  if x = 0 then List.replicate s.C.deals.length 2 else s.C.opens.map (·.val.terms.length)

theorem shape_dealer (s : Sess) (b : Bool) (h : List Bit) : (s.C.dealerRel b h).map (·.1.length) = s.relShape 0 := by
  rw [Circuit.dealerRel_eq, List.map_map, relShape, if_pos rfl, ← List.map_const']
  exact List.map_congr_left fun _ _ => by cases b <;> rfl

theorem shape_opener₁ (s : Sess) {x : Place} (hx : x ≠ 0) (h : List Bit) : (s.C.openerRel₁ h).map (·.1.length) = s.relShape x := by
  simp [Circuit.openerRel₁, relShape, hx, Function.comp_def]

theorem shape_opener₂ (s : Sess) {x : Place} (hx : x ≠ 0) (one : Bit) (r : ℕ) (e sent : ℕ → Bit) :
    (s.C.openerRel₂ one r e sent).map (·.1.length) = s.relShape x := by
  rw [relShape, if_neg hx]
  conv_rhs => rw [← List.zipIdx_map_fst 0 s.C.opens]
  simp only [Circuit.openerRel₂, Function.comp_def, List.map_map, List.length_map]

theorem deals_length (k : Kind) (plan : Bool) : (circuitOf k plan).deals.length = (circuitOf k plan).counts.1.sum := by
  cases k <;> cases plan <;> decide +kernel

theorem slots_eq (s : Sess) (x : Place) : s.slots x = s.list.length * s.width / 16 * (s.relShape x).sum := by
  unfold slots relShape
  split_ifs
  · rw [List.sum_replicate, C, deals_length, smul_eq_mul, mul_comm 2]
  · rfl

/-- The count of products of a lane is `slots`. -/
theorem tables_sum (s : Sess) {x : Place} {rel : Fin 64 → Fin 1536 → List (List Bit × Bit)}
    (h : ∀ k i, (rel k i).map (·.1.length) = s.relShape x) : (tables s rel).1.sum = s.slots x := by
  rw [tables_shape s h, slots_eq]
  simp [List.sum_flatten]

theorem Valid.slots_le (h : s.Valid) (x : Place) : s.slots x ≤ 2 ^ 20 := by
  obtain ⟨m, hm, -, h1⟩ := s.width_eq
  have hl := h.length_le
  have h2 : s.list.length * s.width / 16 ≤ 6144 := by
    rw [hm, mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)]; nlinarith
  have h3 := counts.2.2.2.2 s.kind s.plan
  unfold slots
  refine (Nat.mul_le_mul h2 (show _ ≤ 170 by split_ifs; exacts [h3.1, h3.2])).trans (by norm_num)
end Sess

open Nunatak.Engine in
/-- A lane of at most `2^20` products has levels of size at most 32. -/
theorem sizes_of_le {ns : ℕ} (h : ns ≤ 2 ^ 20) : (∀ k ∈ Icc 1 4, Check.width ns k ≤ 32) ∧ Check.Fits ns ∧
    (∀ k < 5, Check.count ns k ≤ 64) ∧ Check.draws ns ≤ 266 := by
  have b1 : Check.before ns 1 ≤ 32 ^ 4 := by
    show max ns 1 ≤ _
    norm_num at h ⊢; omega
  have s1 : 1 ≤ Check.width ns 1 ∧ Check.before ns 1 ≤ Check.width ns 1 ^ 4 := Check.least_spec 3 _
  have w1 : Check.width ns 1 ≤ 32 := least_le_of 3 _ 32 (by norm_num) b1
  have b2 : Check.before ns 2 ≤ 32 ^ 3 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Check.before_succ _ _ (by norm_num)]
    exact (ceil_div_le _ _ _ s1.1 (by rw [← pow_succ']; exact s1.2)).trans (Nat.pow_le_pow_left w1 3)
  have s2 : 1 ≤ Check.width ns 2 ∧ Check.before ns 2 ≤ Check.width ns 2 ^ 3 := Check.least_spec 2 _
  have w2 : Check.width ns 2 ≤ 32 := least_le_of 2 _ 32 (by norm_num) b2
  have b3 : Check.before ns 3 ≤ 32 ^ 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Check.before_succ _ _ (by norm_num)]
    exact (ceil_div_le _ _ _ s2.1 (by rw [← pow_succ']; exact s2.2)).trans (Nat.pow_le_pow_left w2 2)
  have s3 : 1 ≤ Check.width ns 3 ∧ Check.before ns 3 ≤ Check.width ns 3 ^ 2 := Check.least_spec 1 _
  have w3 : Check.width ns 3 ≤ 32 := least_le_of 1 _ 32 (by norm_num) b3
  have b4 : Check.before ns 4 ≤ 32 ^ 1 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Check.before_succ _ _ (by norm_num)]
    exact (ceil_div_le _ _ _ s3.1 (by rw [← pow_succ']; exact s3.2)).trans (Nat.pow_le_pow_left w3 1)
  have w4 : Check.width ns 4 ≤ 32 := least_le_of 0 _ 32 (by norm_num) b4
  have hw : ∀ k ∈ Icc 1 4, Check.width ns k ≤ 32 := by
    intro k hk; simp only [mem_Icc] at hk
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hw, fun k hk => by have := hw k hk; norm_num; omega, ?_, ?_⟩
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [Check.count] <;> omega
  · simp only [Check.draws, Check.offset, Check.count]
    norm_num
    omega
end Stateless.Steps
