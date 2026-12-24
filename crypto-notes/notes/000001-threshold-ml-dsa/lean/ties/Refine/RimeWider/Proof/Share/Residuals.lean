import Refine.RimeWider.Proof.Share.Means
/-! # The residuals are the means of the pieces -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range Icc)

theorem coef_zero (p : ℕ) : coef 0 p = 0 := by unfold coef; split_ifs <;> rfl
theorem coef_plus (x y : Pair) (p : ℕ) : coef (x + y) p = coef x p + coef y p := by unfold coef; split_ifs <;> simp
theorem coef_times (a : ℤ) (x : Pair) (p : ℕ) : coef (a • x) p = a * coef x p := by unfold coef; split_ifs <;> simp
theorem coef_list {α : Type} (l : List α) (f : α → Pair) (p : ℕ) : coef (l.map f).sum p = (l.map fun a => coef (f a) p).sum := by
  induction l with
  | nil => exact coef_zero p
  | cons a l ih => rw [List.map_cons, List.sum_cons, coef_plus, ih, List.map_cons, List.sum_cons]
theorem coef_each (f : ℤ → ℤ) (x : Pair) {p : ℕ} (h : p < 2816) : coef (onEach f x) p = f (coef x p) := by
  unfold coef onEach; split_ifs <;> first | rfl | omega
/-- A sum over a list, by places. -/
theorem sum_places {α : Type} [Inhabited α] (l : List α) (f : α → ℤ) : (l.map f).sum = ∑ g ∈ range l.length, f l[g]! := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.map_append, List.sum_append, ih, List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun g hg => by
        have := Finset.mem_range.1 hg
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left this]
    · simp
theorem sum_filter_places {α : Type} [Inhabited α] (l : List α) (P : α → Prop) [DecidablePred P] (f : α → ℤ) :
    ((l.filter (P ·)).map f).sum = ∑ g ∈ range l.length with P l[g]!, f l[g]! := by
  rw [Finset.sum_filter, ← sum_places l fun a => if P a then f a else 0]
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : P a <;> simp [c, ← ih]
theorem map_get {α β : Type} [Inhabited α] [Inhabited β] (l : List α) (f : α → β) {m : ℕ} (h : m < l.length) :
    (l.map f)[m]! = f l[m]! := by
  rw [getElem!_pos _ m (by simpa using h), getElem!_pos l m h, List.getElem_map]
theorem flat_get {α β : Type} [Inhabited α] [Inhabited β] (f : α → β → ℤ) (k : List β) :
    ∀ (l : List α) {m g : ℕ}, m < l.length → g < k.length → (l.flatMap fun a => k.map (f a))[m * k.length + g]! = f l[m]! k[g]!
  | a :: l, 0, g, _, hg => by
    rw [List.flatMap_cons, zero_mul, zero_add, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by simpa using hg),
      ← List.getElem!_eq_getElem?_getD, map_get _ _ hg]; rfl
  | a :: l, m + 1, g, hm, hg => by
    rw [List.flatMap_cons, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_map]; nlinarith),
      ← List.getElem!_eq_getElem?_getD, List.length_map, show (m + 1) * k.length + g - k.length = m * k.length + g by
        rw [Nat.succ_mul]; omega, flat_get f k l (by simpa using hm) hg]; rfl
theorem flat_length {α β : Type} (f : α → β → ℤ) (k : List β) (l : List α) :
    (l.flatMap fun a => k.map (f a)).length = l.length * k.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons, Nat.succ_mul, add_comm]
/-- The places that hold a group of party i are among those of the pieces that i holds. -/
theorem holding_held (l : List Parties) {G : Parties} {i : ℕ} (h : i ∈ G) : holding l G = (holding l {i}).filter (G ⊆ l[·]!) := by
  rw [holding, holding, List.filter_filter]
  refine List.filter_congr fun m _ => ?_
  generalize l[m]! = U
  by_cases c : G ⊆ U
  · simp [c, c h]
  · simp [c]

variable {φ : Fns} {x : params.Row} {ρ : Row} (hF : Fills φ ρ) (h : IsRow x ρ) (i : U16)
  (held : Slice U64) (pieces : Slice I32) (noises : Slice (U64 × alloc.vec.Vec SignedPoly)) {p ζ : ℕ → Pair}
include hF h
theorem residuals_of (hp : Pieces φ ρ i.val held.val pieces.val p)
    (hn : Noises φ ρ i.val noises.val ζ) (weights : Slice I64)
    (hw : ints weights.val = (ρ.held φ i.val).flatMap fun m => (ρ.own φ i.val).map (φ.weights ρ.plain.title i.val m)) :
    share.residuals held pieces noises weights
      ⦃ v => Stacked v.val ((ρ.held φ i.val).map (mean φ ρ i.val (estimate φ ρ p ζ))) ⦄ := by
  have hρ := h.listed
  have T := tame hρ
  have N64 : Icc 1 ρ.N ⊆ Icc 1 64 := Finset.Icc_subset_Icc_right T.sizes.2.2.1
  set H := ρ.held φ i.val with eH
  set O := ρ.own φ i.val with eO
  have lh : held.val.length = H.length := by simpa [nats] using congrArg List.length hp.held
  have ln : noises.val.length = O.length := hn.length_eq
  have mH : ∀ m < H.length, H[m]! < (ρ.holders φ).length := fun m hm =>
    (mem_holding.1 (by rw [getElem!_pos H m hm]; exact List.getElem_mem hm)).1
  have mO : ∀ g < O.length, O[g]! < (ρ.groups φ).length ∧ i.val ∈ (ρ.groups φ)[O[g]!]! := fun g hg => by
    have := mem_holding.1 (show O[g]! ∈ ρ.own φ i.val by rw [getElem!_pos O g hg]; exact List.getElem_mem hg)
    exact ⟨this.1, Finset.singleton_subset_iff.1 this.2⟩
  have sH : ∀ m < H.length, setOf (held.val[m]!).val = (ρ.holders φ)[H[m]!]! := fun m hm => by
    rw [(hp.held.get (fun S hS => ?_) (by simpa using hm)).2, map_get _ _ hm]
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hS
    have := (mem_holding.1 hm').1
    rw [getElem!_pos (ρ.holders φ) _ this]
    exact (holders_mem hF hρ (List.getElem_mem this)).2.trans N64
  have nO : ∀ g < O.length, setOf (noises.val[g]!).1.val = (ρ.groups φ)[O[g]!]! ∧ IsVec (noises.val[g]!).2.val (ζ O[g]!) := fun g hg => by
    have k := List.forall₂_iff_get.1 hn |>.2 g (by omega) hg
    simp only [List.get_eq_getElem] at k
    rw [getElem!_pos noises.val g (by omega), getElem!_pos O g hg]
    refine ⟨?_, k.2.1⟩
    have l := (mO g hg).1
    rw [getElem!_pos O g hg] at l
    rw [k.1, setOf_bitset]
    have u := (groups_mem hF hρ (List.getElem_mem l)).2.trans N64
    rwa [← getElem!_pos (ρ.groups φ) _ l] at u
  have wP : ∀ m < H.length, ∀ c < 2816, wd pieces.val (2816 * m + c) = coef (p H[m]!) c := fun m hm c hc => by
    rw [wd, hp.pieces.2 m (by simpa using hm) c hc, map_get _ _ hm]
  have lH : H.length ≤ ρ.most := held_length hρ _
  have lO : O.length ≤ ρ.many := own_length hρ _
  have lw : weights.val.length = H.length * O.length := by rw [← ints_length, hw, flat_length]
  refine spec_mono (residuals_words held pieces noises weights (by have := T.counts.1; omega) (by have := T.counts.2.1; omega)
    (by rw [hp.pieces.1, List.length_map, lh]) (fun g hg => (nO g (by omega)).2.1) (by rw [lw, lh, ln]) fun c hc => ?_) ?_
  · have one : ∀ m ∈ range held.val.length, |wd pieces.val (2816 * m + c)| ≤ reach ρ.piece := fun m hm => by
      have hm : m < H.length := lh ▸ Finset.mem_range.1 hm
      rw [wP m hm c hc]
      exact hp.small _ (by rw [getElem!_pos H m hm]; exact List.getElem_mem hm) c
    have all := Finset.sum_le_card_nsmul _ _ _ one
    rw [Finset.card_range, nsmul_eq_mul, lh] at all
    have r := T.reach.2.2.2
    have l : (H.length : ℤ) ≤ ρ.most := by exact_mod_cast lH
    rw [lh]
    by_cases c0 : 0 ≤ reach ρ.piece
    · have := mul_le_mul_of_nonneg_right l c0
      omega
    · have : (H.length : ℤ) * reach ρ.piece ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      omega
  · rintro v ⟨v1, v2⟩
    refine ⟨by rw [v1, List.length_map, lh], fun m hm c hc => ?_⟩
    have hm : m < H.length := by simpa using hm
    rw [map_get _ _ hm, mean, coef_each _ _ hc, coef_list, sum_places]
    refine (v2 m (by omega) c hc).trans (congrArg (Int.bmod · (2 ^ 64)) ?_)
    rw [ln]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg := Finset.mem_range.1 hg
    have r : m * O.length + g < weights.val.length := by rw [lw]; nlinarith
    have eW : wd weights.val (m * O.length + g) = φ.weights ρ.plain.title i.val H[m]! O[g]! := by
      rw [← flat_get (fun a b => φ.weights ρ.plain.title i.val a b) O H hm hg, ← hw, ints, map_get _ _ r]; rfl
    rw [coef_times, eW, estimateOf, estimate, if_pos (mO g hg).1, coef_plus, (nO g hg).2.2 c hc, (nO g hg).1, coef_list,
      holding_held _ (mO g hg).2, sum_filter_places _ fun a => (ρ.groups φ)[O[g]!]! ⊆ (ρ.holders φ)[a]!, lh]
    congr 2
    refine Finset.sum_congr (Finset.filter_congr fun m' hm' => by rw [sH m' (Finset.mem_range.1 hm')]; rfl) fun m' hm' => ?_
    exact wP m' (Finset.mem_range.1 (Finset.mem_filter.1 hm').1) c hc
end Refine.RimeWider.Share
