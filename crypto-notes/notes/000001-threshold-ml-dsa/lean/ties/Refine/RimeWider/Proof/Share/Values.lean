import Refine.RimeWider.Proof.Share.Finish
import Refine.RimeWider.Proof.Share.Count
import Refine.RimeWider.Proof.Share.Residuals
/-! # The words of a party's pieces and noises as sums of the specification -/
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
open Sums (get_mem)

/-- What the bounds on rests read of a row. -/
def Fine (ρ : Row) : Prop :=
  match ρ.estimates with
  | .weighed β₀ β₁ β₂ => ρ.s ≤ 3 ∧ (∀ a < 3, [β₀, β₁, β₂][a]! < 2 ^ 18) ∧ ρ.many ≤ 276 ∧
      ∀ k < 10, 1 ≤ k → ρ.L * weightOf ρ.g ρ.s [β₀, β₁, β₂] k ≤ 2 ^ 30
  | .family _ => ρ.family = 0 ∧ ρ.L * ρ.most ≤ 2 ^ 20
theorem fine {ρ : Row} (h : ρ ∈ rows) : Fine ρ := by
  obtain ⟨ρ, h9, z₀, rfl⟩ := rows_cases h
  simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h9
  rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases z₀
  iterate 10 exact ⟨by decide, by decide, by decide, by decide⟩
  all_goals
    refine ⟨rfl, ?_⟩
    rw [Row.most, if_pos (by rfl), Nat.choose_eq_descFactorial_div_factorial]
    decide

theorem modEq_sum {ι : Type} {n : ℤ} (s : Finset ι) {f g : ι → ℤ} (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD n] := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self _ _)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
/-- Weights on classes are weights on pieces. -/
theorem weighed_classes {g : ℕ} {held : List U64} {pieces : List I32} {s : U64} {v : List I64} (h : Classes g held pieces s v)
    (hm : ∀ m < held.length, 1 ≤ meet held s m ∧ meet held s m ≤ g) (W : ℕ → ℤ) {c : ℕ} (hc : c < 2816) :
    weighed W v g c ≡ ∑ m ∈ range held.length, W (meet held s m) * wd pieces (2816 * m + c) [ZMOD 2 ^ 64] := by
  refine (modEq_sum _ fun k hk => (h.2 k (Finset.mem_range.1 hk) c hc).mul_left _).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := range held.length) (t := range g) (g := fun m => meet held s m - 1) fun m hm' => by
    have := hm m (Finset.mem_range.1 hm'); exact Finset.mem_range.2 (by omega)]
  refine congrArg (· % 2 ^ 64) (Finset.sum_congr rfl fun k _ => ?_)
  rw [classSum, Finset.mul_sum]
  refine Finset.sum_congr (Finset.filter_congr fun m hm' => ?_) fun m hm' => ?_
  · have := hm m (Finset.mem_range.1 hm'); omega
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm'
    have := hm m (Finset.mem_range.1 h1)
    rw [show meet held s m = k + 1 by omega]
theorem abs_sum_le (n : ℕ) {W x : ℕ → ℤ} {B R : ℤ} (hW : ∀ m < n, |W m| ≤ B) (hx : ∀ m < n, |x m| ≤ R) :
    |∑ m ∈ range n, W m * x m| ≤ B * (n * R) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (B * R) fun m hm => ?_).trans_eq ?_)
  · have hm := Finset.mem_range.1 hm
    rw [abs_mul]
    exact mul_le_mul (hW m hm) (hx m hm) (abs_nonneg _) ((abs_nonneg _).trans (hW m hm))
  · rw [Finset.card_range, nsmul_eq_mul]; ring
theorem coef_far (x : Pair) {p : ℕ} (h : 2816 ≤ p) : coef x p = 0 := by unfold coef; split_ifs <;> first | rfl | omega
theorem small_of {B : ℤ} {x : Pair} (h0 : 0 ≤ B) (h : ∀ p < 2816, |coef x p| ≤ B) : Small B x := fun p => by
  by_cases c : p < 2816
  exacts [h p c, by rw [coef_far x (by omega), abs_zero]; exact h0]
theorem coef_minus (x y : Pair) (p : ℕ) : coef (x - y) p = coef x p - coef y p := by unfold coef; split_ifs <;> simp
theorem coef_nat (a : ℕ) (x : Pair) (p : ℕ) : coef (a • x) p = a * coef x p := by rw [← natCast_zsmul, coef_times]
theorem get_of {l : List ℕ} {m : ℕ} (h : m < l.length) : l[m]! ∈ l := by rw [getElem!_pos l m h]; exact List.getElem_mem h

variable {φ : Fns} {ρ : Row} (hF : Fills φ ρ) (hρ : ρ ∈ rows) {i : ℕ} {held : List U64} {pieces : List I32}
  {noises : List (U64 × alloc.vec.Vec SignedPoly)} {p ζ : ℕ → Pair}
include hρ
theorem within : Icc 1 ρ.N ⊆ Icc 1 64 := Finset.Icc_subset_Icc_right (tame hρ).sizes.2.2.1
/-- The pieces of one party are small together. -/
theorem pieces_small : ((ρ.held φ i).length : ℤ) * reach ρ.piece ≤ 2 ^ 31 := by
  have r := (tame hρ).reach.2.2.2
  have l : ((ρ.held φ i).length : ℤ) ≤ ρ.most := by exact_mod_cast held_length hρ i
  by_cases c : 0 ≤ reach ρ.piece
  · exact (mul_le_mul_of_nonneg_right l c).trans r.le
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)).trans (by positivity)
omit hρ in
theorem held_words (hp : Pieces φ ρ i held pieces p) : held.length = (ρ.held φ i).length ∧
    ∀ m < (ρ.held φ i).length, ∀ c < 2816, wd pieces (2816 * m + c) = coef (p (ρ.held φ i)[m]!) c :=
  ⟨by simpa [nats] using congrArg List.length hp.held, fun m hm c hc => by
    rw [wd, hp.pieces.2 m (by simpa using hm) c hc, map_get _ _ hm]⟩
include hF
theorem held_meet (hp : Pieces φ ρ i held pieces p) (s : U64) {m : ℕ} (hm : m < (ρ.held φ i).length) :
    meet held s m = ((ρ.holders φ)[(ρ.held φ i)[m]!]! ∩ setOf s.val).card := by
  rw [meet, (hp.held.get (fun S hS => ?_) (by simpa using hm)).2, map_get _ _ hm]
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hS
  exact (holders_mem hF hρ (get_mem (mem_holding.1 hm').1)).2.trans (within hρ)
theorem meet_range (hp : Pieces φ ρ i held pieces p) {s : U64} (hs : ρ.Quorum (setOf s.val)) :
    ∀ m < held.length, 1 ≤ meet held s m ∧ meet held s m ≤ min ρ.g ρ.T := fun m hm => by
  rw [(held_words hp).1] at hm
  rw [held_meet hF hρ hp s hm]
  exact meets hF hρ (get_mem (mem_holding.1 (get_of hm)).1) hs
/-- A sum over the held words, weighed by the number of holders in s. -/
theorem held_sum (hp : Pieces φ ρ i held pieces p) (s : U64) (W : ℕ → ℤ) {c : ℕ} (hc : c < 2816) :
    ∑ m ∈ range held.length, W (meet held s m) * wd pieces (2816 * m + c) =
      ((ρ.held φ i).map fun m => W ((ρ.holders φ)[m]! ∩ setOf s.val).card * coef (p m) c).sum := by
  rw [sum_places, (held_words hp).1]
  exact Finset.sum_congr rfl fun m hm => by
    rw [held_meet hF hρ hp s (Finset.mem_range.1 hm), (held_words hp).2 m (Finset.mem_range.1 hm) c hc]
omit hF in
theorem held_bound (hp : Pieces φ ρ i held pieces p) (s : U64) {W : ℕ → ℤ} {B : ℤ} (h0 : 0 ≤ B)
    (hW : ∀ m < held.length, |W (meet held s m)| ≤ B) {c : ℕ} (hc : c < 2816) :
    |∑ m ∈ range held.length, W (meet held s m) * wd pieces (2816 * m + c)| ≤ B * 2 ^ 31 := by
  obtain ⟨e, w⟩ := held_words hp
  refine (abs_sum_le (R := reach ρ.piece) _ hW fun m hm => ?_).trans (mul_le_mul_of_nonneg_left (e ▸ pieces_small hρ) h0)
  rw [w m (e ▸ hm) c hc]
  exact hp.small _ (get_of (e ▸ hm)) c
theorem own_words (hn : Noises φ ρ i noises ζ) (s : U64) (hi : i ∈ setOf s.val) : noises.length = (ρ.own φ i).length ∧
    ∀ g < (ρ.own φ i).length, further noises s i g = ((ρ.groups φ)[(ρ.own φ i)[g]!]! ∩ setOf s.val).card - 1 ∧
      further noises s i g < ρ.s ∧ IsVec (noises[g]!).2.val (ζ (ρ.own φ i)[g]!) ∧ Small (reach ρ.noise) (ζ (ρ.own φ i)[g]!) := by
  have ln := hn.length_eq
  refine ⟨ln, fun g hg => ?_⟩
  have k := List.forall₂_iff_get.1 hn |>.2 g (by omega) hg
  simp only [List.get_eq_getElem] at k
  rw [← getElem!_pos noises g (by omega), ← getElem!_pos (ρ.own φ i) g hg] at k
  obtain ⟨m1, m2⟩ := mem_holding.1 (show (ρ.own φ i)[g]! ∈ holding (ρ.groups φ) {i} from get_of hg)
  obtain ⟨g1, g2⟩ := groups_mem hF hρ (get_mem m1)
  have e : further noises s i g = ((ρ.groups φ)[(ρ.own φ i)[g]!]! ∩ setOf s.val).card - 1 := by
    rw [further, k.1, setOf_bitset (g2.trans (within hρ)),
      Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨Finset.singleton_subset_iff.1 m2, hi⟩)]
  have := Finset.card_le_card (Finset.inter_subset_left (s₁ := (ρ.groups φ)[(ρ.own φ i)[g]!]!) (s₂ := setOf s.val))
  have := (tame hρ).sizes
  exact ⟨e, by omega, k.2⟩
end Refine.RimeWider.Share
