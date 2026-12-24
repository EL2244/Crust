import Refine.LargeEngine.Statement.Wedge
import Refine.LargeEngine.Proof.Supply.Kit
import Refine.LargeEngine.Proof.Keys
import Refine.LargeEngine.Proof.Weighs.Unknowns
import Refine.LargeEngine.Proof.Weighs.Weights
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Gr.Base
/-! Sizes, tied receivers, lengths of lists, and groups of three. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)

theorem slotsOf_pos {t : Terms} (v : Valid t) (κ : Kind) : 1 ≤ slotsOf t κ ∧ slotsOf t κ ≤ t.slots.val := by
  have := v.slots
  cases κ <;> simp only [slotsOf] <;> (try split) <;> omega
/-- The sizes that valid terms give. -/
theorem sizes_facts {t : Terms} (v : Valid t) (κ : Kind) : degreeIn t κ + 1 = t.f.val + slotsOf t κ ∧ 1 ≤ degreeIn t κ ∧
    degreeIn t κ + 2 + perDeal t κ = t.n.val ∧ t.n.val + t.slots.val ≤ 256 ∧ 1 ≤ slotsOf t κ ∧ slotsOf t κ ≤ t.slots.val := by
  have := slotsOf_pos v κ
  have := sizes v
  simp only [degreeIn, perDeal] at *
  omega
theorem min_val (a b : Usize) : (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
theorem max_val (a b : Usize) : (core.cmp.impls.OrdUsize.max a b).val = max a.val b.val := by
  simp only [core.cmp.impls.OrdUsize.max]; split <;> scalar_tac
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem nats_length {ty : UScalarTy} (l : List (UScalar ty)) : (nats l).length = l.length := List.length_map ..
theorem nats_push {ty : UScalarTy} (l : List (UScalar ty)) (x : UScalar ty) : nats (l ++ [x]) = nats l ++ [x.val] := by simp [nats]
theorem tied_length {t : Terms} (v : Valid t) (κ : Kind) {j : ℕ} (hj : j < t.n.val) : (tied t κ j).length = perDeal t κ := by
  have := sizes_facts v κ
  have e : (tied t κ j).toFinset = (Ico (degreeIn t κ + 1) t.n.val).erase (max j (degreeIn t κ + 1)) := by
    ext l; simp [tied]; omega
  rw [← List.toFinset_card_of_nodup (l := tied t κ j) (List.nodup_range.filter _), e, card_erase_of_mem (by simp; omega), Nat.card_Ico]
  omega
theorem tied_at {t : Terms} (v : Valid t) (κ : Kind) {j i : ℕ} (hj : j < t.n.val) (hi : i < perDeal t κ) :
    degreeIn t κ < (tied t κ j).getD i 0 ∧ (tied t κ j).getD i 0 < t.n.val := by
  have l : i < (tied t κ j).length := tied_length v κ hj ▸ hi
  have := List.mem_filter.1 (List.getElem_mem l)
  rw [List.getD_eq_getElem _ _ l]
  simp only [List.mem_range, decide_eq_true_eq] at this
  exact ⟨this.2.1, this.1⟩
/-- A group has three rising members, and the holder is one of them. -/
theorem group_shape {n j : ℕ} {g : List ℕ} (hj : j < n) (h : g ∈ groupsOf n j) :
    ∃ a b c, g = [a, b, c] ∧ a < b ∧ b < c ∧ c < n ∧ (j = a ∨ j = b ∨ j = c) := by
  simp only [groupsOf, others, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨b, hb, a, ha, rfl⟩ := h
  exact ⟨_, _, _, rfl, by omega, by omega, by omega, by omega⟩
theorem three (a : Array U8 3#usize) : nats a.val = [a.val[0]!.val, a.val[1]!.val, a.val[2]!.val] := by
  obtain ⟨x, y, z, e⟩ := List.length_eq_three.1 (show a.val.length = 3 from a.property)
  rw [e]; rfl
theorem wide_byte (x : U8) : (UScalar.cast .Usize x).val = x.val := by scalar_tac

variable [W : Fact Words64]
omit W in
@[step] theorem sizes_spec (t : Terms) (κ : Kind) (v : Valid t) :
    wedge.sizes t κ ⦃ d s => d.val = degreeIn t κ ∧ s.val = perDeal t κ ⦄ := by
  have := sizes_facts v κ
  have := @usize_big
  unfold wedge.sizes
  step*
  omega
omit W in
@[step] theorem listed_spec (words s i : Usize) (h : 0 < s.val) (hi : i.val ≤ s.val) :
    wedge.listed words s i ⦃ r => r.val = listedAt words.val s.val i.val ⦄ := by
  have a := Nat.div_add_mod' words.val s.val
  have b := Nat.mul_le_mul_left (words.val / s.val) hi
  unfold wedge.listed
  step*
  simp only [listedAt, min_val, *]
omit W in
@[step] theorem tied_spec (t : Terms) (κ : Kind) (v : Valid t) (d p : Usize) (hd : d.val = degreeIn t κ) :
    wedge.tied t d p ⦃ r => nats r.val = tied t κ p.val ⦄ := by
  have := sizes_facts v κ
  have := @usize_big
  unfold wedge.tied wedge.tied_loop
  step as ⟨i, hi⟩
  refine index_loop _ (fun k s => degreeIn t κ < k ∧
    nats s.val = (List.range k).filter fun l => degreeIn t κ < l ∧ l ≠ max p.val (degreeIn t κ + 1)) _ _ _ _ (by omega) ⟨by omega, ?_⟩ ?_ ?_
  · symm; simp [nats]; omega
  · rintro j it it' s hj nx ⟨h1, h2⟩
    have l : s.val.length ≤ j.val := by
      rw [← nats_length, h2]; exact (List.length_filter_le ..).trans (List.length_range).le
    simp only [wedge.tied_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hb : b.val = max p.val (degreeIn t κ + 1) := by rw [hb, max_val, ha, hd]
    rw [List.range_succ, List.filter_append, ← h2]
    split
    · rename_i c
      rw [bne_val, hb] at c
      step as ⟨u, hu⟩
      exact ⟨u, rfl, by omega, by rw [hu, nats_push, List.filter_cons_of_pos (by simpa using ⟨h1, c⟩), List.filter_nil]⟩
    · rename_i c
      rw [bne_val, hb, not_not] at c
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [List.filter_cons_of_neg (by simp [c]), List.filter_nil, List.append_nil]⟩
  · rintro it it' s nx ⟨-, h⟩
    simp only [wedge.tied_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
@[step] theorem serves_spec (t : Terms) (κ : Kind) (words : Usize) (v : Valid t) (h : words.val < 2 ^ 62) :
    wedge.serves t κ words ⦃ r => (r = true ↔ Serves t κ words.val) ⦄ := by
  have := Calls.wide
  unfold wedge.serves
  step as ⟨d, s, hd, hs⟩
  rcases κ with u | u | u | _
  case Wire => cases u <;> simp [Serves, Wedges, ← hs] <;> split <;> step*
  case Gate => simp [Serves, Wedges, ← hs]; split <;> step*
  all_goals simp [Serves, Wedges]
theorem streams_spec (keys : Slice (Array U8 32#usize)) (t : Terms) (me : Usize) (rid : Array U8 64#usize) (v : Valid t) (hme : me.val < t.n.val)
    (h : keys.val.length ≤ (groupsOf t.n.val me.val).length) :
    wedge.streams keys t me rid ⦃ r => List.Forall₂ From r.val (trioTaps t me.val (keys.val.map fun k => bytes k.val) (bytes rid.val)) ⦄ := by
  have := sizes v
  unfold wedge.streams wedge.streams_loop
  step as ⟨all, ha, _⟩
  have la : all.val.length = (groupsOf t.n.val me.val).length := by rw [← ha, List.length_map]
  have lt : (trioTaps t me.val (keys.val.map fun k => bytes k.val) (bytes rid.val)).length = keys.val.length := by simp [trioTaps, h]
  refine index_loop _ (fun k s => List.Forall₂ From s.val ((trioTaps t me.val (keys.val.map fun k => bytes k.val) (bytes rid.val)).take k))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi nx p
    have hi : i.val < keys.val.length := by simpa using hi
    have ls : s.val.length = i.val := by rw [p.length_eq, List.length_take, lt]; omega
    simp only [wedge.streams_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget all i (by omega), sget keys i hi,
      aget (n := 3#usize) _ 0#usize (by decide), aget (n := 3#usize) _ 1#usize (by decide), aget (n := 3#usize) _ 2#usize (by decide), lift]
    step as ⟨low, hl⟩
    step as ⟨top, ht⟩
    step as ⟨st, hs⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
    step as ⟨u, hu⟩
    refine ⟨u, rfl, ?_⟩
    rw [hu, List.take_succ_eq_append_getElem (by omega)]
    refine List.rel_append p (.cons ?_ .nil)
    simp only [trioTaps, List.getElem_map, List.getElem_zip, ← ha, From, three]
    convert hs using 2
    · rw [bang hi]
    · simp only [wide_byte, bang (show i.val < all.val.length by omega)] at hl ht
      simp only [joined, parts, Array.make, Array.from_val, to_slice_val, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, hl, ends,
        List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]
      rw [← ht, Numbers.le_low]; rfl
  · rintro it it' s nx p
    simp only [wedge.streams_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lt])] at p⟩

end Refine.LargeEngine.Proof.Wedge
