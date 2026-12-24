import Refine.SeedEngine.Proof.Primes.Laws
import Refine.SeedEngine.Proof.Check.Base
/-! # Groups of residues modulo P as elements of the check ring -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Words.Primes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blend)
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

/-- The words l are the elements y. -/
abbrev Sixes (l : List prime.Six) (y : List Six) : Prop := Are (fun a : prime.Six => RedP a.val) elSix l y
theorem sixes_self {l : List prime.Six} (h : RedSix l) : Sixes l (elsSix l) := are_self h
theorem grown_nil {r : List prime.Six} {y : List Six} (h : Sixes r y) : Grown [] r y := ⟨r, rfl, h⟩
theorem grown_self (l : List prime.Six) : Grown l l [] := ⟨[], by simp, are_nil (good := fun a : prime.Six => RedP a.val)⟩
theorem grown_length {old r : List prime.Six} {y : List Six} (h : Grown old r y) : r.length = old.length + y.length := by
  obtain ⟨v, rfl, -, rfl⟩ := h
  simp [elsSix]
theorem grown_push {old r : List prime.Six} {y : List Six} {c : prime.Six} {z : Six} (h : Grown old r y) (hc : IsSix c z) :
    Grown old (r ++ [c]) (y ++ [z]) := by
  obtain ⟨v, rfl, h⟩ := h
  exact ⟨v ++ [c], by simp, Are.push (good := fun a : prime.Six => RedP a.val) h hc⟩
/-- Pushes the next item of a list that is given by a function. -/
theorem push_next {old : List prime.Six} {y : List Six} {f : ℕ → Six} {k : ℕ} (v : alloc.vec.Vec prime.Six) (c : prime.Six)
    (h : Grown old v.val (y ++ (List.range k).map f)) (hc : IsSix c (f k)) (hl : old.length + y.length + k < Usize.max) :
    alloc.vec.Vec.push v c ⦃ r => Grown old r.val (y ++ (List.range (k + 1)).map f) ⦄ := by
  have := grown_length h
  simp only [List.length_append, List.length_map, List.length_range] at this
  refine spec_mono (alloc.vec.Vec.push_spec v c (by omega)) fun r e => ?_
  rw [e, List.range_succ, List.map_append, ← List.append_assoc]
  exact grown_push h hc

/-- Lane i of some words. -/
def word (l : List U64) (i : ℕ) : Six := ((nats l)[i]! : ℕ)
theorem word_eq (l : List U64) (i : ℕ) : word l i = inSix (resP l[i]!) := by rw [word, nats_get, inSix_resP]
theorem word_past {l : List U64} {i : ℕ} (h : l.length ≤ i) : word l i = 0 := by
  rw [word, getElem!_neg (nats l) i (by simpa using h)]; exact Nat.cast_zero
theorem wordAt_eq (l : List store.Data) (w : ℕ) : wordAt Six l w = word (words l w) := rfl
/-- The lanes of group g along the basis. -/
def along6 (c : ℕ → Six) (g : ℕ) : Six := ∑ a ∈ range 6, c (6 * g + a) * genS ^ a
theorem along6_sub (c d : ℕ → Six) (g : ℕ) : along6 (fun i => c i - d i) g = along6 c g - along6 d g := by
  simp only [along6, sub_mul, sum_sub_distrib]
theorem along6_add (c d : ℕ → Six) (g : ℕ) : along6 (fun i => c i + d i) g = along6 c g + along6 d g := by
  simp only [along6, add_mul, sum_add_distrib]
theorem along6_zero (g : ℕ) : along6 (fun _ => 0) g = 0 := by simp [along6]
/-- The coefficients of r are the lanes of group g, with zeros past the end. -/
def Grp (r : prime.Six) (l : List U64) (g : ℕ) : Prop := RedP r.val ∧ ∀ a < 6, inSix (resP r.val[a]!) = word l (6 * g + a)
theorem Grp.isSix {r : prime.Six} {l : List U64} {g : ℕ} (h : Grp r l g) : IsSix r (along6 (word l) g) :=
  ⟨h.1, sum_congr rfl fun a ha => by rw [h.2 a (mem_range.1 ha)]⟩

theorem group_spec (v : Slice U64) (g : Usize) (hv : RedP v.val) (hg : 6 * g.val ≤ v.val.length) :
    check.primes.group v g ⦃ r => Grp r v.val g.val ⦄ := by
  have := v.property
  have lv : v.len.val = v.val.length := by simp
  unfold check.primes.group
  rw [defaultSix_eq, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_bind (Pₘ := fun n : Usize => n.val = min 6 (v.val.length - 6 * g.val)) ?_ fun n en => ?_
  · split
    · step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      scalar_tac
    · exact (spec_ok _).2 (by scalar_tac)
  simp only [core.array.Array.index_mut, bind_assoc]
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec _ _ (by simp; omega)) ?_
  rintro ⟨s, back⟩ ⟨-, ls, hb⟩
  simp only [bind_tc_ok]
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨s1, h1, l1⟩
  have l2 : s1.val.length = n.val := by have : s1.val.length = _ := l1; omega
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s s1 (ls.trans l2.symm)) fun s2 h2 => (spec_ok _).2 ?_
  have key : ∀ a < 6, (Array.from_slice (Array.repeat 6#usize 0#u64) (back s2)).val[a]! = v.val[6 * g.val + a]! := fun a ha => by
    rw [Array.from_slice_val _ _ (by rw [hb]; simp), hb, h2]
    by_cases c : a < n.val
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), h1, Nat.sub_zero, List.getElem!_slice _ _ _ _ (by omega), e3]
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), getElem!_neg v.val _ (by omega), to_slice_val, Array.repeat_val,
        getElem!_pos _ _ (by simpa using ha), List.getElem_replicate]; rfl
  exact ⟨redP_of fun a ha => key a (by simpa using ha) ▸ redP_get hv _, fun a ha => by rw [key a ha, word_eq]⟩

theorem wide_words {l : List store.Data} {w : ℕ} (h : w < l.length) : wideOf l[w] = words l w := by
  unfold words
  rw [List.getElem?_eq_getElem h]
  cases l[w] <;> rfl
/-- The words of a wire and of a public vector. -/
theorem point_words {β : Type} (s : store.Store) (w : Wire) (h : w.val < s.points.val.length) {f : Slice U64 → Result β} {post : β → Prop}
    (hf : ∀ v : Slice U64, v.val = words s.points.val w.val → f v ⦃ post ⦄) :
    (do let d ← store.Store.point s w; let v ← store.Data.wide d; f v) ⦃ post ⦄ :=
  spec_bind (point_spec s w h) fun d e => spec_bind (wide_spec d) fun v ev => hf v (by rw [ev, e, wide_words])
theorem public_words {β : Type} (s : store.Store) (w : Public) (h : w.val < s.publics.val.length) {f : Slice U64 → Result β} {post : β → Prop}
    (hf : ∀ v : Slice U64, v.val = words s.publics.val w.val → f v ⦃ post ⦄) :
    (do let d ← store.Store.public s w; let v ← store.Data.wide d; f v) ⦃ post ⦄ :=
  spec_bind (public_spec s w h) fun d e => spec_bind (wide_spec d) fun v ev => hf v (by rw [ev, e, wide_words])
theorem lanes_spec {s : store.Store} {c : ℕ} (w : Wire) (g : Usize) (h : HasP s.points.val w.val c) (hg : 6 * g.val ≤ c) :
    check.primes.lanes s w g ⦃ r => Grp r (words s.points.val w.val) g.val ⦄ := by
  unfold check.primes.lanes
  exact point_words s w h.1.1 fun v e => e ▸ group_spec v g (e ▸ h.2) (by rw [e, h.1.2]; exact hg)

theorem products_spec (x y : prime.Six) (hx : RedP x.val) (hy : RedP y.val) : check.primes.products x y ⦃ r =>
    IsSix r (∑ a ∈ range 6, inSix (resP x.val[a]!) * inSix (resP y.val[a]!) * genS ^ a) ⦄ := by
  unfold check.primes.products check.primes.products_loop
  refine spec_bind (each_six _ (fun o => (x, y, o)) (fun i v => IsP v (resP x.val[i]! * resP y.val[i]!)) _ ?_ ?_) fun r h => ?_
  · intro i it it' o hi e _
    simp only [check.primes.products_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec x i hi) fun u eu => spec_bind (at_spec y i hi) fun v ev => ?_
    subst eu ev
    refine spec_bind (mulP _ _ (isP_self (redP_get hx _)) (isP_self (redP_get hy _))) fun w hw => ?_
    exact spec_bind (Array.update_spec o i w (by simpa using hi)) fun _ e => (spec_ok _).2 ⟨w, hw, by rw [e]⟩
  · intro it it' o e
    simp [check.primes.products_loop.body, e]
  · exact (spec_ok _).2 (isSix_of _ h (by simp only [inSix_mul]))
theorem Grp.products {x y : prime.Six} {l l' : List U64} {g g' : ℕ} (hx : Grp x l g) (hy : Grp y l' g') : check.primes.products x y ⦃ r =>
    IsSix r (∑ a ∈ range 6, word l (6 * g + a) * word l' (6 * g' + a) * genS ^ a) ⦄ :=
  spec_mono (products_spec x y hx.1 hy.1) fun _ h => by
    rwa [sum_congr rfl fun a ha => by rw [hx.2 a (mem_range.1 ha), hy.2 a (mem_range.1 ha)]] at h

theorem unit_spec (a : Usize) (h : a.val < 6) : check.primes.unit a ⦃ r => IsSix r (genS ^ a.val) ⦄ := by
  unfold check.primes.unit
  rw [defaultSix_eq, bind_tc_ok]
  refine spec_bind (Array.update_spec _ a 1#u64 (by simpa using h)) fun r e => (spec_ok _).2 ?_
  refine isSix_of (fun i => if i = a.val then 1 else 0) (fun i hi => ?_) ?_
  · by_cases c : a.val = i
    · subst c; rw [e, set_same _ _ _ h, if_pos rfl]; exact isP_one
    · rw [e, set_other _ _ _ c, if_neg (Ne.symm c)]
      exact isP_of_val (n := 0) (by rw [Array.repeat_val]; exact replicate_zero rfl _ _) wideP_pos |>.imp id fun e => e.trans Nat.cast_zero
  · rw [sum_eq_single a.val (fun b _ ne => by rw [if_neg ne, inSix_zero, zero_mul]) (fun c => absurd (mem_range.2 h) c), if_pos rfl,
      inSix_one, one_mul]
theorem one_spec : check.primes.unit 0#usize ⦃ r => IsSix r 1 ⦄ := spec_mono (unit_spec _ (by simp)) fun _ h => by simpa using h

theorem wipe_sixes {N : Usize} (a : Array prime.Six N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket prime.Six.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Refine.Mldsa.each_returns (zeroize.Zeroize.Blanket prime.Six.Insts.ZeroizeDefaultIsZeroes).zeroize
    (fun _ => ⟨_, defaultSix_eq⟩) a.val
  simp only [Array.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok, spec_ok]

end Refine.SeedEngine.Batch.Words.Primes
