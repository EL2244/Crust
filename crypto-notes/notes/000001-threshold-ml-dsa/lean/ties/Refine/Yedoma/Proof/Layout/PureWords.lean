import Refine.Yedoma.Statement.Layout
import Refine.Yedoma.Proof.Basics
import Refine.Yedoma.Proof.Profile
import Refine.Yedoma.Proof.Sorting.Shapes
import Refine.Yedoma.Proof.Lines.Codes
/-! # The calls of the layout on numbers -/
namespace Refine.Yedoma.Pure
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Words64)
open Deal (Pool Lines pairs)
open profile (Kind)
variable {p : profile.Profile} {o : items.Order}

/-- At most three lots, each of 1 to 64 parts among the first 64. -/
def SmallLots (l : List Lot) : Prop := l.length ≤ 3 ∧ ∀ x ∈ l, 0 < x.count ∧ x.first + x.count ≤ 64
/-- 1 for a carried part. -/
def carries : Named → ℕ | .new _ => 0 | .carried _ => 1

/-- A loop from 0 that appends one item in each turn. -/
theorem push_loop {T α : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (f : T → α) (g : ℕ → α) (n : Usize)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = i.val →
      body (it, x) ⦃ r => ∃ y x', r = cont (it', x') ∧ x'.val = x.val ++ [y] ∧ f y = g i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, alloc.vec.Vec.new T) ⦃ r => r.val.map f = (List.range n.val).map g ⦄ := by
  refine index_loop body (fun k x => x.val.map f = (List.range k).map g) _ 0#usize n _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (hs i it it' x hi e (by simpa using congrArg List.length h)) ?_
    rintro _ ⟨y, x', rfl, h1, h2⟩
    exact ⟨x', rfl, by simp [h1, h, h2, List.range_succ]⟩
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, h⟩
theorem isqrt_spec (x : Usize) : core.num.Usize.isqrt x ⦃ r => r.val = x.val.sqrt ⦄ := by
  simp only [core.num.Usize.isqrt, spec_ok]
  exact usize_mk_val _ ((Nat.sqrt_le_self _).trans (by scalar_tac))
theorem kind_eq (a b : Kind) : profile.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [profile.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, profile.Kind.read_discriminant]
theorem max64 (h : Words64) : Usize.max = 2 ^ 64 - 1 := by
  unfold Words64 at h; simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]
theorem low_val : profile.LOW.val = 1536 := by simp [profile.LOW]
theorem shape_le (k : Kind) : 0 < (shape k).slots ∧ (shape k).slots ≤ 26 ∧ 0 < (shape k).places ∧ (shape k).places ≤ 1536 := by
  cases k <;> decide
theorem shape_words (k : Kind) : profile.Kind.shape k ⦃ s => s.slots.val = (shape k).slots ∧ s.places.val = (shape k).places ⦄ :=
  spec_mono (Proof.shape_spec k) fun s e => by rw [← e]; exact ⟨rfl, rfl⟩
theorem slots_le (hp : (Profile.of p).Valid) : 1 ≤ p.slots.val ∧ p.slots.val ≤ 11 := ⟨hp.slots.1, hp.slots.2.2⟩
/-- The places of a slot lie among the 1536. -/
theorem top_le {P : Profile} (h : 1 ≤ P.slots ∧ P.slots ≤ 11) {s : ℕ} (hs : s < P.slots) :
    (P.top s).1 + (P.top s).2 ≤ 1536 ∧ (P.top s).1 = upTo 1536 P.slots * s := by
  obtain ⟨h1, h2⟩ := h
  simp only [Profile.top]
  generalize P.slots = n at *
  refine ⟨?_, trivial⟩
  split_ifs <;> interval_cases n <;> simp only [upTo] at * <;> omega

@[step] theorem long_lines_spec (h64 : Words64) (c : Usize) (h : c.val < lanes) : layout.long_lines c ⦃ r => r.val = longLines c.val ⦄ := by
  have := max64 h64
  have := Nat.sqrt_le_self c.val
  have hq : (UScalar.cast .Usize mldsa.ring.Q).val = 8380417 := by simp [mldsa.ring.Q]
  simp only [lanes] at h
  unfold layout.long_lines
  step with isqrt_spec as ⟨i, ei⟩
  step as ⟨j, ej⟩
  simp only [lift, bind_tc_ok]
  have : j.val * 8380417 ≤ 2 ^ 25 * 8380417 := Nat.mul_le_mul_right _ (by omega)
  step as ⟨k, ek⟩
  step as ⟨m, em⟩
  · simp [show System.Platform.numBits = 64 from h64]
  have hm : m.val = 7 * 2 ^ 20 := by rw [em]; simp [Usize.size, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from h64]
  step as ⟨r, er⟩
  rw [er, ek, ej, ei, hq, hm]; rfl
@[step] theorem short_lines_spec (h64 : Words64) (c : Usize) (h : c.val < lanes) : layout.short_lines c ⦃ r => r.val = shortLines c.val ⦄ := by
  have := max64 h64
  have := Nat.sqrt_le_self c.val
  simp only [lanes] at h
  unfold layout.short_lines shortLines
  split
  · rename_i e; simp [e]
  · have : c.val ≠ 0 := by scalar_tac
    step with isqrt_spec as ⟨i, ei⟩
    step as ⟨j, ej⟩
    step as ⟨k, ek⟩
    step as ⟨m, em⟩
    step as ⟨r, er⟩
    simp only [this, if_false, er, em, ek, ej, ei, upTo]
@[step] theorem share_spec (hp : (Profile.of p).Valid) (c s : Usize) (h : c.val ≤ 64) (hs : s.val ≤ 32) :
    layout.share p c s ⦃ a b => (a.val, b.val) = share (.of p) c.val s.val ⦄ := by
  have := usize_big
  have := slots_le hp
  unfold layout.share
  step as ⟨e, he⟩
  have : e.val ≤ 64 := by rw [he]; exact Nat.div_le_of_le_mul (by omega)
  have : e.val * s.val ≤ 64 * 32 := Nat.mul_le_mul (by omega) hs
  step as ⟨i, hi⟩
  have he' : upTo c.val (Profile.of p).slots = e.val := he.symm
  simp only [share, he', ← hi]
  split
  · step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    split
    · simp; scalar_tac
    · step as ⟨k, hk⟩; scalar_tac
  · simp only [bind_tc_ok]
    step as ⟨g, hg⟩
    split
    · simp; scalar_tac
    · step as ⟨k, hk⟩; scalar_tac
@[step] theorem rounded_spec (hp : (Profile.of p).Valid) (count a n : Usize) (h : count.val ≤ 64) (ha : a.val < count.val)
    (hn : n.val < 1536) : layout.rounded p count a n ⦃ r => r.val = rounded (.of p) count.val a.val n.val ∧ r.val < 2 ^ 20 ⦄ := by
  have := usize_big
  have hs := slots_le hp
  have := low_val
  unfold layout.rounded
  step as ⟨e, he⟩
  have he' : e.val = upTo 1536 p.slots.val := by rw [he, low_val]; rfl
  have h1 : 0 < e.val ∧ 1536 ≤ e.val * p.slots.val := by
    rw [he']; obtain ⟨h1, h2⟩ := hs; generalize p.slots.val = k at *; interval_cases k <;> simp [upTo]
  step as ⟨i, hi⟩
  have hi' : i.val < p.slots.val := by rw [hi, Nat.div_lt_iff_lt_mul h1.1]; nlinarith
  step as ⟨f, l, e1⟩
  have ht := top_le (P := .of p) hs hi'
  rw [← e1] at ht
  have h2 : f.val ≤ n.val := by
    have : f.val = e.val * i.val := by rw [he']; exact ht.2
    rw [this, hi]; exact Nat.mul_div_le _ _
  have : count.val * f.val ≤ 64 * 1536 := Nat.mul_le_mul h (by have := ht.1; simp at this; omega)
  have : a.val * l.val ≤ 64 * 1536 := Nat.mul_le_mul (by omega) (by have := ht.1; simp at this; omega)
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨w, hw⟩
  step as ⟨r, hr⟩
  refine ⟨?_, by omega⟩
  have : (Profile.of p).top (n.val / upTo 1536 (Profile.of p).slots) = (f.val, l.val) := by rw [e1, hi, he']; rfl
  simp only [rounded, this]; omega
@[step] theorem lanes_spec (x : layout.Sort) (h : x.count.val ≤ 64) : layout.Sort.lanes x ⦃ r => r.val = (Lot.of x).lanes ⦄ := by
  have := usize_big
  have := shape_le x.kind
  unfold layout.Sort.lanes
  step with shape_words as ⟨s, e, _⟩
  have : s.slots.val * x.count.val ≤ 26 * 64 := Nat.mul_le_mul (by omega) h
  step as ⟨r, hr⟩
  rw [hr, e]; rfl
@[step] theorem lot_slot_spec (h64 : Words64) (hp : (Profile.of p).Valid) (ho : (Order.of o).Small) (x : layout.Sort) (lane : Usize)
    (hc : 0 < x.count.val) (hf : x.first.val ≤ 64) (hl : lane.val < lanes) :
    layout.Sort.short_slot x p o lane ⦃ r => r.val = (Lot.of x).shortSlot (.of p) (.of o) lane.val ∧ r.val < p.slots.val ⦄ := by
  have := usize_big
  have hs := slots_le hp
  have := Nat.mod_le lane.val x.count.val
  have := Nat.div_le_self lane.val x.count.val
  unfold layout.Sort.short_slot
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  · simp only [lanes] at hl; scalar_tac
  have hj' : j.val < 2 * lanes := by simp only [lanes] at *; omega
  have hidx : items.Order.index o x.kind j ⦃ r => r.val = (Order.of o).index x.kind j.val ∧ r.val < 4 * lanes ⦄ := by
    simp only [Order.Small, Order.of, List.length_map, lanes] at ho hj' ⊢
    cases x.kind <;> simp only [items.Order.index, Order.index, List.length_map]
    · step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      scalar_tac
    · simp; omega
    · step as ⟨a, ha⟩
      scalar_tac
  step with hidx as ⟨k, hk, hk'⟩
  step as ⟨m, hm⟩
  refine spec_mono (short_slot_spec h64 p (by omega) k m (by simp only [lanes] at *; omega)) fun r hr => ⟨?_, ?_⟩
  · rw [hr, hk, hj, hi, hm]; rfl
  · rw [hr]; exact Nat.mod_lt _ (by show 0 < p.slots.val; omega)
@[step] theorem carries_spec (x : items.Named) : layout.carries x ⦃ r => r.val = carries (.of x) ⦄ := by
  cases x <;> simp [layout.carries, carries, Named.of]
@[step] theorem new_part_spec (k : Kind) (i : Usize) (h : i.val < ((Order.of o).news k).length) :
    layout.new_part o k i ⦃ r => New.of r = ((Order.of o).news k)[i.val]! ⦄ := by
  unfold layout.new_part
  simp only [kind_eq, bind_tc_ok, Order.news, Order.of] at h ⊢
  split <;> rename_i e <;> simp only [decide_eq_true_eq] at e <;> simp only [e, if_true, if_false, List.length_map] at h ⊢ <;>
    step as ⟨r, hr⟩ <;> simp [hr, h]
@[step] theorem leads_spec (hp : (Profile.of p).Valid) : layout.leads p ⦃ b => (b = true ↔ 0 < (Profile.of p).leaders) ⦄ := by
  unfold layout.leads
  step as ⟨c, hc⟩
  step with (Proof.onCodes.2.2 c _ hc hp.known).2.2.1 as ⟨i, hi⟩
  simp only [Profile.leaders, ← hi]; scalar_tac
@[step] theorem side_spec (k : Kind) : layout.side k ⦃ r => r.val = side k ⦄ := by
  cases k <;> simp [layout.side, side]
@[step] theorem product_spec (a b) : layout.product a b ⦃ r => r = form [(a, b)] none ⦄ := by
  simp only [layout.product, lift, bind_tc_ok, spec_ok, form]
  congr 1
  exact vec_ext (by rw [vec_val (by scalar_tac)]; rfl)
@[step] theorem room_spec (x : layout.Sort) (h : x.count.val ≤ 64) :
    layout.room x ⦃ r => r.val = if (Lot.of x).places = none then 0 else (Lot.of x).count * (Lot.of x).size ⦄ := by
  have := usize_big
  have := shape_le x.kind
  unfold layout.room
  cases e : x.places <;> simp only [Lot.of, e, Lot.size]
  · simp
  · simp only [core.option.Option.is_some, Option.isSome_some, if_true]
    step with shape_words as ⟨s, _, e⟩
    have : x.count.val * s.places.val ≤ 64 * 1536 := Nat.mul_le_mul h (by omega)
    step as ⟨r, hr⟩
    simp [hr, e]

end Refine.Yedoma.Pure
