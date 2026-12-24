import Refine.MoulinMajorityFull.Proof.StreamXof
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
/-! # Loops over ranges, and sets of parties as words

Shared by the proofs on identify.rs and plan.rs: rules for loops over a range, facts on vectors, and the reading of a
word of 128 bits as a set of parties, where party s is bit s - 1. The code names a party by its index in the
committee, from 1. -/
namespace Refine.MoulinMajorityFull.Plan
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset

abbrev Span := core.ops.range.Range Usize
abbrev nextOf (it : Span) := core.iter.range.IteratorRange.next core.iter.range.StepUsize it
theorem next_cases (it : Span) : (it.start.val < it.end.val ∧ ∃ it' : Span, nextOf it = ok (some it.start, it') ∧
    it'.start.val = it.start.val + 1 ∧ it'.end = it.end) ∨ (it.end.val ≤ it.start.val ∧ nextOf it = ok (none, it)) := by
  by_cases h : it.start.val < it.end.val
  · obtain ⟨⟨o, it'⟩, e, h1, h2, h3⟩ := (spec_equiv_exists _ _).1 (core.iter.range.IteratorRange.next_Usize_some_spec it h)
    exact .inl ⟨h, it', e.trans (by congr), h2, h3⟩
  · obtain ⟨⟨o, it'⟩, e, h1, h2⟩ := (spec_equiv_exists _ _).1 (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    exact .inr ⟨by omega, e.trans (by congr)⟩
theorem span_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => match r with | cont x => x.1 = it' ∧ I (i.val + 1) x.2 | done y => post y ⦄)
    (hd : ∀ it s, nextOf it = ok (none, it) → I b.val s →
      body (it, s) ⦃ r => match r with | cont _ => False | done y => post y ⦄) : loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val) (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧
    x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, le_rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨e, h1, h2, h3⟩
  dsimp only at e h1 h2 h3
  rcases next_cases it with ⟨h, it', n, m, m'⟩ | ⟨h, n⟩
  · refine spec_mono (hs _ it it' s h1 (e ▸ h) n h3) ?_
    rintro (⟨it'', s'⟩ | y) hr
    · obtain ⟨rfl, hr⟩ := hr
      rw [e] at h; dsimp only at m hr
      exact ⟨⟨m'.trans e, by dsimp only; omega, by dsimp only; omega, by dsimp only; rwa [m]⟩, by dsimp only; omega⟩
    · exact hr
  · refine spec_mono (hd it s n (by rwa [show b.val = it.start.val by rw [e] at h; omega])) ?_
    rintro (_ | y) hr
    · exact hr.elim
    · exact hr
theorem scan_loop {β : Type} (body : Span → Result (ControlFlow Span β)) (I : ℕ → Prop) (post : β → Prop)
    (a b : Usize) (hab : a.val ≤ b.val) (h0 : I a.val)
    (hs : ∀ (i : Usize) it it', a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → I i.val →
      body it ⦃ r => match r with | cont x => x = it' ∧ I (i.val + 1) | done y => post y ⦄)
    (hd : ∀ it, nextOf it = ok (none, it) → I b.val →
      body it ⦃ r => match r with | cont _ => False | done y => post y ⦄) : loop body ⟨a, b⟩ ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.start.val) (fun x => x.end = b ∧ a.val ≤ x.start.val ∧
    x.start.val ≤ b.val ∧ I x.start.val) _ _ _ ?_ ⟨rfl, le_rfl, hab, h0⟩
  rintro it ⟨e, h1, h2, h3⟩
  rcases next_cases it with ⟨h, it', n, m, m'⟩ | ⟨h, n⟩
  · refine spec_mono (hs _ it it' h1 (e ▸ h) n h3) ?_
    rintro (it'' | y) hr
    · obtain ⟨rfl, hr⟩ := hr
      rw [e] at h
      exact ⟨⟨m'.trans e, by omega, by omega, by rwa [m]⟩, by omega⟩
    · exact hr
  · refine spec_mono (hd it n (by rwa [show b.val = it.start.val by rw [e] at h; omega])) ?_
    rintro (_ | y) hr
    · exact hr.elim
    · exact hr
theorem extend_spec {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := s) fun x _ => hc x)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i s' heq
    have : ok s = ok s' := e.symm.trans (Result.match.isOk.1 heq)
    simp only [Result.ok.injEq] at this
    simp [this]
  all_goals simp_all
@[step] theorem extend8 (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_spec _ (fun _ => rfl) v s h
@[simp] theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]
@[step] theorem is_empty_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.is_empty A v ⦃ r => r = decide (v.val = []) ⦄ := by
  unfold alloc.vec.Vec.is_empty; cases v.val <;> simp
@[step] theorem truncate_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) (n : Usize) :
    alloc.vec.Vec.truncate A v n ⦃ r => r.val = v.val.take n.val ⦄ := by
  unfold alloc.vec.Vec.truncate; simp

def bits (b : U128) : Finset ℕ := (Icc 1 128).filter fun s => b.val.testBit (s - 1)
/-- The two parties of a pair, as a set of numbers. -/
def edge (p : U8 × U8) : Finset ℕ := {p.1.val, p.2.val}
def edges (l : List (U8 × U8)) : List (Finset ℕ) := l.map edge
/-- Each entry of the list is a party of a committee of n parties, so a number from 1 to n. -/
def Indexed (n : ℕ) (l : List U8) : Prop := ∀ s ∈ l, 1 ≤ s.val ∧ s.val ≤ n
/-- Each pair of the list holds two parties of a committee of n parties, the lower first. -/
def Plain (n : ℕ) (l : List (U8 × U8)) : Prop := ∀ p ∈ l, 1 ≤ p.1.val ∧ p.1.val < p.2.val ∧ p.2.val ≤ n
def endsOf (l : List (U8 × U8)) : Finset ℕ := (edges l).foldr (· ∪ ·) ∅
def spaced (l : List (U8 × U8)) : List (U8 × U8) :=
  l.foldl (fun o e => if ∀ x ∈ o, Disjoint (edge e) (edge x) then o ++ [e] else o) []

theorem mem_bits {b : U128} {s : ℕ} : s ∈ bits b ↔ 1 ≤ s ∧ s ≤ 128 ∧ b.val.testBit (s - 1) := by
  simp [bits, and_assoc]
theorem bits_subset (b : U128) : bits b ⊆ Icc 1 128 := filter_subset _ _
theorem card_bits (b : U128) : #(bits b) ≤ 128 := by simpa using card_le_card (bits_subset b)
@[simp] theorem bits_or (a b : U128) : bits (a ||| b) = bits a ∪ bits b := by
  ext s; simp only [mem_bits, mem_union, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]; tauto
@[simp] theorem bits_and (a b : U128) : bits (a &&& b) = bits a ∩ bits b := by
  ext s; simp only [mem_bits, mem_inter, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true]; tauto
@[simp] theorem bits_not (a : U128) : bits (~~~a) = Icc 1 128 \ bits a := by
  ext s
  simp only [mem_bits, mem_sdiff, mem_Icc]
  have : 1 ≤ s → s ≤ 128 → ((~~~a).val.testBit (s - 1) = !a.val.testBit (s - 1)) := fun h1 h2 => by
    show (~~~a.bv).getLsbD (s - 1) = !a.bv.getLsbD (s - 1)
    rw [BitVec.getLsbD_not]; simp; omega
  constructor
  · rintro ⟨h1, h2, h3⟩; rw [this h1 h2] at h3; simp_all
  · rintro ⟨⟨h1, h2⟩, h3⟩; rw [this h1 h2]; simp_all
@[simp] theorem bits_and_not (a b : U128) : bits (a &&& ~~~b) = bits a \ bits b := by
  rw [bits_and, bits_not]; ext s; have := @bits_subset a s; simp only [mem_inter, mem_sdiff]; tauto
theorem bits_injective : Function.Injective bits := fun a b h => by
  refine UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < 128
  · have := Finset.ext_iff.1 h (i + 1)
    simp only [mem_bits, Nat.add_sub_cancel] at this
    rw [Bool.eq_iff_iff]; constructor <;> intro x <;> [exact (this.1 ⟨by omega, by omega, x⟩).2.2; exact (this.2 ⟨by omega, by omega, x⟩).2.2]
  · have (c : U128) : c.val.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le c.bv.isLt (Nat.pow_le_pow_right (by decide) (by show 128 ≤ i; omega)))
    rw [this, this]
@[simp] theorem bits_zero : bits 0#u128 = ∅ := by ext s; simp [mem_bits]
theorem bits_eq_empty {b : U128} : bits b = ∅ ↔ b = 0#u128 := by rw [← bits_zero, bits_injective.eq_iff]
theorem mem_edge {p : U8 × U8} {s : ℕ} : s ∈ edge p ↔ s = p.1.val ∨ s = p.2.val := by simp [edge]
theorem mem_endsOf {l : List (U8 × U8)} {s : ℕ} : s ∈ endsOf l ↔ ∃ p ∈ l, s ∈ edge p := by
  induction l with
  | nil => simp [endsOf, edges]
  | cons a l ih => simp only [endsOf, edges, List.map_cons, List.foldr_cons, mem_union, List.mem_cons, exists_eq_or_imp] at *; rw [ih]
theorem Plain.sub {n : ℕ} {l l' : List (U8 × U8)} (h : Plain n l) (hs : l' ⊆ l) : Plain n l' := fun p hp => h p (hs hp)
theorem Plain.mono {n m : ℕ} {l : List (U8 × U8)} (h : Plain n l) (hn : n ≤ m) : Plain m l := fun p hp => by
  have := h p hp; omega
theorem Indexed.mono {n m : ℕ} {l : List U8} (h : Indexed n l) (hn : n ≤ m) : Indexed m l := fun p hp => by
  have := h p hp; omega
theorem spaced_sublist (l : List (U8 × U8)) : (spaced l).Sublist l := by
  suffices ∀ (l o : List (U8 × U8)), ∃ r, l.foldl (fun o e => if ∀ x ∈ o, Disjoint (edge e) (edge x) then o ++ [e] else o) o
      = o ++ r ∧ r.Sublist l by
    obtain ⟨r, e, h⟩ := this l []; rw [spaced, e]; exact h
  intro l
  induction l with
  | nil => exact fun o => ⟨[], by simp, .slnil⟩
  | cons a l ih =>
    intro o
    rw [List.foldl_cons]
    split_ifs
    · obtain ⟨r, e, h⟩ := ih (o ++ [a]); exact ⟨a :: r, by rw [e]; simp, h.cons_cons a⟩
    · obtain ⟨r, e, h⟩ := ih o; exact ⟨r, e, h.cons a⟩
end Refine.MoulinMajorityFull.Plan
