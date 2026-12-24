import Refine.Yedoma.Proof.Deal.Ran
import Refine.Yedoma.Proof.Gives
/-! # New entries and runs on the engine -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma Builder
open _root_.seed_engine.program (Wire)
open yedoma.deal (Late)
variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {D : Dealing} {k : ℕ}

theorem later_within {t} (h : (reading E V).Later k t u u') : u.net.Within u'.net := h.2.2.1.1
theorem later_calls {t} (h : (reading E V).Later k t u u') : u.net.calls ≤ u'.net.calls := h.2.2.1.2.2.2.2
theorem Dealt.later {t} (d : Dealt D u.net) (h : (reading E V).Later k t u u') : Dealt D u'.net := d.within (later_within h) (later_calls h)
omit X in
theorem one_bit {j me : ℕ} (hj : j < 32) : (word32 (2 ^ j)).val.testBit me ↔ j = me := by
  rw [word32_val (Nat.pow_lt_pow_right (by decide) hj), Nat.testBit_two_pow]; simp
omit X in
theorem outside_bit {n : Net} {U : U32} {me : ℕ} (hn : n.terms.n.val ≤ 31) (h : me < n.terms.n.val) :
    (n.knows (.One U)).val.testBit me ↔ ¬ U.val.testBit me := by
  have : 2 ^ n.terms.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hn
  have e : (~~~U).val = (~~~U.bv).toNat := rfl
  simp only [Net.knows, Net.holders, UScalar.val_and, Nat.testBit_and, word32_val (show 2 ^ n.terms.n.val - 1 < 2 ^ 32 by omega),
    Nat.testBit_two_pow_sub_one, e, BitVec.testBit_toNat, BitVec.getLsbD_not]
  have : U.val.testBit me = U.bv.getLsbD me := rfl
  simp [h, this, show me < 32 by omega]
omit X in
theorem ring_small (long : Bool) : ringOf long = .Bit ∨ ringOf long = .Residue ∨ ringOf long = .Short := by cases long <;> simp [ringOf]

theorem built_ite_bind {α β : Type} (c : Prop) [Decidable c] (x y : Makes α) (f : α → Makes β) :
    (if c then x >>= f else y >>= f) = (if c then x else y) >>= f := by split <;> rfl

variable (B : Builds E) (C : Clear Builder.gates (reading E V))
include B C
theorem gives_add (h : Dealt { D with turn := 0 } u.net) (ht : D.turn ≤ D.entries.length + 1) (sh : ∀ late, Shut D late)
    (dealer : Option ℕ) (U : U32) (e : Entry) (drawn : Bool) (hl : D.load + e.count < lanes)
    (hs : e.bitSlot < u.net.terms.slots.val ∧ e.slot < u.net.terms.slots.val) (h0 : drawn = false → e.late)
    (he : e.owner = .outside U ∧ e.side = none ∧ e.bits = []) (hd : match dealer with | some j => j < 32 | none => D.code.leadersOf ≠ 0) :
    (reading E V).Gives (128 + e.count) u (D.add dealer U e drawn) fun D' u' => Dealt D' u'.net ∧ (∀ late, Shut D' late) ∧ D'.turn = D.turn ∧
      D'.code = D.code ∧ D'.preparers = D.preparers ∧ ∃ x, D'.entries = D.entries ++ [x] ∧ x.count = e.count ∧ x.long = e.long ∧
        x.late = e.late ∧ (x.source = none ↔ drawn = false) ∧
        match dealer with | some j => ∃ b a, x.owner = .dealer j b a | none => x.owner = .outside U := by
  unfold Dealing.add
  refine C.bind (gives_turnTo B hs.2) (by omega) fun _ u1 l1 ⟨e1, _⟩ => ?_
  simp only [built_ite_bind]
  refine C.bind (p := fun source u2 => (source = none ↔ drawn = false) ∧ ∀ w ∈ source,
    Entry.Holds { e with owner := (dealer.elim (e.owner, D.bins) (D.file · e)).1, source } u2.net w (ringOf e.long) 0 .drawn)
    (k₁ := 64 + e.count) ?_ (by omega) fun source u2 l2 ⟨s1, s2⟩ => ?_
  · split
    · next c =>
      refine C.map (((gives_source B (by omega) (ring_small _)).more (by unfold span; split <;> omega)).imp fun w u2 l2 a => ⟨by simp [c], fun v hv => ?_⟩)
      cases hv
      refine ⟨_, a.1.node, rfl, rfl, rfl, rfl, fun _ me hme => ?_⟩
      have t : u2.net.terms = u1.net.terms := (later_within l2).terms
      cases dealer with
      | none =>
        simp only [Entry.Knows, Option.elim_none, he.1, Dealing.family]
        exact outside_bit (by rw [e1]; exact h.sets.2.2.2) (t ▸ hme)
      | some j =>
        have : (word j).val % 32 = j := by rw [word_val (by have := lanes_le; simp only [lanes] at this; simp only at hd; omega), Nat.mod_eq_of_lt hd]
        simp only [Dealing.family, Option.elim_some, Net.knows, this]
        exact one_bit hd
    · next c => exact C.pure ⟨by simpa using c, nofun⟩
  · have d := h.add ht ((later_within l1).trans (later_within l2)) (by have := later_calls l2; rw [e1] at this; exact this) dealer source hl hs
      (fun c => h0 (s1.1 c)) (by cases dealer; exacts [⟨⟨U, he.1⟩, hd⟩, hd]) s2
    refine gives_sound fun s hr => C.bind (k₁ := 0) (C.need (d.isSmall s.calls_lt)) (by omega) fun _ _ _ e => e ▸ C.pure
      ⟨d, Shut.add sh dealer source he.2, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, s1, by cases dealer; exacts [he.1, ⟨_, _, rfl⟩]⟩

theorem gives_run {turn count s slot long late} (h : Dealt { D with turn := 0 } u.net) (ht : D.turn ≤ D.entries.length + 1)
    (sh : ∀ late, Shut D late) (tl : turn < lanes) (hl : D.load + D.size * count < lanes)
    (hs : s < u.net.terms.slots.val ∧ slot < u.net.terms.slots.val) :
    (reading E V).Gives (D.size * (128 + count)) u (D.run turn count s slot long late) fun a u' =>
      Dealt a.2 u'.net ∧ (∀ late, Shut a.2 late) ∧ Ran D a.2 long late [(a.1, count)] [turn] := by
  unfold Dealing.run
  have kn : D.code.Known := h.sets.1
  have f := known_facts kn
  have pos : 0 < card D.preparers := h.sets.2.2.1
  refine C.bind (k₁ := 0) (C.need ⟨pos, tl⟩) (by omega) fun _ u0 _ e => ?_
  subst e
  refine (C.foldlM (k := 128 + count)
    (fun i (x : List ℕ × Dealing) u' => Dealt { x.2 with turn := 0 } u'.net ∧ (∀ late, Shut x.2 late) ∧ x.2.turn = D.turn ∧ x.2.code = D.code ∧
      x.2.preparers = D.preparers ∧ x.1 = List.range' D.entries.length i ∧ ∃ new, x.2.entries = D.entries ++ new ∧ new.length = i ∧
        (new.map (·.count)).sum = i * count ∧ ∀ m < i, D.Made long late turn count m new[m]!)
    ⟨h, sh, rfl, rfl, rfl, rfl, [], by simp, rfl, by simp, nofun⟩ ?_).mono (by simp [Dealing.size]) ?_
  rotate_left
  · simp only [List.length_range, and_true]
    refine fun a u' _ ⟨a1, a2, a3, a4, a5, a6, new, a7, a8, a9, a10⟩ => ⟨?_, a2, ⟨a4, a5, a7 ▸ List.prefix_append ..⟩,
      ⟨by simp [a7, a8, Dealing.size], rfl⟩, by simp [Dealing.load, a7, a9, Dealing.size], fun r hr => ?_⟩
    · refine ⟨a1.sets, ⟨?_, a1.small.2⟩, a1.entries, a1.bins⟩
      rw [a3, a7, List.length_append, a8]; nlinarith
    · obtain rfl : r = 0 := by simpa using hr
      refine ⟨by simpa [Dealing.size] using a6, fun m hm => ?_⟩
      simpa [a7, List.getElem?_append_right] using a10 m hm
  · rintro i hi ⟨out, D'⟩ u' l ⟨a1, a2, a3, a4, a5, a6, new, a7, a8, a9, a10⟩
    simp only [List.length_range] at hi
    simp only [List.getElem_range] at *
    have t := (later_within l).terms
    refine C.bind (gives_add B C a1 (by rw [a3, a7]; simp; omega) a2 _ _ _ _ ?_ (by rwa [t]) (by simp +contextual) ⟨rfl, rfl, rfl⟩ ?_) le_rfl
      fun D'' u'' _ ⟨b1, b2, b3, b4, b5, x, b6, b7, b8, b9, b10, b11⟩ => C.pure ?_
    · have : (i + 1) * count ≤ D.size * count := Nat.mul_le_mul_right _ hi
      simp only [Dealing.load, a7, List.map_append, List.sum_append, a9] at hl ⊢
      nlinarith
    · split
      · next j e =>
        have : j ∈ inTurn D.preparers turn D.code.dealers := by
          unfold Dealing.dealerOf at e
          split at e <;> exact List.mem_of_getElem? e
        exact (mem_listed.1 (mem_inTurn pos this)).1
      · next e =>
        rw [a4]
        unfold Dealing.dealerOf at e
        split at e
        · next g c => have := (c ▸ kn).leaders; rw [c]; show g ≠ 0; omega
        · next g c =>
          have := Nat.mod_lt i f.1
          rw [List.getElem?_eq_none_iff, inTurn_length, c] at e
          rw [c] at this
          exact absurd e (not_le.2 this)
    · refine ⟨⟨b1.sets, ⟨Nat.zero_le _, b1.small.2⟩, b1.entries, b1.bins⟩, b2, b3.trans a3, b4.trans a4, b5.trans a5, ?_, new ++ [x],
        by rw [b6, a7, List.append_assoc], by simp [a8], by simp [a9, b7, Nat.succ_mul], fun m hm => ?_⟩
      · simp [a6, b6, a7, a8, List.range'_concat]
      · by_cases c : m < i
        · rw [get_left (a8 ▸ c)]; exact a10 m c
        · obtain rfl : m = new.length := by omega
          rw [get_last, a8]
          exact ⟨b7, b8, by simp [b9], by simpa using b10, b11⟩
end Refine.Yedoma.Deal
