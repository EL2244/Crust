import Refine.SeedEngine.Proof.Program.Closed.Link.Tools
/-! # The wires and notes of the sums of the link -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c : Program} {m : ℕ}

/-- The residues ν and the bits of N of dealer j. -/
def nuOf (j : ℕ) : Makes (ℕ × Wire × Wire) := do
  let v ← source (.Known (word j) 0#u32) .Residue 9#usize
  let b ← input (word j) .Bit 207#usize 1#usize
  pure (j, v, b)
/-- The note and the quotients. -/
def sumsOf (after : ℕ) (x : ℕ × Wire × Wire) : Makes (ℕ × Sums) := do
  let note ← told (bare (word (after + 2)) (.Note (word x.1)) .Residue 9#usize (one (word x.1)))
  let k ← input (word x.1) .Bit 387#usize (word (after + 2))
  pure (x.1, (⟨0#usize, x.2.1, x.2.2, note.1, k⟩ : Sums))
def Nu (j : ℕ) (y : ℕ × Wire × Wire) (c : Program) : Prop :=
  (Wired c y.2.1.val .Residue 9 0 j ∧ From c.plan y.2.1.val .Source) ∧ Wired c y.2.2.val .Bit 207 1 j
theorem Nu.mono {j y d d'} (g : Core d) (e : Grown d d') (h : Nu j y d) : Nu j y d' :=
  ⟨⟨h.1.1.mono g e, h.1.2.mono g e h.1.1.wire.1⟩, h.2.mono g e⟩

/-- An input of bits in slot 0. -/
theorem input_atom (h : Inv c m) {k : ℕ} (hm : m + k < 2 ^ 32 - 2 ^ 20) {j : ℕ} (hj : j < 32) {count round : Usize}
    (h1 : (count.val + 63) / 64 + count.val + 4 ≤ k) (h2 : round.val ≤ m + k) (nb : NoBlind c) (hs : c.slot.val = 0) :
    let r := input (word j) .Bit count round c
    Atom c r.2 (m + k) ∧ NoBlind r.2 ∧ (r.2.refused = false → Wired r.2 r.1.val .Bit count.val round.val j) := by
  obtain ⟨a, -, -⟩ := need_atom h (Ring.Bit = .Bit ∨ Ring.Bit = .Residue)
  obtain ⟨b, -, nb', made, -, -⟩ := listed_atom a.inv hm (word j) (ring := .Bit) (count := count) (round := round) (.inl rfl)
    (by simp only [room]; omega) h2
  exact ⟨a.trans b, nb' nb, fun ok => .of (b.inv.2 ok).1 (nb' nb) hj (slotOf_at_zero (c := need c _) hs _) made⟩

theorem nu_atom (h : Inv c m) (hm : m + 240 < 2 ^ 32 - 2 ^ 20) {j : ℕ} (hj : j < 32) (nb : NoBlind c) (hs : c.slot.val = 0) :
    Atom c (nuOf j c).2 (m + 240) ∧ NoBlind (nuOf j c).2 ∧ (nuOf j c).1.1 = j ∧ ((nuOf j c).2.refused = false → Nu j (nuOf j c).1 (nuOf j c).2) := by
  simp only [nuOf, run_bind, run_pure, source_plain (show PlainRing .Residue from .inr (.inl rfl))]
  obtain ⟨a, -, -, nb1, -, ⟨op, made⟩, reads, -⟩ := drawn_atom h (m := m + 20) (by omega) .Source (.Known (word j) 0#u32) (ring := .Residue)
    (count := 9#usize) (.inr (.inl rfl)) (by simp [room])
  have nb1 := nb1 (by simp) (by simp) (by simp) (by simp) nb
  obtain ⟨b, nb2, w⟩ := input_atom a.inv (k := 220) (by omega) hj (count := 207#usize) (round := 1#usize) (by simp) (by simp) nb1
    (by rw [a.grown.same.2.2.2.2.2.2]; exact hs)
  refine ⟨a.trans b, nb2, trivial, fun ok => ?_⟩
  have g := (a.inv.2 (b.ok ok)).1
  have w1 := Wired.of g nb1 hj (slotOf_at_zero hs _) made
  obtain ⟨G, x, e1, -, e2, -⟩ := reads
  exact ⟨⟨w1.mono g b.grown, From.mono g b.grown w1.wire.1 ⟨G, x, e1, e2⟩⟩, w ok⟩

theorem sums_atom (h : Inv c m) (hm : m + 410 < 2 ^ 32 - 2 ^ 20) {after : ℕ} (ha : after + 2 ≤ m) {x : ℕ × Wire × Wire} (hj : x.1 < 32)
    (nb : NoBlind c) (hs : c.slot.val = 0) (hx : c.refused = false → Nu x.1 x c) : let r := sumsOf after x c
    Atom c r.2 (m + 410) ∧ NoBlind r.2 ∧ (r.1.1 = x.1 ∧ r.1.2.modulus.val = 0) ∧ (r.2.refused = false → Summed r.2 after x.1 r.1.2) := by
  have e : (word (after + 2)).val = after + 2 := word_val (by omega)
  obtain ⟨a, -, rg, -, placed, -⟩ := told_atom h (m := m + 11) (by omega) (kind := .Note (word x.1)) (ring := .Residue) (count := 9#usize)
    (round := word (after + 2)) (U := one (word x.1)) (.inl ⟨_, by rwa [word_val (by omega)], rfl, rfl, rfl⟩) (by simp) (by omega)
  have nb1 : NoBlind _ := fun G hG => nb G (rg ▸ hG)
  obtain ⟨b, nb2, w⟩ := input_atom a.inv (k := 399) (by omega) hj (count := 387#usize) (round := word (after + 2)) (by simp) (by omega) nb1
    (by rw [a.grown.same.2.2.2.2.2.2]; exact hs)
  refine ⟨a.trans b, nb2, ⟨rfl, rfl⟩, fun ok => ?_⟩
  have ok0 := a.ok (b.ok ok)
  have hx := (hx ok0).mono (h.2 ok0).1 (a.grown.trans b.grown)
  obtain ⟨p1, p2⟩ := placed.step
  obtain ⟨p3, p4⟩ := b.grown.step p1
  have w := w ok
  rw [e] at w
  refine ⟨hx.1, ⟨hx.2, w⟩, ⟨p3, ?_, ?_, ?_⟩, ?_⟩
  · exact (congrArg Step.kind (p4.trans p2)).trans rfl
  · exact (congrArg Step.ring (p4.trans p2)).trans rfl
  · exact (congrArg (·.count.val) (p4.trans p2)).trans rfl
  · exact (congrArg (·.round.val) (p4.trans p2)).trans e

end Refine.SeedEngine.Batch.Build
