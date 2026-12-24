import Refine.SeedEngine.Proof.Full.Closed.Atoms
/-! # The sums of the dealers -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Closed
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card Makes addNode addShown addStep addLine told bare knows one upto word_val vec_val snoc_val vec_nil
  need_refused le_most most_le afterOf ownersOf opening roundsOf)
variable [M : Mode] {c d : Program} {m : ℕ}

theorem one_word_bit {j : ℕ} (hj : j < 32) : (one (word j)).val.testBit j = true := by
  have e : (word j).val = j := word_val (by omega)
  rw [one_pow (by omega), e, Nat.testBit_two_pow_self]
/-- A wire in slot 0 that party j knows. -/
structure Wired (c : Program) (w : ℕ) (ring : Ring) (k r j : ℕ) : Prop where
  wire : IsWire c.plan w ring k
  stays : Stays c w r
  knows : Knows c.plan w j
  slot : (node c.plan w).slot.val = 0
theorem Wired.mono (g : Core c) (e : Grown c d) {w ring k r j} (h : Wired c w ring k r j) : Wired d w ring k r j :=
  ⟨e.wider.isWire h.wire, h.stays.mono g e, (e.wider.knows h.wire.1).2 h.knows, by rw [e.node h.wire.1]; exact h.slot⟩
theorem Wired.of {w : Wire} {ring : Ring} {k r : Usize} {j : ℕ} {s sealed op} (ok : d.refused = false) (g : Core d) (nb : NoBlind d)
    (hj : j < 32) (hs : s.val = 0) (h : Made c d w ⟨ring, k, r, one (word j), false, s, sealed, op⟩) : Wired d w.val ring k.val r.val j :=
  ⟨h.isWire, .of g (nb ok) (h.has ok) (by rw [h.node]), by rw [Knows, h.node]; exact one_word_bit hj, by rw [h.node]; exact hs⟩
/-- The residues ν and the bits of N. -/
def Nu (x : ℕ × ℕ × Wire × Wire) (c : Program) : Prop :=
  (Wired c x.2.2.1.val (tieRing x.2.1) (sumCount x.2.1) 0 x.1 ∧ From c.plan x.2.2.1.val .Source) ∧
    Wired c x.2.2.2.val .Bit (widthN x.2.1 * sumCount x.2.1) 1 x.1
theorem Nu.mono {x} (g : Core c) (e : Grown c d) (h : Nu x c) : Nu x d :=
  ⟨⟨h.1.1.mono g e, From.mono g e h.1.1.wire.1 h.1.2⟩, h.2.mono g e⟩
/-- The wires and the note of the sums of dealer j. -/
structure Summed (c : Program) (r j : ℕ) (s : Sums) : Prop where
  nu : Wired c s.nu.val (tieRing s.modulus.val) (sumCount s.modulus.val) 0 j ∧ From c.plan s.nu.val .Source
  bits : Wired c s.nu_bits.val .Bit (widthN s.modulus.val * sumCount s.modulus.val) 1 j ∧
    Wired c s.quotients.val .Bit (widthK s.modulus.val * sumCount s.modulus.val) (r + 2) j
  note : IsPlace c.plan s.gaps.val (.Note (word j)) (tieRing s.modulus.val) (sumCount s.modulus.val) ∧ (step c.plan s.gaps.val).round.val = r + 2
theorem Summed.mono (g : Core c) (e : Grown c d) {r j s} (h : Summed c r j s) : Summed d r j s :=
  ⟨⟨h.nu.1.mono g e, From.mono g e h.nu.1.wire.1 h.nu.2⟩, ⟨h.bits.1.mono g e, h.bits.2.mono g e⟩,
    e.isPlace h.note.1, by rw [(e.step h.note.1.1).2]; exact h.note.2⟩
theorem served_tie (k : ℕ) : Served (tieRing k) ∧ (tieRing k = .Residue ∨ tieRing k = .Short) ∧ room (tieRing k) (sumCount k) ≤ 20 ∧
    sumCount k ≤ 20 := by
  unfold tieRing sumCount; split <;> simp [Served, PlainRing, room, Build.room]

/-- An input of bits in slot 0. -/
theorem input_atom (h : Good c m) {k : ℕ} (hm : m + k < 2 ^ 32 - 2 ^ 22) {j : ℕ} (hj : j < 32) {count round : Usize}
    (h1 : (count.val + 63) / 64 + count.val + 4 ≤ k) (h2 : round.val ≤ m + k) (nb : NoBlind c) (hs : c.slot.val = 0) :
    let r := input (word j) .Bit count round c
    Atom c r.2 (m + k) ∧ NoBlind r.2 ∧ (r.2.refused = false → Wired r.2 r.1.val .Bit count.val round.val j) := by
  have a := need_atom h (Ring.Bit = .Bit ∨ Ring.Bit = .Residue)
  obtain ⟨b, -, nb', -, made, -⟩ := masked_atom a.good hm (kind := .Input (word j)) (ring := .Bit) (count := count) (round := round)
    (U := one (word j)) (known := one (word j)) (family := .Known (word j) 0#u32) served_bit (by simp only [room, Build.room]; simp; omega) h2
    (.inl ⟨_, rfl, rfl, rfl, rfl, by simp [ShortRing]⟩)
  have nb' := nb' _ (.inr rfl) (nb.same a.grown rfl)
  exact ⟨a.trans b, nb', fun ok => .of ok (b.core ok) nb' hj (slotOf_zero (c := Build.need c _) hs _) made⟩
theorem nu_atom (h : Good c m) (hm : m + 270 < 2 ^ 32 - 2 ^ 22) {j : ℕ} (hj : j < 32) (k : ℕ) (nb : NoBlind c) (hs : c.slot.val = 0) :
    let r := firstSums j k c
    Atom c r.2 (m + 270) ∧ NoBlind r.2 ∧ (r.1.1 = j ∧ r.1.2.1 = k) ∧ (r.2.refused = false → Nu r.1 r.2) := by
  obtain ⟨t1, -, t3, t4⟩ := served_tie k
  have e1 : (word (sumCount k)).val = sumCount k := word_val (by omega)
  have e2 : (word (if k = 0 then 207 else 200)).val = widthN k * sumCount k := by
    rw [word_val (by split <;> norm_num)]; unfold widthN sumCount; split <;> rfl
  have e3 : widthN k * sumCount k ≤ 207 := by unfold widthN sumCount; split <;> norm_num
  obtain ⟨a, -, -, nb1, ⟨op, made⟩, fr⟩ := drawn_atom h (m := m + 50) (by omega) (u := .Source) rfl (.Known (word j) 0#u32) (ring := tieRing k)
    (count := word (sumCount k)) t1 (by rw [e1]; omega)
  have nb1 := nb1 _ (.inl rfl) nb
  obtain ⟨b, nb2, w⟩ := input_atom a.good (k := 220) (by omega) hj (count := word (if k = 0 then 207 else 200)) (round := 1#usize)
    (by omega) (by simp) nb1 (by rw [a.still.1]; exact hs)
  refine ⟨a.trans b, nb2, ⟨rfl, rfl⟩, fun ok => ?_⟩
  have g := a.core (b.ok ok)
  have w1 := Wired.of (b.ok ok) g nb1 hj (slotOf_zero hs _) made
  rw [e1] at w1
  rw [e2] at w
  exact ⟨⟨w1.mono g b.grown, From.mono g b.grown w1.wire.1 (fr (b.ok ok)).1⟩, w ok⟩
theorem sums_atom (h : Good c m) (hm : m + 670 < 2 ^ 32 - 2 ^ 22) {after : ℕ} (ha : after + 2 ≤ m) {x : ℕ × ℕ × Wire × Wire} (hj : x.1 < 32)
    (hk : x.2.1 < 2) (nb : NoBlind c) (hs : c.slot.val = 0) (hx : c.refused = false → Nu x c) : let r := secondSums after x c
    Atom c r.2 (m + 670) ∧ NoBlind r.2 ∧ (r.1.1 = x.1 ∧ r.1.2.modulus.val = x.2.1) ∧ (r.2.refused = false → Summed r.2 after x.1 r.1.2) := by
  obtain ⟨t1, t2, -, t4⟩ := served_tie x.2.1
  have e : (word (after + 2)).val = after + 2 := word_val (by omega)
  have e0 : (word x.2.1).val = x.2.1 := word_val (by omega)
  have e1 : (word (sumCount x.2.1)).val = sumCount x.2.1 := word_val (by omega)
  have e2 : (word (if x.2.1 = 0 then 387 else 620)).val = widthK x.2.1 * sumCount x.2.1 := by
    rw [word_val (by split <;> norm_num)]; unfold widthK sumCount; split <;> rfl
  have e3 : widthK x.2.1 * sumCount x.2.1 ≤ 620 := by unfold widthK sumCount; split <;> norm_num
  obtain ⟨a, -, rg, placed, v⟩ := told_atom h (m := m + 22) (by omega) (kind := .Note (word x.1)) (ring := tieRing x.2.1)
    (count := word (sumCount x.2.1)) (round := word (after + 2)) (U := one (word x.1)) t1 (by omega) (by omega)
    (.inl ⟨_, rfl, by rwa [word_val (by omega)], rfl, t2⟩)
  obtain ⟨b, nb2, w⟩ := input_atom a.good (k := 648) (by omega) hj (count := word (if x.2.1 = 0 then 387 else 620)) (round := word (after + 2))
    (by omega) (by omega) (nb.same a.grown rg) (by rw [a.still.1]; exact hs)
  refine ⟨a.trans b, nb2, ⟨rfl, e0⟩, fun ok => ?_⟩
  have ok0 := a.ok (b.ok ok)
  have hx := (hx ok0).mono (h.2 ok0).1 (a.grown.trans b.grown)
  obtain ⟨p1, p2⟩ := placed.step
  obtain ⟨p3, p4⟩ := b.grown.step p1
  have w := w ok
  rw [e, e2] at w
  rw [← v] at p3 p4
  have q := p4.trans (v ▸ p2)
  refine ⟨?_, ?_, ?_, (congrArg (·.round.val) q).trans e⟩ <;> rw [show (secondSums after x c).1.2.modulus.val = x.2.1 from e0]
  · exact hx.1
  · exact ⟨hx.2, w⟩
  · exact ⟨p3, congrArg Step.kind q, congrArg Step.ring q, (congrArg (·.count.val) q).trans e1⟩

end Refine.SeedEngine.Batch.Full.Closed
