import Proof.Join.StandCall
/-! # `edge_copy` -/
namespace PQ.Join
open NistP.Edge Top
open Isa (W)

/-- The byte of the machine represents the cell. -/
def Is (ρ : Frame) (x : Isa.Core.Byte) : Cell → Prop
  | .byte y => x = y.toBitVec
  | .part v i => x = Isa.Core.byteOf [ρ.word v] i
  | .unset => True

theorem holds_iff {ρ : Frame} {m M} : ρ.Holds m M ↔ ∀ b o, Is ρ (M (.ofNat 64 (ρ.block b + o))) (m.cell b o) :=
  forall₂_congr fun b o => by cases m.cell b o <;> rfl

theorem cell_inside {m : Mem} {b o} (h : m.cell b o ≠ .unset) : b < m.size ∧ o < m.extent b := by
  by_cases hb : b < m.size
  · refine ⟨hb, Classical.byContradiction fun c => h ?_⟩
    simp only [Mem.extent, Array.getElem?_eq_getElem hb, Option.map_some, Option.getD_some] at c
    simp [Mem.cell, hb, c]
  · exact (h (by simp [Mem.cell, hb])).elim

theorem spot_block {ρ : Frame} {a64 p} {m : Mem} {b} (h : b < m.size) : ρ.spot a64 p m (.block b) = some (ρ.block b, m.extent b, m.opened b) := by
  simp [Frame.spot, Mem.extent, Mem.opened, h]

theorem copy_returns {p f a64 i E} (h : Edge.Copies p f a64) :
    ∃ entry, p.labels.lookup f = some entry ∧
      ∃ T : List Val → Frame → List Isa.Core.Event, ∀ a m, (∃ r, Through (.copy a64) i E a m r) → a.length ≤ 6 ∧
        ∀ (ρ : Frame) s u, ρ.Calls a64 p m entry a s → ∃ r, Through (.copy a64) i E a m r ∧ ρ.Returns a64 p m u s (T (shown (.copy a64) a) ρ) r := by
  classical
  obtain ⟨entry, h1, h⟩ := h
  refine ⟨entry, h1, fun a ρ => if k : Isa.Core.Loaded ρ.env p then
    let n (j : Nat) := ((a[j]?.bind Val.nat).getD 0)
    (h _ k).choose (.ofNat 64 (ρ.block (n 0) + n 1)) (.ofNat 64 (ρ.block (n 2) + n 3)) (n 4) ρ.sp else [], fun a m ⟨r, t⟩ => ?_⟩
  obtain ⟨X, -, l, D⟩ := id t
  obtain ⟨len, -, _, x, _, _, _, C, hr, e, -, w, -⟩ := (call_iff (F := copying) rfl).1 D
  obtain ⟨d, s, n, h0, h1, h2, le, ap, ok, rm, -, rfl, -, rfl, -⟩ := copying_iff.1 C
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ := a <;> try cases len
  simp [copying] at h0 h1 h2
  subst h0 h1 h2
  cases hr
  refine ⟨by simp, fun ρ σ u c => ⟨r, t, ?_⟩⟩
  rw [Mem.shrink_of_le _ _ (by simp)] at w
  simp only [Mem.room_iff, Mem.ok_iff] at ok rm
  have sd := spot_block (ρ := ρ) (a64 := a64) (p := p) rm.1.1
  have ss := spot_block (ρ := ρ) (a64 := a64) (p := p) ok.1
  have ld := c.low _ _ sd
  have ls := c.low _ _ ss
  have far {w a} (ne : Spot.block d.blk ≠ w) (k : ρ.spot a64 p m w = some a) := c.apart _ _ _ _ ne sd k rm.2
  dsimp only at ld ls far
  have nd : (BitVec.ofNat 64 (ρ.block d.blk + d.off)).toNat = ρ.block d.blk + d.off := by rw [BitVec.toNat_ofNat]; omega
  have ns : (BitVec.ofNat 64 (ρ.block s.blk + s.off)).toNat = ρ.block s.blk + s.off := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨σ', st, rip, sp, kept, mem, safe⟩ := (h _ c.loaded).choose_spec σ u (.ofNat 64 (ρ.block d.blk + d.off))
    (.ofNat 64 (ρ.block s.blk + s.off)) ρ.sp n c.rip (c.args 0 _ rfl) (c.args 1 _ rfl) (c.args 2 _ rfl) c.sp.1 le
    (by simp only [nd]; omega) (by simp only [ns]; omega)
    (by
      simp only [nd, ns]
      by_cases e : d.blk = s.blk
      · simp only [Ptr.apart, e, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at ap; rw [e]; omega
      · have := far (by simpa using e) ss; dsimp only at this; omega)
    (by
      rintro rfl
      have := far (w := .link) nofun rfl
      have := c.low .link _ rfl
      simp only [nd] at *; omega)
  have within {e : Isa.Core.Event} {a : W} {n} (k : Edge.Within e a n) (lt : a.toNat + n < 2 ^ 64) (z : e.size ≠ 0) :
      a.toNat ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ a.toNat + n := by
    have := e.addr.isLt
    simp only [Edge.Within, BitVec.toNat_sub] at k; omega
  simp only [shown, c.loaded, dite_true, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, Val.nat, Option.getD_some]
  refine ⟨σ', st, rip.trans (by rw [← c.link]), sp, kept, .inl (by simpa [Val.outlive] using e), holds_iff.2 fun b o => ?_,
    fun b => w ▸ Mem.shape_write .., fun e he => ?_⟩
  · rw [w, mem, Mem.cell_write, length_read]
    by_cases k : b = d.blk ∧ d.off ≤ o ∧ o - d.off < n ∧ o < m.extent b
    · rw [ite_eq_left k]
      obtain ⟨rfl, k⟩ := k
      have q : BitVec.ofNat 64 (ρ.block d.blk + o) - BitVec.ofNat 64 (ρ.block d.blk + d.off) = BitVec.ofNat 64 (o - d.off) := by
        rw [show ρ.block d.blk + o = ρ.block d.blk + d.off + (o - d.off) by omega, BitVec.ofNat_add (ρ.block d.blk + d.off), BitVec.add_comm, BitVec.add_sub_cancel]
      rw [q, ite_eq_left (by rw [BitVec.toNat_ofNat]; omega), ← BitVec.ofNat_add, List.getD_eq_getElem?_getD, read_get k.2.1, Nat.add_assoc]
      exact holds_iff.1 c.holds _ _
    · rw [ite_eq_right k]
      by_cases z : m.cell b o = .unset
      · rw [z]; trivial
      have i := cell_inside z
      have lb := c.low _ _ (spot_block i.1)
      rw [ite_eq_right]; · exact holds_iff.1 c.holds _ _
      simp only [BitVec.toNat_sub, nd, BitVec.toNat_ofNat] at lb ⊢
      by_cases e : d.blk = b
      · subst e; omega
      · have := far (by simpa using e) (spot_block i.1); dsimp only at this; omega
  · by_cases z : e.size = 0
    · exact .inl z
    rcases safe e he with k | k | ⟨rd, k | ⟨rfl, k⟩⟩
    · exact .inl k
    · have := within k (by simp only [nd]; omega) z
      exact .inr ⟨_, _, sd, by simp only [nd] at this ⊢; omega, by simp only [nd] at this ⊢; omega, fun _ => rm.2⟩
    · have := within k (by simp only [ns]; omega) z
      exact .inr ⟨_, _, ss, by simp only [ns] at this ⊢; omega, by simp only [ns] at this ⊢; omega, by simp [rd]⟩
    · have := c.low .link _ rfl
      have := within k (by dsimp only at this; omega) z
      exact .inr ⟨.link, _, rfl, this.1, this.2, by simp [rd]⟩

end PQ.Join
