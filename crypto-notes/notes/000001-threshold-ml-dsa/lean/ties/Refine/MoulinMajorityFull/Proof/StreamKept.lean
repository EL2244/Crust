import Refine.MoulinMajorityFull.Proof.StreamXof
/-! # The samples that a draw keeps

A draw by rejection reads samples, which the game calls words, and keeps those below its modulus. The code's draw of
count values may read 2 count + 1,024 samples, where the game's reads up to 2^22 + 1,024. Stream.Unspent says that the
code's samples serve. Then both draws keep the same samples, for at most 2^21 values within the 2^25 bytes of a
stream. -/
open Refine.MoulinMajorityFull
noncomputable section
namespace MoulinMajority
open Common (Bytes)

/-- The samples below m among the first n from byte start on, each with its number. -/
def Stream.keptIn' (s : Stream) (m start n : ℕ) : List (ℕ × ℕ) := let bits := m.log2 + 1; let w := (bits + 7) / 8
  ((List.range n).map fun i => (integer (s.read (start + w * i) w) % 2 ^ bits, i)).filter (·.1 < m)
/-- A draw of count values below m from byte start on finds them among the 2 count + 1,024 samples that the code may read. -/
def Stream.Unspent' (s : Stream) (m start count : ℕ) : Prop := count ≤ (s.keptIn' m start (2 * count + 1024)).length
theorem Stream.kept_eq_in' (s : Stream) (m start : ℕ) : s.kept m start = s.keptIn' m start (2 ^ 22 + 1024) := by
  unfold Stream.kept Stream.keptIn'; with_reducible rfl

namespace Tie
/-- Sample number i of w bytes, least significant first, cut to its low bits. -/
def _root_.Refine.MoulinMajorityFull.Xof.word (t : Xof) (bits w i : ℕ) : ℕ := lead (t.past (w * i)) w % 2 ^ bits
def _root_.Refine.MoulinMajorityFull.Xof.kept (t : Xof) (m bits w n : ℕ) : List (ℕ × ℕ) := ((List.range n).map fun i => (t.word bits w i, i)).filter (·.1 < m)
variable {t : Xof} {g : Stream} {m bits w n start count : ℕ}

@[simp] theorem _root_.Refine.MoulinMajorityFull.kept_zero : t.kept m bits w 0 = [] := rfl
theorem _root_.Refine.MoulinMajorityFull.kept_succ : t.kept m bits w (n + 1) =
    t.kept m bits w n ++ if t.word bits w n < m then [(t.word bits w n, n)] else [] := by
  simp only [Xof.kept, List.range_succ, List.map_append, List.filter_append, List.map_singleton, List.filter_singleton]
  congr 1
  split <;> simp [*]
theorem _root_.Refine.MoulinMajorityFull.kept_prefix {n' : ℕ} (h : n ≤ n') : t.kept m bits w n <+: t.kept m bits w n' := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [kept_succ]; exact ih.trans (List.prefix_append ..)
theorem _root_.Refine.MoulinMajorityFull.kept_length_le : (t.kept m bits w n).length ≤ n :=
  (List.length_filter_le ..).trans (by simp)
theorem _root_.Refine.MoulinMajorityFull.word_past (k i : ℕ) : (t.past (w * k)).word bits w i = t.word bits w (k + i) := by
  rw [Xof.word, past_past, ← Nat.mul_add, Xof.word]
theorem _root_.Refine.MoulinMajorityFull.kept_none (h : ∀ j < n, ¬ t.word bits w j < m) : t.kept m bits w n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [kept_succ, ih fun j hj => h j (by omega), if_neg (h n (by omega))]; rfl
theorem _root_.Refine.MoulinMajorityFull.kept_head (h : ∃ i, t.word bits w i < m) (hn : Nat.find h < n) :
    (t.kept m bits w n).headD 0 = (t.word bits w (Nat.find h), Nat.find h) := by
  obtain ⟨r, e⟩ := kept_prefix (t := t) (m := m) (bits := bits) (w := w) (Nat.succ_le_of_lt hn)
  rw [← e, kept_succ, kept_none fun j hj => Nat.find_min h hj, if_pos (Nat.find_spec h)]; rfl
theorem _root_.Refine.MoulinMajorityFull.exists_of_kept (h : 1 ≤ (t.kept m bits w n).length) : ∃ i < n, t.word bits w i < m := by
  by_contra c
  rw [kept_none fun j hj hw => c ⟨j, hj, hw⟩] at h
  exact absurd h (by decide)

theorem _root_.Refine.MoulinMajorityFull.Xof.Reads.kept (h : t.Reads g start) (hb : bits = m.log2 + 1) (hw : w = (bits + 7) / 8) (hn : start + w * n ≤ 2 ^ 25) :
    t.kept m bits w n = g.keptIn' m start n := by
  unfold Xof.kept Stream.keptIn'
  dsimp only
  rw [← hb, ← hw]
  refine congrArg (List.filter _) (List.map_congr_left fun i hi => ?_)
  have : w * (i + 1) ≤ w * n := Nat.mul_le_mul_left w (List.mem_range.1 hi)
  rw [Xof.word, ← integer_first, (h.past _).first (by rw [Nat.mul_add_one] at this; omega)]
theorem _root_.Refine.MoulinMajorityFull.keptIn_prefix {n' : ℕ} (h : n ≤ n') : g.keptIn' m start n <+: g.keptIn' m start n' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Stream.keptIn'
  dsimp only
  rw [List.range_add, List.map_append, List.filter_append]
  exact List.prefix_append ..
theorem _root_.Refine.MoulinMajorityFull.prefix_getD {α : Type} {a b : List α} (h : a <+: b) {k : ℕ} (hk : k < a.length) (d : α) : b.getD k d = a.getD k d := by
  obtain ⟨r, rfl⟩ := h
  exact List.getD_append _ _ _ _ hk
theorem _root_.Refine.MoulinMajorityFull.kept_getD {k : ℕ} (hn : n ≤ 2 ^ 22 + 1024) (hk : k < (g.keptIn' m start n).length) :
    (g.kept m start).getD k 0 = (g.keptIn' m start n).getD k 0 := by
  rw [Stream.kept_eq_in']
  generalize 2 ^ 22 + 1024 = N at hn ⊢
  exact prefix_getD (keptIn_prefix hn) hk 0
theorem _root_.Refine.MoulinMajorityFull.draw_fun : Stream.draw = fun (s : Stream) m k => ((s.kept m 0).getD k 0).1 := rfl
theorem _root_.Refine.MoulinMajorityFull.draw_getD (k : ℕ) : g.draw m k = ((g.kept m 0).getD k 0).1 := by rw [draw_fun]
theorem _root_.Refine.MoulinMajorityFull.Xof.Reads.draw (h : t.Reads g 0) (hb : bits = m.log2 + 1) (hw : w = (bits + 7) / 8) (hw' : w ≤ 6) (hc : count ≤ 2 ^ 21)
    (u : g.Unspent' m 0 count) : count ≤ (t.kept m bits w (2 * count + 1024)).length ∧
      ∀ k < count, ((t.kept m bits w (2 * count + 1024)).getD k 0).1 = g.draw m k := by
  have : w * (2 * count + 1024) ≤ 6 * (2 * count + 1024) := Nat.mul_le_mul_right _ hw'
  rw [h.kept hb hw (by omega)]
  refine ⟨u, fun k hk => ?_⟩
  rw [draw_getD, kept_getD (n := 2 * count + 1024) (by omega) (hk.trans_le u)]
theorem _root_.Refine.MoulinMajorityFull.Xof.Reads.head (h : t.Reads g start) (hb : bits = m.log2 + 1) (hw : w = (bits + 7) / 8) (hn : start + w * 1026 ≤ 2 ^ 25)
    (u : g.Unspent' m start 1) : ∃ e : ∃ i, t.word bits w i < m, Nat.find e < 1026 ∧
      (g.kept m start).headD 0 = (t.word bits w (Nat.find e), Nat.find e) := by
  have k := h.kept hb hw hn
  obtain ⟨i, hi, lt⟩ := exists_of_kept (n := 1026) (k.symm ▸ (show 1 ≤ (g.keptIn' m start 1026).length from u))
  have f := (Nat.find_min' (⟨i, lt⟩ : ∃ i, t.word bits w i < m) lt).trans_lt hi
  refine ⟨⟨i, lt⟩, f, ?_⟩
  have p := kept_getD (g := g) (m := m) (start := start) (n := 1026) (k := 0) (by omega) u
  generalize g.kept m start = a at p ⊢
  generalize 1026 = N at *
  rw [← kept_head ⟨i, lt⟩ f, k, List.headD_eq_head?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.head?_eq_getElem?,
    ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, p]
end Tie
end MoulinMajority
