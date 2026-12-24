import Refine.MoulinCore.Proof.Stream.Xof
open MoulinMajority
noncomputable section
namespace MoulinMajority
open Common (Bytes)

/-- The candidates below m among the first n from byte start on, each with its number. -/
def Stream.keptIn (s : Stream) (m start n : ℕ) : List (ℕ × ℕ) := let bits := m.log2 + 1; let w := (bits + 7) / 8
  ((List.range n).map fun i => (integer (s.read (start + w * i) w) % 2 ^ bits, i)).filter (·.1 < m)
/-- count values are found among the first 2 count + 1,024 candidates. -/
def Stream.Unspent (s : Stream) (m start count : ℕ) : Prop := count ≤ (s.keptIn m start (2 * count + 1024)).length
theorem Stream.kept_eq_in (s : Stream) (m start : ℕ) : s.kept m start = s.keptIn m start (2 ^ 22 + 1024) := by
  unfold Stream.kept Stream.keptIn; with_reducible rfl

end MoulinMajority
namespace Refine.Moulin
open Common (Bytes)
open Rust moulin_core
variable {t : Xof} {g : MoulinMajority.Stream} {m bits w n start count : ℕ}

@[simp] theorem kept_zero : t.kept m bits w 0 = [] := rfl
theorem kept_succ : t.kept m bits w (n + 1) =
    t.kept m bits w n ++ if t.word bits w n < m then [(t.word bits w n, n)] else [] := by
  simp only [Xof.kept, List.range_succ, List.map_append, List.filter_append, List.map_singleton, List.filter_singleton]
  congr 1
  split <;> simp [*]
theorem kept_prefix {n' : ℕ} (h : n ≤ n') : t.kept m bits w n <+: t.kept m bits w n' := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [kept_succ]; exact ih.trans (List.prefix_append ..)
theorem kept_length_le : (t.kept m bits w n).length ≤ n :=
  (List.length_filter_le ..).trans (by simp)
theorem kept_lt {x} (h : x ∈ t.kept m bits w n) : x.1 < m := by simpa using (List.mem_filter.1 h).2
theorem word_past (k i : ℕ) : (t.past (w * k)).word bits w i = t.word bits w (k + i) := by
  rw [Xof.word, past_past, ← Nat.mul_add, Xof.word]
theorem kept_none (h : ∀ j < n, ¬ t.word bits w j < m) : t.kept m bits w n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [kept_succ, ih fun j hj => h j (by omega), if_neg (h n (by omega))]; rfl
theorem kept_head (h : ∃ i, t.word bits w i < m) (hn : Nat.find h < n) :
    (t.kept m bits w n).headD 0 = (t.word bits w (Nat.find h), Nat.find h) := by
  obtain ⟨r, e⟩ := kept_prefix (t := t) (m := m) (bits := bits) (w := w) (Nat.succ_le_of_lt hn)
  rw [← e, kept_succ, kept_none fun j hj => Nat.find_min h hj, if_pos (Nat.find_spec h)]; rfl
theorem exists_of_kept (h : 1 ≤ (t.kept m bits w n).length) : ∃ i < n, t.word bits w i < m := by
  by_contra c
  rw [kept_none fun j hj hw => c ⟨j, hj, hw⟩] at h
  exact absurd h (by decide)

theorem _root_.moulin_core.Xof.Reads.kept (h : t.Reads g start) (hb : bits = m.log2 + 1) (hw : w = (bits + 7) / 8) (hn : start + w * n ≤ 2 ^ 25) :
    t.kept m bits w n = g.keptIn m start n := by
  unfold Xof.kept Stream.keptIn
  dsimp only
  rw [← hb, ← hw]
  refine congrArg (List.filter _) (List.map_congr_left fun i hi => ?_)
  have : w * (i + 1) ≤ w * n := Nat.mul_le_mul_left w (List.mem_range.1 hi)
  rw [Xof.word, ← integer_first, (h.past _).first (by rw [Nat.mul_add_one] at this; omega)]
theorem keptIn_prefix {n' : ℕ} (h : n ≤ n') : g.keptIn m start n <+: g.keptIn m start n' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Stream.keptIn
  dsimp only
  rw [List.range_add, List.map_append, List.filter_append]
  exact List.prefix_append ..
theorem prefix_getD {α : Type} {a b : List α} (h : a <+: b) {k : ℕ} (hk : k < a.length) (d : α) : b.getD k d = a.getD k d := by
  obtain ⟨r, rfl⟩ := h
  exact List.getD_append _ _ _ _ hk
theorem kept_getD {k : ℕ} (hn : n ≤ 2 ^ 22 + 1024) (hk : k < (g.keptIn m start n).length) :
    (g.kept m start).getD k 0 = (g.keptIn m start n).getD k 0 := by
  rw [Stream.kept_eq_in]
  generalize 2 ^ 22 + 1024 = N at hn ⊢
  exact prefix_getD (keptIn_prefix hn) hk 0
theorem kept_filter (hn : n ≤ 2 ^ 22 + 1024) : (g.kept m start).filter (·.2 < n) = g.keptIn m start n := by
  rw [Stream.kept_eq_in]
  generalize 2 ^ 22 + 1024 = N at hn ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold Stream.keptIn
  dsimp only
  rw [List.range_add, List.map_append, List.filter_append, List.filter_append]
  refine (congrArg₂ _ (List.filter_eq_self.2 ?_) (List.filter_eq_nil_iff.2 ?_)).trans (List.append_nil _)
  · simp only [List.mem_filter, List.mem_map, List.mem_range]
    rintro _ ⟨⟨j, hj, rfl⟩, -⟩
    simpa using hj
  · simp only [List.mem_filter, List.mem_map, List.mem_range]
    rintro _ ⟨⟨_, ⟨j, -, rfl⟩, rfl⟩, -⟩
    simp
theorem unspent_iff (hc : count ≤ 2 ^ 21) :
    g.Unspent m start count ↔ count ≤ ((g.kept m start).filter fun x => x.2 < 2 * count + 1024).length := by
  rw [kept_filter (by omega)]; rfl
/-- One value is served if and only if the first kept candidate lies among the first 1,026. -/
theorem unspent_one : g.Unspent m start 1 ↔ ∃ x ∈ (g.kept m start).head?, x.2 < 1026 := by
  have f := kept_filter (g := g) (m := m) (start := start) (n := 1026) (by omega)
  have p : g.keptIn m start 1026 <+: g.kept m start := by
    rw [Stream.kept_eq_in]
    generalize hN : 2 ^ 22 + 1024 = N
    exact keptIn_prefix (by omega)
  change 1 ≤ (g.keptIn m start 1026).length ↔ _
  generalize g.keptIn m start 1026 = a, g.kept m start = b at f p
  constructor
  · intro h
    obtain ⟨r, rfl⟩ := p
    obtain _ | ⟨x, a⟩ := a
    · simp at h
    · have : x ∈ (x :: a ++ r).filter (·.2 < 1026) := by rw [f]; simp
      exact ⟨x, rfl, by simpa using (List.mem_filter.1 this).2⟩
  · rintro ⟨x, hx, lt⟩
    exact List.length_pos_of_mem (a := x) (f ▸ List.mem_filter.2 ⟨List.mem_of_mem_head? hx, by simpa using lt⟩)
theorem draw_fun : Stream.draw = fun (s : MoulinMajority.Stream) m k => ((s.kept m 0).getD k 0).1 := rfl
theorem draw_getD (k : ℕ) : g.draw m k = ((g.kept m 0).getD k 0).1 := by rw [draw_fun]
theorem _root_.moulin_core.Xof.Reads.draw (h : t.Reads g 0) (hb : bits = m.log2 + 1) (hw : w = (bits + 7) / 8) (hw' : w ≤ 6) (hc : count ≤ 2 ^ 21)
    (u : g.Unspent m 0 count) : count ≤ (t.kept m bits w (2 * count + 1024)).length ∧
      ∀ k < count, ((t.kept m bits w (2 * count + 1024)).getD k 0).1 = g.draw m k := by
  have : w * (2 * count + 1024) ≤ 6 * (2 * count + 1024) := Nat.mul_le_mul_right _ hw'
  rw [h.kept hb hw (by omega)]
  refine ⟨u, fun k hk => ?_⟩
  rw [draw_getD, kept_getD (n := 2 * count + 1024) (by omega) (hk.trans_le u)]
theorem _root_.moulin_core.Xof.Reads.head (h : t.Reads g start) (hb : bits = m.log2 + 1) (hw : w = (bits + 7) / 8) (hn : start + w * 1026 ≤ 2 ^ 25)
    (u : g.Unspent m start 1) : ∃ e : ∃ i, t.word bits w i < m, Nat.find e < 1026 ∧
      (g.kept m start).headD 0 = (t.word bits w (Nat.find e), Nat.find e) := by
  have k := h.kept hb hw hn
  obtain ⟨i, hi, lt⟩ := exists_of_kept (n := 1026) (k.symm ▸ (show 1 ≤ (g.keptIn m start 1026).length from u))
  have f := (Nat.find_min' (⟨i, lt⟩ : ∃ i, t.word bits w i < m) lt).trans_lt hi
  refine ⟨⟨i, lt⟩, f, ?_⟩
  have p := kept_getD (g := g) (m := m) (start := start) (n := 1026) (k := 0) (by omega) u
  generalize g.kept m start = a at p ⊢
  generalize 1026 = N at *
  rw [← kept_head ⟨i, lt⟩ f, k, List.headD_eq_head?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.head?_eq_getElem?,
    ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, p]
end Refine.Moulin
