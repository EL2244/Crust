import Refine.Gyre.Statement.Raw
/-! # A value of a label can be put into a block, and taken out again -/
noncomputable section
namespace Refine.Gyre.Raw
open Common Classical
open _root_.Gyre
open Party (Label Input Table text byte)
open Circuit (nth)
open Hash (triple kept out)

theorem tag_inj {a b : Label} (h : tag a = tag b) : a = b := by
  have : ∀ a b : Label, text (Hash.label a) = text (Hash.label b) → a = b := by decide +kernel
  exact this a b (congrArg Subtype.val h)
theorem nth_lt {α : Type} [Zero α] {n i : ℕ} (f : Fin n → α) (h : i < n) : nth f i = f ⟨i, h⟩ := dif_pos h
theorem nth_ge {α : Type} [Zero α] {n i : ℕ} (f : Fin n → α) (h : ¬ i < n) : nth f i = 0 := dif_neg h
theorem val_byte (n : ℕ) : (byte n).val = n % 256 := rfl
/-- The three bytes of triple `i` after `put`. -/
theorem nth_put (v f) {i c : ℕ} (hi : i < 2 ^ 26) (hc : c < 3) : (nth (put v f) (3 * i + c)).val =
    if triple (nth f) i < q ∧ before (nth f) i < 2 ^ 25 then ((nth v (before (nth f) i)).val + 2 ^ 23 * ((nth f (3 * i + 2)).val / 128)) / 256 ^ c % 256
    else (nth f (3 * i + c)).val := by
  have h : 3 * i + c < 3 * 2 ^ 26 := by omega
  rw [nth_lt _ h, nth_lt _ h, put]
  simp only [show (3 * i + c) / 3 = i by omega, show (3 * i + c) % 3 = c by omega]
  split <;> rfl
theorem val_lt (x : Fq) : x.val < 8380417 := ZMod.val_lt x
theorem triple_put (v f i) : triple (nth (put v f)) i =
    if i < 2 ^ 26 ∧ triple (nth f) i < q ∧ before (nth f) i < 2 ^ 25 then (nth v (before (nth f) i)).val else triple (nth f) i := by
  by_cases hi : i < 2 ^ 26
  · have a := nth_put v f hi (c := 0) (by omega); have b := nth_put v f hi (c := 1) (by omega); have c := nth_put v f hi (c := 2) (by omega)
    have := val_lt (nth v (before (nth f) i)); have := (nth f (3 * i + 2)).2
    simp only [hi, true_and]
    split <;> rename_i h
    · rw [if_pos h] at a b c; rw [triple, show 3 * i = 3 * i + 0 from rfl, a, b, c]; omega
    · rw [if_neg h] at a b c; rw [triple, show 3 * i = 3 * i + 0 from rfl, a, b, c]; rfl
  · simp only [hi, false_and, if_false, triple]
    rw [nth_ge _ (by omega), nth_ge _ (by omega), nth_ge _ (by omega), nth_ge _ (by omega), nth_ge _ (by omega), nth_ge _ (by omega)]
theorem keeps_put (v f i) : triple (nth (put v f)) i < q ↔ triple (nth f) i < q := by
  rw [triple_put]; split <;> rename_i h
  · exact iff_of_true (val_lt _) h.2.1
  · rfl
theorem before_put (v f i) : before (nth (put v f)) i = before (nth f) i := by
  simp only [before, keeps_put]
theorem full_put (v f) : Full (put v f) ↔ Full f := by rw [Full, before_put]; rfl
/-- The place of kept triple number `k`. -/
theorem place {f : ℕ → Fin 256} {k m : ℕ} (h : k < before f m) : ∃ i < m, triple f i < q ∧ before f i = k ∧ kept f k = triple f i := by
  have lt := Nat.nth_lt_of_lt_count h
  have c : ∀ hf : {i | triple f i < q}.Finite, k < hf.toFinset.card := fun hf => h.trans_le (Nat.count_le_card hf m)
  exact ⟨_, lt, Nat.nth_mem k c, Nat.count_nth c, rfl⟩
theorem kept_at {f : ℕ → Fin 256} {i : ℕ} (h : triple f i < q) : kept f (before f i) = triple f i := by
  rw [kept, before, Nat.nth_count (p := (triple f · < q)) h]
theorem kept_put (v) {f} (h : Full f) (k : Fin (2 ^ 25)) : kept (nth (put v f)) k = v k := by
  obtain ⟨i, hi, a, b, e⟩ := place (k.2.trans_le ((full_put v f).2 h))
  rw [before_put] at b
  rw [e, triple_put, if_pos ⟨hi, (keeps_put ..).1 a, b ▸ k.2⟩, b, nth_lt _ k.2, ZMod.natCast_zmod_val]
theorem put_put (v f) : put (fun k => kept (nth f) k) (put v f) = f := by
  funext j
  obtain ⟨i, c, hc, e⟩ : ∃ i c, c < 3 ∧ j.val = 3 * i + c := ⟨j / 3, j % 3, by omega, by omega⟩
  have hi : i < 2 ^ 26 := by omega
  have back (g : Block) : g j = nth g (3 * i + c) := by rw [nth_lt _ (e ▸ j.2)]; exact congrArg g (Fin.ext e)
  refine Fin.ext ?_
  rw [back (put _ _), back f, nth_put _ _ hi hc]
  simp only [keeps_put, before_put]
  have two := nth_put v f hi (c := 2) (by omega); have own := nth_put v f hi hc
  split <;> rename_i h
  · rw [if_pos h] at two
    have : (nth (fun k : Fin (2 ^ 25) => kept (nth f) k) (before (nth f) i)).val = triple (nth f) i := by
      rw [nth_lt _ h.2, kept_at h.1, ZMod.val_natCast, Nat.mod_eq_of_lt h.1]
    rw [this, two, triple]
    have := val_lt (nth v (before (nth f) i)); have := (nth f (3 * i)).2; have := (nth f (3 * i + 1)).2; have := (nth f (3 * i + 2)).2
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    all_goals (try simp only [Nat.add_zero]); omega
  · rw [own, if_neg h]
theorem streams_tag (l : Label) : Streams (tag l) ↔ l ∈ [Label.challenge, .points, .pads, .give] :=
  ⟨fun ⟨_, h, e⟩ => tag_inj e ▸ h, fun h => ⟨l, h, rfl⟩⟩
theorem full_mend (l v f) (h : Streams (tag l) → Full f) : Streams (tag l) → Full (mend l v f) := fun s => by
  have := (streams_tag l).1 s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl <;> exact (full_put v f).2 (h s)
theorem out_mend (l v f) (h : Streams (tag l) → Full f) : out l (nth (mend l v f)) = v := by
  cases l <;> funext k <;> first
    | exact kept_put v (h ((streams_tag _).2 (by simp))) k
    | exact (nth_lt _ (k.2.trans (by norm_num))).trans (dif_pos k.2)
theorem mend_mend (l v f) : mend l (out l (nth f)) (mend l v f) = f := by
  cases l <;> first
    | exact put_put v f
    | (funext j; simp only [mend, out]; split <;> rename_i h
       · exact nth_lt _ j.2
       · rfl)
theorem real : Real := fun r ⟨l, x⟩ h => by
  have same {i} (hi : i < 3 * 2 ^ 26) : nth (r (tag l, x)).1 i = Hash.xof l x.1 i := (nth_lt _ hi).trans (h _)
  have tr {i} (hi : i < 2 ^ 26) : triple (nth (r (tag l, x)).1) i = triple (Hash.xof l x.1) i := by
    rw [triple, triple, same (by omega), same (by omega), same (by omega)]
  have stream (s : Streams (tag l)) (k : Fin (2 ^ 25)) : kept (nth (r (tag l, x)).1) k = kept (Hash.xof l x.1) k := by
    obtain ⟨i, hi, a, b, e⟩ := place (k.2.trans_le ((r (tag l, x)).2 s))
    have c : before (Hash.xof l x.1) i = k := by
      rw [← b, before, before, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      exact congrArg _ (Finset.filter_congr fun j hj => by rw [tr ((Finset.mem_range.1 hj).trans hi)])
    rw [e, ← c, kept_at (tr hi ▸ a), tr hi]
  show out l _ = out l _
  cases l <;> funext k <;> first
    | exact stream ((streams_tag _).2 (by simp)) k
    | exact same (k.2.trans (by norm_num))
end Refine.Gyre.Raw
