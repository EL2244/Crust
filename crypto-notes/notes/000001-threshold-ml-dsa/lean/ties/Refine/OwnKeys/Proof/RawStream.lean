import Refine.OwnKeys.Statement.Raw
/-! # The parts of a reading can be put into a stream, and taken out again -/
noncomputable section
namespace Refine.OwnKeys.Raw
open Classical

/-! ## Places depend on the pattern before the end -/
/-- Kept candidates never end. -/
def Lasts (p : ℕ → Prop) : Prop := ∀ m, {k | p (m + k)}.Infinite
variable {p p' : ℕ → Prop}
theorem place_kept (h : Lasts p) (t e : ℕ) : p (place p t e) := Nat.nth_mem_of_infinite (h _) e
theorem place_lt (h : Lasts p) (t : ℕ) {e : ℕ} (he : e < 21) : place p t e < 2 * start p (t + 1) := by
  have := Nat.nth_monotone (h (2 * start p t)) (show e ≤ 20 by omega)
  simp only [place, start] at *; omega
theorem start_mono : Monotone (start p) := monotone_nat_of_le_succ fun t => by simp only [start]; omega
theorem place_end (h : Lasts p) {t n e : ℕ} (ht : t < n) (he : e < 21) : place p t e < 2 * start p n :=
  (place_lt h t he).trans_le (Nat.mul_le_mul_left 2 (start_mono ht))
theorem place_inj (h : Lasts p) {t t' e e' : ℕ} (he : e < 21) (he' : e' < 21) (q : place p t e = place p t' e') :
    t = t' ∧ e = e' := by
  have lt {t t' e e' : ℕ} (he : e < 21) (l : t < t') : place p t e < place p t' e' :=
    (place_end h l he).trans_le (Nat.le_add_right ..)
  obtain l | rfl | l := lt_trichotomy t t'
  · exact absurd q (lt he l).ne
  · exact ⟨rfl, Nat.nth_injective (h _) (Nat.add_left_cancel q)⟩
  · exact absurd q (lt he' l).ne'
theorem nth_same {q q' : ℕ → Prop} (h : (setOf q).Infinite) (e : ℕ) (s : ∀ k ≤ Nat.nth q e, q' k ↔ q k) :
    Nat.nth q' e = Nat.nth q e := by
  have c : Nat.count q' (Nat.nth q e) = e := by
    rw [← Nat.count_nth_of_infinite h e, Nat.nth_count (Nat.nth_mem_of_infinite h e), Nat.count_eq_card_filter_range,
      Nat.count_eq_card_filter_range]
    exact congrArg _ (Finset.filter_congr fun j hj => s j (Finset.mem_range.1 hj).le)
  have := Nat.nth_count (p := q') ((s _ le_rfl).2 (Nat.nth_mem_of_infinite h e))
  rwa [c] at this
theorem place_of_start (h : Lasts p) {n t e : ℕ} (s : ∀ k < 2 * start p n, p' k ↔ p k) (ht : t < n) (he : e < 21)
    (a : start p' t = start p t) : Nat.nth (fun k => p' (2 * start p' t + k)) e = Nat.nth (fun k => p (2 * start p t + k)) e := by
  rw [a]
  exact nth_same (h _) e fun k hk => s _ (lt_of_le_of_lt (Nat.add_le_add_left hk _) (place_end h ht he))
theorem start_same (h : Lasts p) {n : ℕ} (s : ∀ k < 2 * start p n, p' k ↔ p k) : ∀ t ≤ n, start p' t = start p t
  | 0, _ => rfl
  | t + 1, ht => by
    have a := start_same h s t (by omega)
    rw [start, start, place_of_start h s ht (by omega) a, a]
theorem place_same (h : Lasts p) {n t e : ℕ} (s : ∀ k < 2 * start p n, p' k ↔ p k) (ht : t < n) (he : e < 21) :
    place p' t e = place p t e := by
  have a := start_same h s t ht.le
  rw [place, place, place_of_start h s ht he a, a]

/-! ## Bytes and candidates -/
variable {h : Shape} {o o' : Parts} {f : Stream}
def fresh (h : Shape) (o : Parts) (f : Stream) (k : ℕ) : ℕ :=
  if e : ∃ x : Fin h.n × Fin 21, place (keeps f h.a) x.1 x.2 = k then (o.2.1 e.choose.1 e.choose.2).val else cand f h.a k
def spell (c : ℕ → ℕ) (s r : ℕ) : Fin 256 :=
  .ofNat 256 (if r = 0 then c (2 * s) else if r = 1 then c (2 * s) / 256 + 16 * (c (2 * s + 1) % 16) else c (2 * s + 1) / 16)
theorem mend_eq (j : ℕ) : h.mend o f j = if j < h.a then o.1 j else if j < h.mid f then
    spell (fresh h o f) ((j - h.a) / 3) ((j - h.a) % 3) else if j < h.mid f + h.b then o.2.2 (j - h.mid f) else f j := rfl
theorem cand_lt (f : Stream) (a k : ℕ) : cand f a k < 4096 := by
  simp only [cand]
  have := (f (a + 3 * (k / 2))).2; have := (f (a + 3 * (k / 2) + 1)).2; have := (f (a + 3 * (k / 2) + 2)).2
  split <;> omega
theorem val_lt (x : ZMod 3329) : x.val < 3329 := ZMod.val_lt x
theorem fresh_lt (k : ℕ) : fresh h o f k < 4096 := by
  unfold fresh; split
  exacts [(val_lt _).trans (by norm_num), cand_lt ..]
theorem mend_step {s r : ℕ} (hs : s < start (keeps f h.a) h.n) (hr : r < 3) :
    h.mend o f (h.a + 3 * s + r) = spell (fresh h o f) s r := by
  rw [mend_eq, if_neg (by omega), if_pos (by unfold Shape.mid; omega), show (h.a + 3 * s + r - h.a) / 3 = s by omega,
    show (h.a + 3 * s + r - h.a) % 3 = r by omega]
theorem cand_mend {k : ℕ} (hk : k < 2 * start (keeps f h.a) h.n) : cand (h.mend o f) h.a k = fresh h o f k := by
  have s : k / 2 < start (keeps f h.a) h.n := by omega
  have a := mend_step (o := o) s (r := 0) (by omega)
  have x := fresh_lt (h := h) (o := o) (f := f) (2 * (k / 2)); have y := fresh_lt (h := h) (o := o) (f := f) (2 * (k / 2) + 1)
  simp only [cand]
  rw [Nat.add_zero] at a
  rw [a, mend_step s (r := 1) (by omega), mend_step s (r := 2) (by omega)]
  simp only [spell, Fin.val_ofNat, if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  split
  · rw [show fresh h o f k = fresh h o f (2 * (k / 2)) from congrArg _ (by omega)]; omega
  · rw [show fresh h o f k = fresh h o f (2 * (k / 2) + 1) from congrArg _ (by omega)]; omega
theorem spell_cand (f : Stream) (a s : ℕ) {r : ℕ} (hr : r < 3) : spell (cand f a) s r = f (a + 3 * s + r) := by
  have := (f (a + 3 * s)).2; have := (f (a + 3 * s + 1)).2; have := (f (a + 3 * s + 2)).2
  have e0 : cand f a (2 * s) = (f (a + 3 * s)).val + 256 * ((f (a + 3 * s + 1)).val % 16) := by simp [cand]
  have e1 : cand f a (2 * s + 1) = (f (a + 3 * s + 1)).val / 16 + 16 * (f (a + 3 * s + 2)).val := by
    simp only [cand, show (2 * s + 1) / 2 = s by omega, show (2 * s + 1) % 2 = 1 by omega, one_ne_zero, if_false]
  refine Fin.ext ?_
  simp only [spell, Fin.val_ofNat, e0, e1]
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  all_goals simp only [if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.add_zero]; omega

variable (L : Lasts (keeps f h.a))
include L
theorem keeps_mend (k : ℕ) (hk : k < 2 * start (keeps f h.a) h.n) : keeps (h.mend o f) h.a k ↔ keeps f h.a k := by
  rw [keeps, cand_mend hk, fresh]; split
  · rename_i e; exact iff_of_true (val_lt _) (e.choose_spec ▸ place_kept L _ _)
  · rfl
theorem mid_mend : h.mid (h.mend o f) = h.mid f := by
  rw [Shape.mid, start_same L (keeps_mend L) _ le_rfl]; rfl
theorem place_mend (x : Fin h.n × Fin 21) : place (keeps (h.mend o f) h.a) x.1 x.2 = place (keeps f h.a) x.1 x.2 :=
  place_same L (keeps_mend L) x.1.2 x.2.2
theorem fresh_place (x : Fin h.n × Fin 21) : fresh h o f (place (keeps f h.a) x.1 x.2) = (o.2.1 x.1 x.2).val := by
  have e : ∃ y : Fin h.n × Fin 21, place (keeps f h.a) y.1 y.2 = place (keeps f h.a) x.1 x.2 := ⟨x, rfl⟩
  obtain ⟨a, b⟩ := place_inj L e.choose.2.2 x.2.2 e.choose_spec
  rw [fresh, dif_pos e, a, Fin.ext b]
omit L in
/-- The parts are equal where a hash of this shape reads them. -/
def Agree (h : Shape) (o o' : Parts) : Prop :=
  (∀ j < h.a, o.1 j = o'.1 j) ∧ (∀ t < h.n, o.2.1 t = o'.2.1 t) ∧ ∀ j < h.b, o.2.2 j = o'.2.2 j
theorem out_mend : Agree h (h.out (h.mend o f)) o := by
  refine ⟨fun j hj => (mend_eq j).trans (if_pos hj), fun t ht => funext fun e => ?_, fun j hj => ?_⟩
  · show ((cand _ _ _ : ℕ) : ZMod 3329) = _
    rw [place_mend L (⟨t, ht⟩, e), cand_mend (place_end L ht e.2), fresh_place L (⟨t, ht⟩, e), ZMod.natCast_zmod_val]
  · show h.mend o f _ = _
    have : h.a ≤ h.mid f := Nat.le_add_right ..
    rw [mid_mend L, mend_eq, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem mend_mend (A : Agree h o' (h.out f)) : h.mend o' (h.mend o f) = f := by
  have back (k : ℕ) (hk : k < 2 * start (keeps f h.a) h.n) : fresh h o' (h.mend o f) k = cand f h.a k := by
    rw [fresh]; split <;> rename_i e
    · have s := e.choose_spec
      generalize e.choose = x at s
      rw [place_mend L] at s
      rw [A.2.1 _ x.1.2, ← s]
      exact ZMod.val_cast_of_lt (place_kept L ..)
    · rw [cand_mend hk, fresh, dif_neg]
      simpa only [place_mend L] using e
  funext j
  have : h.a ≤ h.mid f := Nat.le_add_right ..
  rw [mend_eq, mid_mend L]
  split_ifs with a b c
  · exact A.1 j a
  · have s : (j - h.a) / 3 < start (keeps f h.a) h.n := by unfold Shape.mid at b; omega
    rw [spell, back _ (by omega), back _ (by omega)]
    exact (spell_cand f h.a _ (Nat.mod_lt _ (by omega))).trans (congrArg f (by omega))
  · exact (A.2.2 _ (by omega)).trans (congrArg f (by omega))
  · rw [mend_eq, if_neg a, if_neg b, if_neg c]
omit L

/-! ## Blocks -/
theorem lasts (t : Block) (a : ℕ) : Lasts (keeps (stream t) a) := fun m => (Set.Ici_infinite (2 ^ 17)).mono fun k hk => by
  have hk : 2 ^ 17 ≤ k := hk
  have z (j : ℕ) (hj : 2 ^ 16 ≤ j) : stream t j = 0 := dif_neg (by omega)
  show cand _ _ _ < _
  simp only [cand]
  rw [z _ (by omega), z _ (by omega), z _ (by omega)]; simp
theorem stream_mend {t : Block} (e : Ends h t) : (stream fun j => h.mend o (stream t) j) = h.mend o (stream t) := by
  funext j
  have : h.a ≤ h.mid (stream t) := Nat.le_add_right ..
  unfold Ends at e
  rw [stream]; split
  · rfl
  · rw [mend_eq, if_neg (by omega), if_neg (by omega), if_neg (by omega), stream, dif_neg ‹_›]
end Refine.OwnKeys.Raw
