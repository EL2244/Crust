import Rime.Mldsa87.Proof.HashBytes.OffsetRead
open Rime.Mldsa87.Encoding
noncomputable section
namespace Rime.Mldsa87.Streamed
open Finset Function Shared.Games Common
def newWord (q : ℕ → ℕ × Bool) (e v : ℕ) : ℕ := v / 2048 * 2048 + (q e).1
def write (q : ℕ → ℕ × Bool) (u : B 816) : B 816 := fun i =>
  (bitPack 1 (fun e : Fin 80 => (q e).2.toNat) ++ (reset fits (newWord q) 0 (words u)).flatMap le16).getD i 0
variable {q : ℕ → ℕ × Bool}
theorem write_bytes (u : B 816) : (write q u).bytes =
    bitPack 1 (fun e : Fin 80 => (q e).2.toNat) ++ (reset fits (newWord q) 0 (words u)).flatMap le16 :=
  bytes_getD (by rw [List.length_append, bitPack_length, pairs_length, reset_length, words_length])
theorem write_signs (u : B 816) {e : ℕ} (h : e < 80) : (le (B.take 10 (write q u))).testBit e = (q e).2 :=
  signs_of (fun e => (q e).2) (write_bytes u) ⟨e, h⟩
variable (h : Ranged q 80)
include h
theorem word_keeps (e v : ℕ) (c : fits e v) : fits e (newWord q e v) := by
  have a := fits_iff.1 c; have := h e a.1
  exact fits_iff.2 ⟨a.1, by unfold newWord; omega⟩
theorem write_words (u : B 816) : words (write q u) = reset fits (newWord q) 0 (words u) :=
  words_of (write_bytes u) (bitPack_length ..) ((reset_length ..).trans (words_length u))
    (reset_all (fun e v c l => by have := h e (fits_iff.1 c).1; have := (fits_iff.1 c).1; unfold newWord; omega) 0 (words_lt u))
theorem write_taken (u : B 816) : taken fits 0 (words (write q u)) = (taken fits 0 (words u)).mapIdx (newWord q) := by
  rw [write_words h, taken_reset (word_keeps h)]; simp only [zero_add]
theorem picked_write (u : B 816) {e : ℕ} (c : e < (taken fits 0 (words u)).length) :
    picked (le (B.take 10 (write q u))) (words (write q u)) e = q e := by
  have l : e < 80 := by simpa using (fits_iff.1 (taken_ok 0 _ e c)).1
  have := h e l
  refine Prod.ext ?_ (write_signs u l)
  simp only [picked]
  rw [write_taken h, List.getD_eq_getElem _ _ (by simpa using c), List.getElem_mapIdx, newWord]; omega
omit h
abbrev Picks := (e : Fin 80) → Fin (1713 + e) × Bool
def Picks.at (p : Picks) (e : ℕ) : ℕ × Bool := if h : e < 80 then ((p ⟨e, h⟩).1, (p ⟨e, h⟩).2) else (0, false)
theorem Picks.ranged (p : Picks) : Ranged p.at 80 := fun e h => by
  have := (p ⟨e, h⟩).1.2; simp only [Picks.at, dif_pos h] at this ⊢; omega
def Picks.of (q : ℕ → ℕ × Bool) (h : Ranged q 80) : Picks := fun e => (⟨(q e).1, by have := h e e.2; omega⟩, (q e).2)
theorem at_of (h : Ranged q 80) {e : ℕ} (l : e < 80) : (Picks.of q h).at e = q e := by simp only [Picks.at, dif_pos l, Picks.of]
theorem picks_ext {p p' : Picks} (h : ∀ e < 80, p.at e = p'.at e) : p = p' := funext fun e => by
  have := h e e.2
  simp only [Picks.at, dif_pos e.2, Prod.mk.injEq] at this
  exact Prod.ext (Fin.ext this.1) this.2
def held (p : Picks) (u : B 816) (e : ℕ) : ℕ × Bool := let x := picked (le (B.take 10 u)) (words u) e
  (if e < (taken fits 0 (words u)).length then x.1 else (p.at e).1, x.2)
theorem held_ranged (p : Picks) (u : B 816) : Ranged (held p u) 80 := fun e h => by
  simp only [held]; split_ifs
  exacts [picked_ranged _ _ e h, p.ranged e h]
def swapPicks (z : Picks × B 816) : Picks × B 816 := (.of (held z.1 z.2) (held_ranged _ _), write z.1.at z.2)
theorem swapPicks_twice : Involutive swapPicks := by
  rintro ⟨p, u⟩
  have len : (taken fits 0 (words (write p.at u))).length = (taken fits 0 (words u)).length := by
    rw [write_taken p.ranged, List.length_mapIdx]
  refine Prod.ext (picks_ext fun e l => ?_) (stream_ext ?_ fun e l => ?_)
  · refine (at_of (held_ranged _ _) l).trans (show held (.of (held p u) (held_ranged p u)) (write p.at u) e = p.at e from ?_)
    rw [held, len, at_of _ l]
    by_cases c : e < (taken fits 0 (words u)).length
    · rw [if_pos c, picked_write p.ranged u c]
    · rw [if_neg c, held, if_neg c]; exact Prod.ext rfl (write_signs u l)
  · simp only [swapPicks]
    rw [write_words (Picks.ranged _), write_words p.ranged]
    refine reset_reset (word_keeps p.ranged) 0 _ fun i hi => ?_
    have c := fits_iff.1 (taken_ok 0 _ i hi)
    simp only [zero_add] at c ⊢
    have := p.ranged i c.1
    rw [newWord, newWord, at_of _ c.1, held, if_pos hi, picked, List.getD_eq_getElem _ _ hi]
    dsimp only; omega
  · simp only [swapPicks]
    rw [write_signs _ l, at_of _ l]; rfl

def wide (y : Offsets) (p : ℕ) : SignType := if h : p < 1792 then y.1 ⟨p, h⟩ else 0
def Ranks.at (r : Ranks) (e : ℕ) : ℕ := if h : e < 80 then r ⟨e, h⟩ else 0
theorem Ranks.le (r : Ranks) : ∀ e < 80, r.at e ≤ e := fun e h => by
  have := (r ⟨e, h⟩).2; simp only [Ranks.at, dif_pos h] at this ⊢; omega
theorem wide_val (y : Offsets) (p : Fin (7 * 256)) : wide y p = y.1 p := dif_pos p.2
theorem wide_weight (y : Offsets) : (marked (1712 + 80) (wide y)).length = 80 := by
  rw [← card_marked (n := 7 * 256) (by norm_num)]; simp only [wide_val]; exact y.2
theorem plant_write (y : Offsets) (z : B 816 × Ranks) : plantOffset y z = write (back z.2.at 80 (wide y)) z.1 := rfl
def unpack (z : Offsets × Ranks) : Picks := .of (back z.2.at 80 (wide z.1)) (state_back (wide_weight _) z.2.le).1
theorem unpack_bijective : Bijective unpack := by
  refine ⟨fun z z' e => ?_, fun p => ?_⟩
  · have b : ∀ i < 80, back z.2.at 80 (wide z.1) i = back z'.2.at 80 (wide z'.1) i := fun i l =>
      (at_of _ l).symm.trans ((congrArg (·.at i) e).trans (at_of _ l))
    have y : z.1 = z'.1 := Subtype.ext (funext fun p => by
      rw [← wide_val, ← wide_val, ← (state_back (wide_weight _) z.2.le).2 p p.2, state_congr b,
        (state_back (wide_weight _) z'.2.le).2 p p.2])
    refine Prod.ext y (funext fun i => Fin.ext ?_)
    have := rank_unique (wide_weight z.1) z.2.le z'.2.le (fun i l => (b i l).trans (by rw [y])) i i.2
    simpa only [Ranks.at, dif_pos i.2] using this
  · obtain ⟨r, a, b⟩ := rank_exists p.ranged
    let y : Offsets := ⟨fun i => state p.at 80 i, (card_marked (by norm_num) _).trans (state_facts p.ranged).2⟩
    let s : Ranks := fun e => ⟨r e, Nat.lt_succ_of_le (a e e.2)⟩
    refine ⟨(y, s), picks_ext fun e l => (at_of _ l).trans ?_⟩
    rw [back, undo_congr (r := s.at) (r' := r) fun i c => dif_pos c]
    exact b _ (fun i c => dif_pos c) e l
theorem write_congr {q' : ℕ → ℕ × Bool} (h : Ranged q 80) (h' : Ranged q' 80) (e : ∀ i < 80, q i = q' i) (u : B 816) :
    write q u = write q' u := by
  have k {ok : ℕ → ℕ → Bool} {f g : ℕ → ℕ → ℕ} (s : ∀ i v, ok i v → f i v = g i v) (i l) : reset ok f i l = reset ok g i l := by
    induction l generalizing i with
    | nil => rfl
    | cons v l ih => by_cases c : ok i v <;> simp [reset, c, ih, s i v]
  refine stream_ext ?_ fun i l => by rw [write_signs _ l, write_signs _ l, e i l]
  rw [write_words h, write_words h']
  exact k (fun i v c => by rw [newWord, newWord, e i (fits_iff.1 c).1]) ..
theorem plant_unpack (y : Offsets) (z : B 816 × Ranks) : plantOffset y z = write (unpack (y, z.2)).at z.1 :=
  write_congr (state_back (wide_weight y) z.2.le).1 (Picks.ranged _) (fun _ l => (at_of _ l).symm) _
theorem offset_law : ((unif Offsets).bind fun y => (unif (B 816 × Ranks)).map (plantOffset y)) = unif _ := by
  rw [← swap_law swapPicks_twice, ← unif_onto (Equiv.ofBijective _ unpack_bijective), unif_pair]
  refine congrArg _ (funext fun y => ?_)
  refine (unif_pair fun z => PMF.pure (plantOffset y z)).trans ((PMF.bind_comm ..).trans (congrArg _ (funext fun r => ?_)))
  exact congrArg _ (funext fun u => congrArg _ (plant_unpack y (u, r)))
theorem offset_back (y : Offsets) (z : B 816 × Ranks) (n : ¬ count fits 0 (words (plantOffset y z)) < 80) :
    offsetOf (plantOffset y z) = y := by
  obtain ⟨a, b⟩ := state_back (wide_weight y) z.2.le
  rw [plant_write] at n ⊢
  rw [count_eq, write_taken a, List.length_mapIdx] at n
  refine Subtype.ext (funext fun p => ?_)
  rw [offsetOf_val, spread_state, state_congr fun e l => picked_write a z.1 (by omega)]
  exact (b p p.2).trans (wide_val y p)
end Rime.Mldsa87.Streamed
