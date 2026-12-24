import MoulinMajority.Proof.ByteEncode
import MoulinMajority.Proof.ByteGa
open Common
noncomputable section
namespace MoulinMajority.Byte.Fill
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Moulin.Engine (nth)

def word (w : ℕ) (s : Stream) (i : ℕ) : ℕ := integer (s.read (w * i) w)
variable (N D m bits w : ℕ)
def idx (s : Stream) : List ℕ := (List.range N).filter fun i => word w s i % 2 ^ bits < m
def put (u : Stream) (v : Fin D → ℕ) : Stream := fun p => let k := (idx N m bits w u).idxOf (p / w)
  if k < D then (le w (word w u (p / w) / 2 ^ bits * 2 ^ bits + nth v k)).getD (p % w) 0 else u p
def val (s : Stream) (k : ℕ) : ℕ := (((idx N m bits w s).map fun i => (word w s i % 2 ^ bits, i)).getD k 0).1
structure Sized : Prop where (room : w * N ≤ 2 ^ 25) (dvd : 2 ^ bits ∣ 256 ^ w) (low : m ≤ 2 ^ bits) (pos : 0 < w)
variable {N D m bits w} {u : Stream} {v : Fin D → ℕ}

theorem integer_lt (d : Bytes) : integer d < 256 ^ d.length := by
  induction d with
  | nil => exact Nat.one_pos
  | cons b d ih =>
    show b.val + 256 * integer d < 256 ^ (d.length + 1)
    have := b.2; rw [pow_succ]; omega
theorem le_integer (d : Bytes) : le d.length (integer d) = d := by
  induction d with
  | nil => rfl
  | cons b d ih =>
    have := b.2
    rw [List.length_cons, le_succ, show integer (b :: d) = b.val + 256 * integer d from rfl,
      show (b.val + 256 * integer d) / 256 = integer d by omega, ih]
    congr 1
    exact Fin.ext (show (b.val + 256 * integer d) % 256 = b.val by omega)
theorem read_length (s : Stream) (a n : ℕ) : (s.read a n).length = n := by simp [Stream.read]
theorem word_lt (s : Stream) (i : ℕ) : word w s i < 256 ^ w := (integer_lt (s.read (w * i) w)).trans_eq (by rw [read_length])
theorem mem_idx {i} : i ∈ idx N m bits w u ↔ i < N ∧ word w u i % 2 ^ bits < m := by simp [idx]
theorem idx_nodup : (idx N m bits w u).Nodup := List.nodup_range.filter _
theorem mem_of_idxOf (full : D ≤ (idx N m bits w u).length) {i} (h : (idx N m bits w u).idxOf i < D) : i ∈ idx N m bits w u :=
  List.idxOf_lt_length_iff.1 (h.trans_le full)
theorem nth_lt (r : ∀ k, v k < m) {k} (h : k < D) : nth v k < m := by rw [nth_of_lt v h]; exact r _
theorem new_lt (S : Sized N m bits w) {x y : ℕ} (hx : x < 256 ^ w) (hy : y < m) : x / 2 ^ bits * 2 ^ bits + y < 256 ^ w := by
  obtain ⟨c, e⟩ := S.dvd
  have l := S.low
  rw [e] at hx ⊢
  have : x / 2 ^ bits + 1 ≤ c := Nat.div_lt_of_lt_mul hx
  nlinarith
theorem word_put (S : Sized N m bits w) (r : ∀ k, v k < m) {i} (hi : i < N) : word w (put N D m bits w u v) i =
    if (idx N m bits w u).idxOf i < D then word w u i / 2 ^ bits * 2 ^ bits + nth v ((idx N m bits w u).idxOf i) else word w u i := by
  have lt {j} (h : j < w) : w * i + j < 2 ^ 25 := by have := S.room; nlinarith
  have dv {j} (h : j < w) : (w * i + j) / w = i := by rw [Nat.mul_add_div S.pos, Nat.div_eq_of_lt h, add_zero]
  have md {j} (h : j < w) : (w * i + j) % w = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  split_ifs with c
  · have e : (put N D m bits w u v).read (w * i) w = le w (word w u i / 2 ^ bits * 2 ^ bits + nth v ((idx N m bits w u).idxOf i)) := by
      refine List.ext_getElem (by rw [read_length, le_length]) fun j h h' => ?_
      rw [read_length] at h
      simp only [Stream.read, List.getElem_map, List.getElem_range, nth_of_lt _ (lt h), put, dv h, md h, if_pos c]
      exact List.getD_eq_getElem _ _ h'
    rw [word, e, integer_le, Nat.mod_eq_of_lt (new_lt S (word_lt ..) (nth_lt r c))]
  · refine congrArg integer (List.map_congr_left fun j h => ?_)
    rw [List.mem_range] at h
    simp only [nth_of_lt _ (lt h), put, dv h, if_neg c]
theorem low_put (S : Sized N m bits w) (r : ∀ k, v k < m) {i} (hi : i < N) (c : (idx N m bits w u).idxOf i < D) :
    word w (put N D m bits w u v) i % 2 ^ bits = nth v ((idx N m bits w u).idxOf i) ∧
      word w (put N D m bits w u v) i / 2 ^ bits = word w u i / 2 ^ bits := by
  have l := (nth_lt r c).trans_le S.low
  rw [word_put S r hi, if_pos c, mul_comm]
  exact ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt l], by rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt l, add_zero]⟩
variable (S : Sized N m bits w) (full : D ≤ (idx N m bits w u).length)
include S full
theorem idx_put (r : ∀ k, v k < m) : idx N m bits w (put N D m bits w u v) = idx N m bits w u := by
  refine List.filter_congr fun i hi => decide_eq_decide.2 ?_
  rw [List.mem_range] at hi
  by_cases c : (idx N m bits w u).idxOf i < D
  · rw [(low_put S r hi c).1]; exact iff_of_true (nth_lt r c) (mem_idx.1 (mem_of_idxOf full c)).2
  · rw [word_put S r hi, if_neg c]
omit S in
theorem val_at {k} (h : k < D) : val N m bits w u k = word w u ((idx N m bits w u)[k]'(h.trans_le full)) % 2 ^ bits := by
  rw [val, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h.trans_le full), List.getElem_map]
theorem val_put (r : ∀ k, v k < m) (k : Fin D) : val N m bits w (put N D m bits w u v) k = v k := by
  have lt := k.2.trans_le full
  have at' : (idx N m bits w u).idxOf (idx N m bits w u)[k.val] = k := idx_nodup.idxOf_getElem _ lt
  rw [val_at (by rw [idx_put S full r]; exact full) k.2]
  simp only [idx_put S full r]
  rw [(low_put S r (mem_idx.1 (List.getElem_mem lt)).1 (by rw [at']; exact k.2)).1, at', nth_of_lt v k.2]
theorem put_put (r : ∀ k, v k < m) (v' : Fin D → ℕ) : put N D m bits w (put N D m bits w u v) v' = put N D m bits w u v' := by
  funext p
  conv_lhs => rw [put]
  conv_rhs => rw [put]
  rw [idx_put S full r]
  split_ifs with c
  · rw [(low_put S r (mem_idx.1 (mem_of_idxOf full c)).1 c).2]
  · exact if_neg c
theorem put_val : put N D m bits w u (fun k => val N m bits w u k) = u := by
  funext p
  rw [put]
  split_ifs with c
  swap; · rfl
  have mem := mem_of_idxOf full c
  have lt : p.val % w < w := Nat.mod_lt _ S.pos
  rw [nth_of_lt _ c, val_at full c]
  simp only [List.getElem_idxOf]
  rw [Nat.div_add_mod', word]
  have e := le_integer (u.read (w * (p / w)) w)
  rw [read_length] at e
  rw [e, List.getD_eq_getElem _ _ (by rw [read_length]; exact lt)]
  simp only [Stream.read, List.getElem_map, List.getElem_range, Nat.div_add_mod, nth_of_lt _ p.2]
omit S full

theorem kept_is : Stream.kept = fun (s : Stream) m start => ((List.range (2 ^ 22 + 1024)).map fun i =>
    (integer (s.read (start + (m.log2 + 1 + 7) / 8 * i) ((m.log2 + 1 + 7) / 8)) % 2 ^ (m.log2 + 1), i)).filter (·.1 < m) := rfl
theorem spent_is : Stream.Spent = fun m s => (Stream.kept s m 0).length < 2 ^ 21 := rfl
theorem draw_is : Stream.draw = fun s m k => ((Stream.kept s m 0).getD k 0).1 := rfl
theorem val_is : Fill.val = fun N m bits w s k => (((idx N m bits w s).map fun i => (word w s i % 2 ^ bits, i)).getD k 0).1 := rfl
theorem refused_is : Stream.refused = fun s m =>
    (List.range (2 ^ 22 + 1024)).map fun i => if i ∈ (Stream.kept s m 0).map (·.2) then 0 else 1 := rfl
def fillOn (L : Stream → List ℕ) (m : ℕ) (u : Stream) (v : Drawn) : Stream := fun p =>
  if (L u).idxOf (p / ((m.log2 + 1 + 7) / 8)) < 2 ^ 21 then
    (le ((m.log2 + 1 + 7) / 8) (integer (u.read ((m.log2 + 1 + 7) / 8 * (p / ((m.log2 + 1 + 7) / 8))) ((m.log2 + 1 + 7) / 8)) /
      2 ^ (m.log2 + 1) * 2 ^ (m.log2 + 1) + nth v ((L u).idxOf (p / ((m.log2 + 1 + 7) / 8))))).getD (p % ((m.log2 + 1 + 7) / 8)) 0
  else u p
theorem fill_is : Stream.fill = fun u m v =>
    fillOn (fun s => (Stream.kept s m 0).map (·.2)) m (if (Stream.kept u m 0).length < 2 ^ 21 then 0 else u) v := rfl
theorem put_on (N m : ℕ) (u : Stream) (v : Drawn) : put N (2 ^ 21) m (m.log2 + 1) ((m.log2 + 1 + 7) / 8) u v =
    fillOn (idx N m (m.log2 + 1) ((m.log2 + 1 + 7) / 8)) m u v := rfl
end MoulinMajority.Byte.Fill
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Byte.Fill
open Moulin.Engine (nth)

theorem filter_words (N m bits w : ℕ) (u : Stream) :
    ((List.range N).map fun i => (integer (u.read (0 + w * i) w) % 2 ^ bits, i)).filter (·.1 < m) =
      (idx N m bits w u).map fun i => (word w u i % 2 ^ bits, i) := by
  simp only [zero_add, List.filter_map]; rfl
abbrev places (m : ℕ) (u : Stream) : List ℕ := idx (2 ^ 22 + 1024) m (m.log2 + 1) ((m.log2 + 1 + 7) / 8) u
abbrev onto (m : ℕ) (u : Stream) (v : Drawn) : Stream := put (2 ^ 22 + 1024) (2 ^ 21) m (m.log2 + 1) ((m.log2 + 1 + 7) / 8) u v
theorem kept_places (m : ℕ) (u : Stream) :
    u.kept m 0 = (places m u).map fun i => (word ((m.log2 + 1 + 7) / 8) u i % 2 ^ (m.log2 + 1), i) := by
  rw [kept_is]; exact filter_words ..
theorem kept_snd (m : ℕ) (u : Stream) : (u.kept m 0).map (·.2) = places m u := by
  rw [kept_places]; generalize places m u = L; rw [List.map_map]; exact List.map_id _
theorem spent_iff {m : ℕ} {u : Stream} : ¬ u.Spent m ↔ 2 ^ 21 ≤ (places m u).length := by
  rw [spent_is]; beta_reduce; rw [kept_places, List.length_map, not_lt]
theorem draw_val (m : ℕ) (u : Stream) (n : ℕ) : u.draw m n = Fill.val (2 ^ 22 + 1024) m (m.log2 + 1) ((m.log2 + 1 + 7) / 8) u n := by
  rw [draw_is, val_is]; beta_reduce; rw [kept_places]
theorem fill_over (m : ℕ) (u : Stream) (v : Drawn) : u.fill m v = onto m (if u.Spent m then 0 else u) v := by
  rw [fill_is]; beta_reduce
  rw [show (fun s => (Stream.kept s m 0).map (·.2)) = places m from funext (kept_snd m)]
  refine Eq.trans ?_ (put_on ..).symm
  refine congrArg (fillOn (places m) m · v) ?_
  by_cases c : u.Spent m
  · rw [if_pos c, if_pos (by rw [spent_is] at c; exact c)]
  · rw [if_neg c, if_neg (by rw [spent_is] at c; exact c)]
theorem refused_places (m : ℕ) (u : Stream) :
    u.refused m = (List.range (2 ^ 22 + 1024)).map fun i => if i ∈ places m u then 0 else 1 := by
  rw [refused_is]; beta_reduce; rw [kept_snd]
theorem refused_length (m : ℕ) (u : Stream) : (u.refused m).length = 2 ^ 22 + 1024 := by
  rw [refused_places, List.length_map, List.length_range]
theorem refused_congr {m : ℕ} {u u' : Stream} (e : places m u = places m u') : u.refused m = u'.refused m := by
  rw [refused_places, refused_places, e]
theorem sized (h : Bool) : Sized (2 ^ 22 + 1024) (modulus h) ((modulus h).log2 + 1) (((modulus h).log2 + 1 + 7) / 8) := by
  have e : (modulus h).log2 + 1 = if h then 23 else 44 := by cases h <;> decide +kernel
  refine ⟨?_, ?_, (Nat.lt_log2_self).le, by omega⟩ <;> rw [e] <;> cases h <;> decide +kernel
theorem idx_zero (N bits w : ℕ) {m : ℕ} (h : 0 < m) : idx N m bits w 0 = List.range N := by
  refine List.filter_eq_self.2 fun i _ => decide_eq_true ?_
  have z (l : List ℕ) (a : ℕ) : integer (l.map fun j => nth (0 : Stream) (a + j)) = 0 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      show (nth (0 : Stream) (a + j)).val + 256 * integer _ = 0
      rw [ih]; unfold nth; split_ifs <;> rfl
  rw [word, Stream.read, z, Nat.zero_mod]; exact h
theorem modulus_pos (h : Bool) : 0 < modulus h := by cases h <;> decide +kernel
theorem zero_full (h : Bool) : ¬ Stream.Spent (modulus h) 0 := by
  rw [spent_iff]
  exact (show 2 ^ 21 ≤ 2 ^ 22 + 1024 by norm_num).trans_eq
    ((congrArg List.length (idx_zero (2 ^ 22 + 1024) _ _ (modulus_pos h))).trans List.length_range).symm
variable {h : Bool} {u : Stream} {v : Drawn}
theorem fill_full (full : ¬ u.Spent (modulus h)) (v) : u.fill (modulus h) v = onto (modulus h) u v := by
  rw [fill_over, if_neg full]
theorem fill_draw (u : Stream) (r : ∀ n, v n < modulus h) (n : Fin (2 ^ 21)) : (u.fill (modulus h) v).draw (modulus h) n = v n := by
  rw [fill_over, draw_val]
  refine val_put (sized h) (spent_iff.1 ?_) r n
  split_ifs with c
  exacts [zero_full h, c]
theorem places_fill (full : ¬ u.Spent (modulus h)) (r : ∀ n, v n < modulus h) :
    places (modulus h) (u.fill (modulus h) v) = places (modulus h) u := by
  rw [fill_full full]; exact idx_put (sized h) (spent_iff.1 full) r
theorem full_fill (full : ¬ u.Spent (modulus h)) (r : ∀ n, v n < modulus h) : ¬ (u.fill (modulus h) v).Spent (modulus h) := by
  rw [spent_iff, places_fill full r]; exact spent_iff.1 full
theorem refused_fill (full : ¬ u.Spent (modulus h)) (r : ∀ n, v n < modulus h) :
    (u.fill (modulus h) v).refused (modulus h) = u.refused (modulus h) := refused_congr (places_fill full r)
theorem fill_fill (full : ¬ u.Spent (modulus h)) (r : ∀ n, v n < modulus h) (v' : Drawn) :
    (u.fill (modulus h) v).fill (modulus h) v' = u.fill (modulus h) v' := by
  rw [fill_full (full_fill full r), fill_full full, fill_full full]; exact put_put (sized h) (spent_iff.1 full) r v'
theorem fill_self (full : ¬ u.Spent (modulus h)) : u.fill (modulus h) (fun n => u.draw (modulus h) n) = u := by
  rw [fill_full full, show (fun n : Fin (2 ^ 21) => u.draw (modulus h) n) = _ from funext fun n => draw_val _ u n]
  exact put_val (sized h) (spent_iff.1 full)
end MoulinMajority.Byte
