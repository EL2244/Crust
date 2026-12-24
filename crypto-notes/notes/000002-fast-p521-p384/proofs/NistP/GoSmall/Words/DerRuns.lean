import NistP.GoSmall.Words.DerRead
import NistP.GoSmall.Words.DerModel
import NistP.Edge.Tactic
/-! # der.go does what the model says -/
namespace NistP.GoSmall.Words.Der
open NistP.Edge
variable {X : Outside} {m : Mem} {p q : Ptr} {d : Bytes}

def pair (x : ℕ × ℕ) : ℕ := x.1 ||| x.2 <<< 64
theorem pair_low {x : ℕ × ℕ} (h : x.1 < 2 ^ 63) : pair x % 18446744073709551616 = x.1 := by
  rw [pair, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
theorem pair_high {x : ℕ × ℕ} (h : x.1 < 2 ^ 63) : pair x >>> 64 = x.2 := by
  rw [pair, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
theorem pair_lt {x : ℕ × ℕ} (h : x.1 < 2 ^ 63) (k : x.2 < 2 ^ 63) : pair x < 2 ^ 128 := by
  rw [pair, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega

macro "ways" : tactic => `(tactic| repeat' (refine If.both (fun _ => ?_) (fun _ => ?_) <;> edge))

theorem content_ran {tag a : ℕ} (hd : m.Holds p d) (hi : p.hi = p.off + d.length) (hl : d.length < 2 ^ 63) (ha : a ≤ d.length) :
    Ran lit X "content" [.int tag, .ptr p, .int a] m (.int (pair (content tag d a))) m := by
  edge_enter (Program.Extends.refl lit)
  edge
  ways
  all_goals simp only [content, at']; split_ifs <;> first | omega | (simp only [pair]; done) | (simp only [pair]; congr 3 <;> omega)

theorem integer_ran {a : ℕ} (hd : m.Holds p d) (hi : p.hi = p.off + d.length) (hl : d.length < 2 ^ 63) (ha : a ≤ d.length) :
    Ran lit X "integer" [.ptr p, .int a] m (.int (pair (integer' d a))) m := by
  have := content_le 2 d a
  have lo := pair_low (x := content 2 d a) (by omega)
  have up := pair_high (x := content 2 d a) (by omega)
  have := pair_lt (x := content 2 d a) (by omega) (by omega)
  edge_enter (Program.Extends.refl lit)
  edge [lo, up] calls [content_ran (tag := 2) hd hi hl ha]
  ways
  all_goals simp only [integer', at']; split_ifs <;> first | omega | (simp [pair]; done)

theorem shortest_ran (hd : m.Holds p d) (hi : p.hi = p.off + d.length) (hl : d.length ≤ 66) :
    Ran lit X "shortest" [.ptr p] m (.int (shortest d)) m := by
  edge_enter (Program.Extends.refl lit)
  edge
  edge_loop (fun i : ℕ => [(1, .int i)]) (fun _ => m) (fun i => i ≤ d.length ∧ beNat (d.drop i) = beNat d) (fun i => d.length - i)
  · edge_again 0
    rfl
  edge_turn i ⟨h1, h2⟩
  edge
  edge_split h
  · edge
    edge_again (i + 1)
    rw [← h2, drop_at (i := i) (by omega), show at' d i = 0 from h.2, beNat_cons]; simp
  · edge
    ways
    all_goals
      congr 1
      rw [shortest, ← h2]
      rcases Nat.lt_or_ge i d.length with c | c
      · have := beNat_lt (d.drop (i + 1))
        have := fewest (b := .ofNat (at' d i)) (c := d.drop (i + 1))
        have := fewest (b := 0) (c := d.drop i)
        rw [beNat_cons, show at' (d.drop i) 0 = at' d i from (at_of rfl 0).symm] at this
        rw [← drop_at c] at *
        simp only [List.length_drop, at', UInt8.ofNat_toNat, UInt8.toNat_zero, zero_mul, zero_add] at *
        omega
      · rw [List.drop_of_length_le c]; simp; omega

theorem read_ran {size} (hd : m.Holds p d) (hi : p.hi = p.off + d.length) (hl : d.length < 2 ^ 63) (hs : size ≤ 66)
    (hq : m.room q (2 * size) 1 = true) (hz : m.Holds q (zeros (2 * size))) (hj : q.hi = q.off + 2 * size) (ap : q.apart (2 * size) p d.length = true) :
    Ran lit X "readDER" [.ptr q, .ptr p] m (.int (if refused size d then 0 else 2 * size))
      (m.write q (bytes (if refused size d then zeros (2 * size) else beBytes size (beNat (found d).1) ++ beBytes size (beNat (found d).2)))) := by
  have back : m.write q (bytes (zeros (2 * size))) = m := by rw [← Ly.holds_read hz, Mem.write_read]
  have ap := Ly.apart_iff.1 ap
  have := content_le 48 d 0
  have l0 := pair_low (x := content 48 d 0) (by omega)
  have h0 := pair_high (x := content 48 d 0) (by omega)
  have := pair_lt (x := content 48 d 0) (by omega) (by omega)
  have := integer_le d (content 48 d 0).1
  have l1 := pair_low (x := integer' d (content 48 d 0).1) (by omega)
  have h1 := pair_high (x := integer' d (content 48 d 0).1) (by omega)
  have := pair_lt (x := integer' d (content 48 d 0).1) (by omega) (by omega)
  have := integer_le d (integer' d (content 48 d 0).1).2
  have l2 := pair_low (x := integer' d (integer' d (content 48 d 0).1).2) (by omega)
  have h2 := pair_high (x := integer' d (integer' d (content 48 d 0).1).2) (by omega)
  have := pair_lt (x := integer' d (integer' d (content 48 d 0).1).2) (by omega) (by omega)
  edge_enter (Program.Extends.refl lit)
  edge [l0, h0, l1, h1, l2, h2] calls [content_ran (tag := 48) hd hi hl (Nat.zero_le _), integer_ran hd hi hl]
  edge_split c
  · edge
    all_goals rw [if_pos (by unfold refused; dsimp only; omega)]
    exact back.symm
  · have n : ¬ refused size d := by unfold refused; dsimp only; omega
    obtain ⟨a, b, -⟩ := sound n
    simp only [if_neg n, ← padded a, ← padded b]
    rw [← back]
    edge
    have := halves a b
    simp only [found, length_cut (integer_le ..).2] at this ⊢
    rwa [show (q.hi - q.off) / 2 = size by omega]

theorem put_ran {A : Bytes} {k} (hd : m.Holds p d) (hi : p.hi = p.off + d.length) (hl : d.length ≤ 66) (hA : A.length ≤ 200) (hk : d.length + 3 ≤ k ∧ k ≤ 200)
    (hq : m.room q (A.length + k) 1 = true) (hj : q.hi = q.off + (A.length + k)) (ap : q.apart (A.length + k) p d.length = true) :
    Ran lit X "writeInteger" [.ptr q, .int A.length, .ptr p] (m.write q (bytes (A ++ zeros k))) (.int (A ++ Der.integer (beNat d)).length)
      (m.write q (bytes ((A ++ Der.integer (beNat d)) ++ zeros (k - (shortest d + 2))))) := by
  have ap := Ly.apart_iff.1 ap
  have := shortest_le (x := d)
  have hd' : (m.write q (bytes (A ++ zeros k))).Holds p d := Ly.holds_write hd (Ly.apart_iff.2 (by simp [zeros]; omega))
  edge_enter (Program.Extends.refl lit)
  edge calls [shortest_ran hd' hi hl]
  · simp [Der.integer, Der.element, length_short (show shortest d < 128 by omega), ← shortest.eq_1]; omega
  · rw [show p.hi - p.off = d.length by omega, show (if shortest d < d.length then shortest d else d.length) = min (shortest d) d.length by split <;> omega, placed hl hk.1]

theorem back {h : Bytes} (hz : m.Holds q h) : m.write q (bytes h) = m := by rw [← Ly.holds_read hz, Mem.write_read]

theorem write_ran {size} {r s : Bytes} (hd : m.Holds p (r ++ s)) (lr : r.length = size) (ls : s.length = size) (hi : p.hi = p.off + 2 * size) (hs : size ≤ 66)
    (hq : m.room q (2 * size + 9) 1 = true) (hj : q.hi = q.off + (2 * size + 9)) (ap : q.apart (2 * size + 9) p (2 * size) = true) :
    Ran lit X "writeDER" [.ptr q, .ptr p] (m.write q (bytes (zeros (2 * size + 9)))) (.int (Der.signature (beNat r) (beNat s)).length)
      (m.write q (bytes (Der.signature (beNat r) (beNat s) ++ zeros (2 * size + 9 - (Der.signature (beNat r) (beNat s)).length)))) := by
  have ap := Ly.apart_iff.1 ap
  have := shortest_le (x := r)
  have := shortest_le (x := s)
  have hr : m.Holds ⟨p.blk, p.off, p.off + (p.hi - p.off) / 2, p.off⟩ r := by edge_side
  have ht : m.Holds ⟨p.blk, p.lo, p.hi, p.off + (p.hi - p.off) / 2⟩ s := by edge_side
  have li (x : Bytes) (h : shortest x < 128) : (Der.integer (beNat x)).length = shortest x + 2 := by simp [Der.integer, Der.element, length_short h, ← shortest.eq_1]
  have lr' := li r (by omega)
  have ls' := li s (by omega)
  have put (A : Bytes) (h : A.length = 2 ∨ A.length = 3) : _ ∧ _ :=
    ⟨put_ran (X := X) (A := A) (k := 2 * size + 9 - A.length) (q := q) hr (by dsimp only; omega) (by omega) (by omega) (by omega) (by edge_side) (by omega) (by edge_side),
     put_ran (X := X) (A := A ++ Der.integer (beNat r)) (k := 2 * size + 9 - A.length - (shortest r + 2)) (q := q) ht (by dsimp only; omega) (by omega) (by simp; omega) (by omega)
      (by edge_side) (by simp; omega) (by edge_side)⟩
  have e (A : Bytes) (h : A = 48 :: Der.length (4 + (shortest r + shortest s))) : A ++ Der.integer (beNat r) ++ Der.integer (beNat s) = Der.signature (beNat r) (beNat s) := by
    rw [h, Der.signature, Der.element, List.append_assoc, List.length_append, lr', ls']; congr 3; omega
  edge_enter (Program.Extends.refl lit)
  edge
  refine ⟨_, _, shortest_ran (d := r) (by edge_side) (by dsimp only; omega) (by omega), ?_⟩
  edge
  refine ⟨_, _, shortest_ran (d := s) (by edge_side) (by dsimp only; omega) (by omega), ?_⟩
  edge
  edge_split c
  · edge
    have := put [48, 129, .ofNat (4 + (shortest r + shortest s))] (.inr rfl)
    have e := e _ (congrArg _ (length_long (by omega) (by omega)).symm)
    refine ⟨_, _, this.1, ?_⟩
    edge
    refine ⟨_, _, this.2, ?_⟩
    edge
    · rw [e]
    · rw [← e]; simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil, lr', ls']; congr 4; omega
  · edge
    have := put [48, .ofNat (4 + (shortest r + shortest s))] (.inl rfl)
    have e := e _ (congrArg _ (length_short (by omega)).symm)
    refine ⟨_, _, this.1, ?_⟩
    edge
    refine ⟨_, _, this.2, ?_⟩
    edge
    · rw [e]
    · rw [← e]; simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil, lr', ls']; congr 4; omega

end NistP.GoSmall.Words.Der
