import NistP.Small.Aeneas.Join.Acts
import NistP.Small.Aeneas.Join.Promise
/-! # Inputs and results of a run, between the words of the call and those of the crate -/
namespace NistP.Small.Aeneas.Join
open Classical _root_.Aeneas _root_.Aeneas.Std fastp NistP.SmallBase Expect
open Isa (W)
open Isa.Core (byteOf)
variable {C : Curve} {K : Consts} {ι : ℕ → List ℕ} {X : Format C.p}

theorem says_head {i r} (hi : i < 19) (m : Meets C K ι i) (s : Says C K ι i r) : r.head? = some [0] ∨ r.head? = some [1] := by
  refine by_contra fun c => m fun r' => ?_
  have no {P : Prop} (h : r.head? = some [0] ∨ r.head? = some [1]) : P := absurd h c
  unfold Says at s ⊢
  split <;> simp only at s
  · intro d a b e; have := s d a b e; split at this
    · obtain ⟨_, _, -, rfl⟩ := this; exact no (.inl rfl)
    · subst this; exact no (.inr rfl)
  · intro d P a b e f; have := s d P a b e f; split at this
    · obtain ⟨_, -, rfl⟩ := this; exact no (.inl rfl)
    · subst this; exact no (.inr rfl)
  · intro d k e a b f g h j; have := s d k e a b f g h j; intro q; have := this q; split at this
    · obtain ⟨_, _, -, -, -, rfl⟩ := this; exact no (.inl rfl)
    · subst this; exact no (.inr rfl)
  · intro a b e h1 h2 h3 h4 h5 h6 h7 h8; obtain ⟨_, _, -, rfl⟩ := s a b e h1 h2 h3 h4 h5 h6 h7 h8; exact no (.inl rfl)
  · intro a b h1 h2 h3 h4; obtain rfl := s a b h1 h2 h3 h4; exact no (.inl rfl)
  · intro P Q t t' a b h1 h2 h3 h4 h5 h6; obtain ⟨_, _, rfl, -⟩ := s P Q t t' a b h1 h2 h3 h4 h5 h6; exact no (.inl rfl)
  · intro Q k h1 h2 h3 h4 h5; obtain ⟨_, _, -, -, rfl⟩ := s Q k h1 h2 h3 h4 h5; exact no (.inl rfl)
  · intro t k A E v h1 h2 h3 h4 h5 h6 h7 h8 h9; obtain ⟨_, _, _, rfl, -⟩ := s t k A E v h1 h2 h3 h4 h5 h6 h7 h8 h9; exact no (.inl rfl)
  · intro x y h1 h2 h3 h4 h5; obtain ⟨_, _, _, _, rfl, -⟩ := s x y h1 h2 h3 h4 h5; exact no (.inl rfl)
  · intro P a b c d h1 h2 h3 h4 h5; obtain ⟨_, _, -, -, -, rfl⟩ := s P a b c d h1 h2 h3 h4 h5; exact no (.inl rfl)
  · intro k h1 h2; obtain rfl := s k h1 h2; exact no (.inl rfl)
  · intro a b h1 h2 h3 h4; obtain rfl := s a b h1 h2 h3 h4; exact no (.inl rfl)
  · intro P Q t a b h1 h2 h3 h4 h5 h6; obtain ⟨_, _, rfl, -⟩ := s P Q t a b h1 h2 h3 h4 h5 h6; exact no (.inl rfl)
  · intro d P a b e f; have := s d P a b e f; split at this
    · obtain ⟨_, -, rfl⟩ := this; exact no (.inl rfl)
    · subst this; exact no (.inr rfl)
  · split at s <;> rename_i q
    · rw [if_pos q]; intro A B a b G d e E h1 h2 h3; obtain ⟨_, _, rfl, -⟩ := s A B a b G d e E h1 h2 h3; exact no (.inl rfl)
    rw [if_neg q]
    split at s <;> rename_i q
    · rw [if_pos q]; intro Q a b h1 h2 h3 h4 h5 h6 h7 h8; obtain ⟨_, _, rfl, -⟩ := s Q a b h1 h2 h3 h4 h5 h6 h7 h8; exact no (.inl rfl)
    · subst s; exact no (.inl rfl)
  · split at s <;> rename_i q
    · rw [if_pos q]; intro x y h1 h2 h3 h4 h5; obtain rfl := s x y h1 h2 h3 h4 h5; exact no (by split <;> simp)
    · subst s; exact no (.inl rfl)
  · split at s <;> rename_i q
    · subst s; exact no (.inl rfl)
    · rw [if_neg q]; intro P a b c d h1 h2 h3 h4 h5; obtain ⟨_, _, -, -, -, rfl⟩ := s P a b c d h1 h2 h3 h4 h5; exact no (.inl rfl)
  · split at s <;> rename_i q
    · rw [if_pos q]; intro Q a b h1 h2 h3 h4 h5 h6 h7 h8; obtain ⟨_, _, _, _, _, _, rfl, -⟩ := s Q a b h1 h2 h3 h4 h5 h6 h7 h8; exact no (.inl rfl)
    rw [if_neg q]
    split at s <;> rename_i q
    · rw [if_pos q]; intro Q k h1 h2 h3 h4 h5; obtain ⟨_, _, -, -, rfl⟩ := s Q k h1 h2 h3 h4 h5; exact no (.inl rfl)
    · subst s; exact no (.inl rfl)
  all_goals first | omega | skip
  · rw [if_neg (by omega)] at s ⊢; intro a x z h1 h2 h3 h4; obtain rfl := s a x z h1 h2 h3 h4; exact no (.inl rfl)

theorem _root_.NistP.Small.Spread.unique {F i} (hi : i ≠ 2) {P : C.Point} {r r'} (h : Spread C K F i P r) (h' : Spread C K F i P r') : r = r' := by
  obtain ⟨Z, _, -, z, ⟨l, a, rfl⟩, rfl⟩ := h
  obtain ⟨Z', _, -, z', ⟨l', a', rfl⟩, rfl⟩ := h'
  obtain rfl := z hi
  obtain rfl := z' hi
  congr 3
  generalize places _ _ ++ _ = q at a a'
  induction a generalizing l' with
  | nil => cases a'; rfl
  | cons h _ ih =>
    cases a' with | cons h' t' =>
    obtain ⟨x, y, ⟨_, e⟩, rfl⟩ := h
    obtain ⟨x', y', ⟨_, e'⟩, rfl⟩ := h'
    cases e.symm.trans e'
    rw [ih _ t']

theorem given_append {g : Given} {x rest : List W} (b : g.below x.length) (h : g.Holds X ι x) : g.Holds X ι (x ++ rest) := by
  have w {l : List ℕ} (h : l.all (· < x.length)) : Small.words (x ++ rest) l = Small.words x l :=
    List.map_congr_left fun i hi => List.getD_append _ _ _ _ (by simpa using List.all_eq_true.1 h i hi)
  cases g <;> simp only [Given.Holds, Given.below] at * <;> first | rwa [w b] | rwa [List.getD_append _ _ _ _ (by simpa using b)]

/-- A byte of the output, or words among the cells that are given back. -/
def seen (r : Run) : Arg → Bool
  | .elem _ l | .data _ l => l.all fun j => cellsOf r.out < j && j < r.results
  | .bits j lo len => cellsOf r.out < j && j < r.results || 0 < j && lo % 8 == 0 && lo < 64 && len == 8 && 8 * (j - 1) + lo / 8 < r.out
  | .const _ => true

theorem status_of {z r l} (h : Shows X z (.data 0 [0] :: l) r) : r.head? = some [(z.getD 0 0).toNat] := by
  obtain ⟨_, h, rfl⟩ := h
  cases h with | cons h _ => simpa [Arg.Holds, Format.has, Small.words, number] using h

theorem shows_results {r : Run} {y : Bool × machine.Memory × Slice U8} {z l v} (c : l.all (seen r)) (h : Shows X z (.data 0 [0] :: l) v) (hd : v.head? = some [0] ∨ v.head? = some [1])
    (s : y.1 = ((z.getD 0 0).toNat % 2 ^ 32 == 0)) (lo : y.2.2.val.length = r.out) (o : ∀ o (h : o < y.2.2.val.length), y.2.2.val[o].bv = byteOf z.tail o)
    (m : ∀ j (h : j < r.memOut.length), (wl y.2.1.val).getD r.memOut[j] 0 = z.getD (1 + cellsOf r.out + j) 0) : Shows X (resultsOf r y) (.data 0 [0] :: l) v := by
  have z0 : (resultsOf r y).getD 0 0 = z.getD 0 0 := by
    rw [status_of h] at hd
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hd
    apply BitVec.eq_of_toNat_eq
    rcases hd with e | e <;> simp only [resultsOf, s, e, List.cons_append, List.getD_cons_zero] <;> rfl
  have cell (j) (a : cellsOf r.out < j) (b : j < r.results) : (resultsOf r y).getD j 0 = z.getD j 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, j = 1 + cellsOf r.out + k := ⟨j - 1 - cellsOf r.out, by omega⟩
    have : k < r.memOut.length := by unfold Run.results at b; omega
    rw [← m k this, resultsOf, List.getD_append_right _ _ _ _ (by simp [packed_length]; omega)]
    simp [packed_length, Small.words, Nat.add_comm 1, this]
  have w {q : List ℕ} (h : q.all fun j => cellsOf r.out < j && j < r.results) : Small.words (resultsOf r y) q = Small.words z q :=
    List.map_congr_left fun j hj => by have := List.all_eq_true.1 h j hj; simp at this; exact cell j this.1 this.2
  obtain ⟨vs, h, e⟩ := h
  refine ⟨vs, ?_, e⟩
  cases h with | cons h t =>
  refine .cons (by simpa only [Arg.Holds, Small.words, List.map_cons, List.map_nil, z0] using h) ?_
  clear e
  induction t with
  | nil => exact .nil
  | @cons a _ _ _ h _ ih =>
    rw [List.all_cons, Bool.and_eq_true] at c
    refine .cons ?_ (ih c.2)
    have c := c.1
    cases a <;> simp only [Arg.Holds, seen] at h c ⊢
    · rwa [w c]
    · rwa [w c]
    · rename_i j lo' len _
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c
      rcases c with c | ⟨⟨⟨⟨c1, c2⟩, c3⟩, rfl⟩, c4⟩
      · rwa [cell j c.1 c.2]
      · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel] at c4
        have a := congrArg BitVec.toNat ((byteOf_packed c4 (lo ▸ c4)).trans (o _ (lo ▸ c4)))
        simp only [byteOf, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, show (8 * j + lo' / 8) / 8 = j by omega, show 8 * ((8 * j + lo' / 8) % 8) = lo' by omega, Prep.tail_getD, Nat.add_comm 1] at a
        rw [h, ← a, resultsOf, List.cons_append, List.getD_cons_succ, List.getD_append _ _ _ _ (by rw [packed_length]; unfold cellsOf; omega)]
    · exact h

theorem fields_of (v : ℕ → List ℕ) : ∀ (n w : ℕ) (f : ℕ → ℕ), (∀ j < n, v (f j) = [w / 2 ^ (8 * j) % 2 ^ 8]) → Fields w ((List.range n).map fun j => (8, v (f j)))
  | 0, _, _, _ => trivial
  | n + 1, w, f, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    exact ⟨by simpa using h 0 (by omega), fields_of v n _ (f ∘ .succ) fun j hj => by
      rw [Function.comp, h _ (by omega), Nat.div_div_eq_div_mul, ← pow_add, show 8 + 8 * j = 8 * j.succ by omega]⟩

theorem bytes_given {a : List U8} {n} (h : n ≤ a.length) (e : ι 0 = values ((bl a).take n)) : ∀ g ∈ Dump.bytesGiven 0 0 n, g.Holds X ι (packed a n) := by
  simp only [Dump.bytesGiven, List.forall_mem_map, List.mem_range, Given.Holds, Nat.zero_add]
  refine fun k hk => fields_of (fun j => ((ι 0).map ([·])).getD j []) _ _ (8 * k + ·) fun j hj => ?_
  have lt : 8 * k + j < n := by omega
  have b := congrArg BitVec.toNat (byteOf_packed (l := a) lt (by omega))
  simp only [byteOf, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega] at b
  rw [b]; simp [e, values, bl, lt, show 8 * k + j < a.length by omega]

theorem wants_at {α β} : ∀ (l : List (α × List β)) (s k j : ℕ) (hk : k < l.length) (hj : j < l[k].2.length),
    ((l.zipIdx s).flatMap fun x => x.1.2.map (·, x.2))[((l.take k).map (·.2.length)).sum + j]? = some (l[k].2[j], s + k)
  | a :: l, s, 0, j, _, hj => by simp at hj; simp [List.getElem?_append_left, hj]
  | a :: l, s, k + 1, j, hk, hj => by
    have := wants_at l (s + 1) k j (by simpa using hk) hj
    simp only [List.zipIdx_cons, List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    rw [List.getElem?_append_right (by simp; omega), List.length_map, Nat.add_assoc, Nat.add_sub_cancel_left, this, Nat.add_assoc, Nat.add_comm 1]

theorem shows_all {y} : ∀ (l : List Arg) (r : List (List ℕ)), l.length ≤ r.length → (∀ j (h : j < l.length), Shows X y [l[j]] [r.getD j []]) → Shows X y l (r.take l.length)
  | [], _, _, _ => ⟨[], .nil, rfl⟩
  | a :: l, b :: r, len, h => by
    obtain ⟨vs, p, e⟩ := shows_all l r (by simpa using len) fun j hj => h (j + 1) (by simpa using hj)
    obtain ⟨_, q, e'⟩ := h 0 (by simp)
    cases q with | cons q t => cases t; exact ⟨_ :: vs, .cons q p, by simpa [e] using e'⟩

end NistP.Small.Aeneas.Join
