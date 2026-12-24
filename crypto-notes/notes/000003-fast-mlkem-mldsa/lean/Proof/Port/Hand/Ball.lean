import Proof.Port.Hand.Kem
/-! # The portable challenge -/
namespace PQ.Port.Hand
open NistP.Edge PQ.Dsa.C Math.Dsa

def move (s : Nat × List Nat) (b : Nat) : Nat × List Nat :=
  if s.1 < 256 ∧ b ≤ s.1 then (s.1 + 1, s.2.map (fun t => if t = b then s.1 else t) ++ [b]) else s

def walk (first : Nat) (l : List Nat) : Nat × List Nat := l.foldl move (first, [])
def seen (d : List UInt8) (b : Nat) : List Nat := (List.range' 8 (b - 8)).map fun j => (d.getD j 0).toNat

theorem walk_snoc (first l b) : walk first (l ++ [b]) = move (walk first l) b := by simp [walk]

theorem walk_full (p : List Nat) : ∀ z : List Nat, z.foldl move (256, p) = (256, p)
  | [] => rfl
  | _ :: z => by rw [List.foldl_cons, move, ite_eq_right (by simp)]; exact walk_full p z

/-- `T` gives the number of the term at a position, `A` the position of a term. -/
def Places (top : Nat) (ps : List Nat) (T A : List UInt8) : Prop :=
  T.length = 256 ∧ A.length = 64 ∧ (∀ k < ps.length, (A.getD k 0).toNat = ps.getD k 0 ∧ ps.getD k 0 < top ∧ (T.getD (ps.getD k 0) 0).toNat = k) ∧
    ∀ x < 256, (T.getD x 0).toNat = 63 ∨ (T.getD x 0).toNat < ps.length ∧ ps.getD (T.getD x 0).toNat 0 = x

theorem getD_set (l : List UInt8) (i j : Nat) (x : UInt8) (h : i < l.length) : (l.set i x).getD j 0 = if i = j then x else l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, h, ite_true]; split <;> rfl

theorem Places.step {top ps T A j} (h : Places top ps T A) (ht : top < 256) (hj : j ≤ top) (hn : ps.length < 63) :
    Places (top + 1) (ps.map (fun t => if t = j then top else t) ++ [j]) ((T.set top (T.getD j 0)).set j (.ofNat ps.length))
      ((A.set (T.getD j 0).toNat (.ofNat top)).set ps.length (.ofNat j)) := by
  obtain ⟨lT, lA, h1, h2⟩ := h
  have get (k) : (ps.map (fun t => if t = j then top else t) ++ [j]).getD k 0 =
      if k < ps.length then (if ps.getD k 0 = j then top else ps.getD k 0) else if k = ps.length then j else 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map, List.getElem?_map]
    split
    · rename_i c; simp [List.getElem?_eq_getElem c]
    · split
      · rename_i c; simp [c]
      · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  have mv := h2 j (by omega)
  have tp : (T.getD top 0).toNat = 63 := (h2 top ht).resolve_right fun c => by have := (h1 _ c.1).2.1; omega
  have o1 : (UInt8.ofNat top).toNat = top := by simp; omega
  have o2 : (UInt8.ofNat j).toNat = j := by simp; omega
  have o3 : (UInt8.ofNat ps.length).toNat = ps.length := by simp; omega
  refine ⟨by simp [lT], by simp [lA], fun k hk => ?_, fun x hx => ?_⟩
  · rw [get, getD_set _ _ _ _ (by simp; omega), getD_set _ _ _ _ (by omega), getD_set _ _ _ _ (by simp; omega), getD_set _ _ _ _ (by omega)]
    simp only [List.length_append, List.length_map, List.length_singleton] at hk
    by_cases c : k < ps.length
    · obtain ⟨a1, a2, a3⟩ := h1 k c
      rw [ite_eq_left c, ite_eq_right (by omega)]
      by_cases e : ps.getD k 0 = j
      · subst e; rw [ite_eq_left rfl, ite_eq_left a3, ite_eq_right (by omega), ite_eq_left rfl]; omega
      · rw [ite_eq_right e, ite_eq_right (fun q => by rcases mv with m | m <;> [omega; exact e (q ▸ m.2)]), ite_eq_right (Ne.symm e), ite_eq_right (by omega)]; omega
    · rw [ite_eq_right c, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left rfl]; omega
  · rw [getD_set _ _ _ _ (by simp; omega), getD_set _ _ _ _ (by omega)]
    simp only [List.length_append, List.length_map, List.length_singleton, get]
    by_cases e : j = x
    · rw [ite_eq_left e, o3, ite_eq_right (by omega), ite_eq_left rfl]; omega
    · rw [ite_eq_right e]
      by_cases q : top = x
      · rw [ite_eq_left q]; rcases mv with m | m
        · exact .inl m
        · rw [ite_eq_left m.1, ite_eq_left m.2]; omega
      · rw [ite_eq_right q]; rcases h2 x hx with m | m
        · exact .inl m
        · rw [ite_eq_left m.1, m.2, ite_eq_right (Ne.symm e)]; omega

theorem ball_call {m : Mem} {p r : Ptr} {len τ : Nat} {d : List UInt8} (hτ : 0 < τ ∧ τ ≤ 60) (hlen : 8 ≤ len ∧ len ≤ 272)
    (hp : m.room p 128 2 = true) (hd : m.Holds r d) (hl : d.length = len) (ha : p.apart 128 r len = true) :
    Call own nowhere "fastpq_dsa_challenge_portable" [.ptr p, .ptr r, .int len, .int τ] m fun v m' => ∃ c x, Grown (bytes (.replicate 128 0)) c ∧ v = .int x ∧
      m' = m.write p c ∧ let w := walk (256 - τ) (seen d len)
      if w.1 = 256 then x = 1 ∧ Has 2 c ((List.range τ).map fun k => 256 + 256 * (unle d % 256 ^ 8 / 2 ^ k % 2) - w.2.getD k 0) ∧ w.2.length = τ ∧
        ∀ k < τ, w.2.getD k 0 < 256 else x = 0 := by
  have ha := Ly.apart_iff.1 ha
  have hP := Program.Extends.refl own
  edge_enter hP
  edge
  edge_loop (fun a : Nat × List Nat × List UInt8 => [(8, .int a.2.1.length), (10, .int a.1)])
    (fun a : Nat × List Nat × List UInt8 => (((m.write p (bytes (.replicate 128 0))).push ⟨(bytes a.2.2).toArray, true, 1, none, 0⟩).push
      ⟨(List.replicate 256 Cell.unset).toArray, true, 1, none, 0⟩).push ⟨(bytes (.replicate 64 0)).toArray, true, 1, none, 0⟩)
    (fun a => 8 ≤ a.1 ∧ a.1 ≤ len ∧ a.2.1.length ≤ τ ∧ a.2.2.length = 64 ∧ (∀ k < a.2.1.length, (a.2.2.getD k 0).toNat = a.2.1.getD k 0 ∧ a.2.1.getD k 0 ≤ 256 - τ + k) ∧
      walk (256 - τ) (seen d a.1) = walk (256 - τ) a.2.1 ∧ (walk (256 - τ) a.2.1).1 = 256 - τ + a.2.1.length)
    (fun a => len - a.1)
  · edge_again ((8 : Nat), ([] : List Nat), List.replicate 64 (0 : UInt8))
    all_goals first | rfl | simp
  edge_turn ⟨b, tk, A⟩ ⟨h8, hb, hn, lA, hA, hw, h1⟩
  edge
  edge_split c
  · have x := (d.getD b 0).toNat_lt
    edge
    have sn : seen d (b + 1) = seen d b ++ [(d.getD b 0).toNat] := by
      rw [seen, show b + 1 - 8 = b - 8 + 1 by omega, List.range'_concat, List.map_append, show 8 + 1 * (b - 8) = b by omega]; rfl
    have st (k) := getD_set A tk.length k (d.getD b 0) (by omega)
    by_cases e : (d.getD b 0).toNat ≤ 256 - τ + tk.length
    · have mv : walk (256 - τ) (tk ++ [(d.getD b 0).toNat]) = move (walk (256 - τ) tk) (d.getD b 0).toNat := walk_snoc ..
      edge_again (b + 1, tk ++ [(d.getD b 0).toNat], A.set tk.length (d.getD b 0))
      all_goals first
        | omega | (rw [decide_eq_true e, List.length_append]; rfl) | (simp; omega) | (rw [sn, walk_snoc, hw, mv]) | exact splice_one (by omega)
        | (rw [mv, move, ite_eq_left (by omega), h1]; simp; omega)
        | (intro k hk; rw [st]; simp only [List.length_append, List.length_singleton] at hk
           by_cases q : tk.length = k
           · subst q; rw [ite_eq_left rfl, List.getD_eq_getElem?_getD (l := tk ++ _), List.getElem?_concat_length]; exact ⟨rfl, e⟩
           · have := hA k (by omega); rw [ite_eq_right q]
             simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < tk.length by omega)] using this)
    · edge_again (b + 1, tk, A.set tk.length (d.getD b 0))
      all_goals first
        | omega | (rw [decide_eq_false e]; rfl) | (simp; omega) | (rw [sn, walk_snoc, hw, move, ite_eq_right (by omega)]) | exact splice_one (by omega) | exact h1
        | (intro k hk; rw [st, ite_eq_right (by omega)]; exact hA k hk)
  have done : walk (256 - τ) (seen d len) = walk (256 - τ) tk := by
    by_cases e : b = len
    · rw [← e, hw]
    · have : seen d len = seen d b ++ (List.range' b (len - b)).map fun j => (d.getD j 0).toNat := by
        rw [seen, seen, ← List.map_append, show len - 8 = b - 8 + (len - b) by omega, ← List.range'_append_1, show 8 + (b - 8) = b by omega]
      rw [this, walk, List.foldl_append, ← walk, hw, show walk (256 - τ) tk = (256, (walk (256 - τ) tk).2) from Prod.ext (by omega) rfl, walk_full]
  rw [done]
  edge
  edge_split c2
  · edge
    exact ⟨_, 0, Grown.refl _, rfl, rfl, by rw [ite_eq_right (by omega)]⟩
  edge
  edge_loop (fun a : Nat × List UInt8 × List UInt8 => [(8, .int a.1)])
    (fun a : Nat × List UInt8 × List UInt8 => (((m.write p (bytes (.replicate 128 0))).push ⟨(bytes A).toArray, true, 1, none, 0⟩).push
      ⟨(bytes a.2.1).toArray, true, 1, none, 0⟩).push ⟨(bytes a.2.2).toArray, true, 1, none, 0⟩)
    (fun a => a.1 ≤ τ ∧ (walk (256 - τ) (tk.take a.1)).1 = 256 - τ + a.1 ∧ (walk (256 - τ) (tk.take a.1)).2.length = a.1 ∧
      Places (256 - τ + a.1) (walk (256 - τ) (tk.take a.1)).2 a.2.1 a.2.2)
    (fun a => τ - a.1)
  · edge_again ((0 : Nat), List.replicate 256 (63 : UInt8), List.replicate 64 (0 : UInt8))
    all_goals first
      | rfl | exact ⟨List.length_replicate .., List.length_replicate .., fun _ h => absurd h (Nat.not_lt_zero _), fun x hx => .inl (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hx]; rfl)⟩
  edge_turn ⟨n, T, L⟩ ⟨hn2, w1, w2, pl⟩
  have lT := pl.1
  have lL := pl.2.1
  edge
  edge_split c3
  · have a1 := hA n (by omega)
    have mv := pl.2.2.2 (A.getD n 0).toNat (by omega)
    have nx : walk (256 - τ) (tk.take (n + 1)) = (256 - τ + n + 1, (walk (256 - τ) (tk.take n)).2.map (fun t => if t = (A.getD n 0).toNat then 256 - τ + n else t) ++ [(A.getD n 0).toNat]) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, walk_snoc, move, w1,
        show tk[n]'(by omega) = (A.getD n 0).toNat by rw [a1.1]; simp [List.getElem?_eq_getElem (show n < tk.length by omega)], ite_eq_left (by omega)]
    have st := pl.step (j := (A.getD n 0).toNat) (by omega) (by omega) (by omega)
    rw [w2] at st mv
    edge
    edge_again (n + 1, (T.set (256 - τ + n) (T.getD (A.getD n 0).toNat 0)).set (A.getD n 0).toNat (.ofNat n),
      (L.set (T.getD (A.getD n 0).toNat 0).toNat (.ofNat (256 - τ + n))).set n (.ofNat (A.getD n 0).toNat))
    all_goals first
      | omega | (rw [nx]; done) | (rw [nx]; exact st) | (rw [nx]; simp [w2]; done) | (rw [nx]; dsimp only; omega)
      | (rw [splice_one (c := T) (by omega), splice_one (by rw [List.length_set]; omega)]) | (rw [splice_one (c := L) (by omega), splice_one (by rw [List.length_set]; omega)])
  obtain rfl : n = τ := by omega
  rw [List.take_of_length_le (by omega)] at w1 w2 pl
  generalize walk (256 - n) tk = w at *
  edge
  edge_loop (fun t : Nat => [(7, .int (unle d % 256 ^ t)), (15, .int t)]) _ (fun t => t ≤ 8) (fun t => 8 - t)
  · edge_again 0
    all_goals simp [Nat.mod_one]
  edge_turn t ht
  edge
  edge_split c4
  · have x := (d.getD t 0).toNat_lt
    have lt : unle d % 256 ^ t < 2 ^ (8 * t) := by rw [Nat.pow_mul]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    have sh : (d.getD t 0).toNat <<< (8 * t) < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]
      calc _ < 2 ^ 8 * 2 ^ (8 * t) := Nat.mul_lt_mul_of_pos_right x (Nat.two_pow_pos _)
        _ ≤ 2 ^ 64 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    edge
    edge_again (t + 1)
    all_goals first | omega | (rw [or_shift lt, Nat.pow_succ, Nat.mod_mul, unle_byte, Nat.pow_mul])
  obtain rfl : t = 8 := by omega
  generalize hs : unle d % 256 ^ 8 = sg
  have sl : sg < 2 ^ 64 := hs ▸ Nat.mod_lt _ (by decide)
  edge
  edge_loop (fun a : Nat × List Cell => [(7, .int (sg / 2 ^ a.1)), (8, .int a.1)])
    (fun a : Nat × List Cell => (((m.write p a.2).push ⟨(bytes A).toArray, true, 1, none, 0⟩).push
      ⟨(bytes T).toArray, true, 1, none, 0⟩).push ⟨(bytes L).toArray, true, 1, none, 0⟩)
    (fun a => a.1 ≤ n ∧ Grown (bytes (.replicate 128 0)) a.2 ∧ Has 2 a.2 ((List.range a.1).map fun k => 256 + 256 * (sg / 2 ^ k % 2) - w.2.getD k 0))
    (fun a => n - a.1)
  · edge_again ((0 : Nat), bytes (List.replicate 128 0))
    all_goals first | exact Grown.refl _ | exact fun _ h => absurd h (Nat.not_lt_zero _) | simp
  edge_turn ⟨k, u⟩ ⟨hk, gr, has⟩
  have lc : u.length = 128 := by simpa using gr.1
  edge
  edge_split c5
  · have a1 := pl.2.2.1 k (by omega)
    have dv : sg / 2 ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) sl
    have pu := has.push (x := 256 + 256 * (sg / 2 ^ k % 2) - w.2.getD k 0) (by simp; omega) true
    simp only [List.length_map, List.length_range, ite_true] at pu
    edge [a1.1, Nat.and_one_is_mod]
    edge_again (k + 1, splice u (2 * k) (bytes (le 2 (256 + 256 * (sg / 2 ^ k % 2) - w.2.getD k 0))))
    all_goals first
      | omega | exact gr.splice (by simp; omega) | (rw [List.range_succ, List.map_append]; exact pu)
      | (rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add])
  · edge
    obtain rfl : k = n := by omega
    exact ⟨u, 1, gr, rfl, rfl, by rw [ite_eq_left (by omega)]; exact ⟨rfl, has, w2, fun j hj => by have := pl.2.2.1 j (by omega); omega⟩⟩

theorem walk_raw (τ : Nat) (i : Bytes) (h : 8 ≤ i.length) : ballWalk τ i = walk (256 - τ) (seen (raw i) i.length) := by
  have : seen (raw i) i.length = (i.drop 8).map (·.toNat) := List.ext_getElem (by simp [seen]) fun j h1 h2 => by
    simp only [seen, List.getElem_map, List.getElem_range', raw_getD, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h2; omega)]; simp
  rw [this, walk, List.foldl_map]; rfl

theorem dsa_challenge {P X Λ} (hP : Program.Extends P own) {T s len τ} (hτ : 0 < τ ∧ τ ≤ 60) (hlen : 8 ≤ len ∧ len ≤ 272) :
    Serves P X Λ "fastpq_dsa_challenge_portable" (Dsa.challenge T s len τ) ∧ Steady P X Λ "fastpq_dsa_challenge_portable" (Dsa.challenge T s len τ) :=
  steadyIn (cs := [len, τ]) (status := true) (by decide) hP rfl rfl (fun _ => rfl) fun m p r i hp _ hd hl ha _ => by
    obtain ⟨_, _, run, c, x, gr, rfl, rfl, h⟩ := ball_call hτ hlen hp hd (by simp [hl]) ha
    have lc : c.length = 128 := by simpa using gr.1
    obtain ⟨o, eo⟩ := gr.set (K := 128) (a := .replicate 128 0) (by omega) (by decide)
    have ec : c = bytes (raw o) := by rw [← cells_eq, ← eo, slice_all rfl lc.symm]
    rw [← hl, ← walk_raw τ i (by omega)] at h
    have hx : x < 2 ^ 64 := by dsimp only at h; split at h <;> omega
    refine ⟨o, x, by simpa [ec] using lc, hx, ec ▸ run, ?_⟩
    simp only [Dsa.challenge, challenge, List.getElem!_cons_zero, List.getElem!_cons_succ, ite_true, little_word hx] at h ⊢
    split at h <;> rename_i e
    · rw [ite_eq_left e]
      refine ⟨h.1, List.ext_getElem (by simp [Dsa.offsetsOf, h.2.2.1]) fun j h1 h2 => ?_⟩
      have jt : j < τ := by simpa [Dsa.offsetsOf] using h1
      have := h.2.1.digit eo (by omega) (j := j) (by simpa using jt) (by omega)
      have lt := h.2.2.2 j jt
      simp only [List.getElem_map, List.getElem_range] at this
      rw [Nat.mod_eq_of_lt (by omega), ← unle_take, show (raw i).take 8 = raw (i.take 8) by simp [raw, List.map_take], unle_raw,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
      simp only [Dsa.offsetsOf, List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add, ← this]
      rw [Dsa.field, Lanes.bits, digit, Nat.shiftRight_eq_div_pow]; rfl
    · rw [ite_eq_right e]; exact h

end PQ.Port.Hand
