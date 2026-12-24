import MoulinMajority.Counted.Proof.Coordinator.GateLongCell
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option exponentiation.threshold 600
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Shared.Games Shared.GamesMoulin MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {E : Library} {v w : Val} {c c' : Code} {a b m m' n k j : ℕ} {d y : Bytes}

theorem body_append (x y : Bytes) : Cost.body (x ++ y) = Cost.body x + Cost.body y * 2 ^ (8 * x.length) := by
  simp [Cost.body, Nat.ofDigits_append, pow8]; ring
theorem body_drop (y : Bytes) (n : ℕ) : Cost.body (y.drop n) = Cost.body y / 2 ^ (8 * n) := by
  rcases le_total y.length n with e | e
  · rw [List.drop_eq_nil_of_le e, Nat.div_eq_of_lt ((body_lt y).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; rfl
  · have := body_lt (y.take n)
    conv_rhs => rw [← List.take_append_drop n y, body_append]
    rw [List.length_take, min_eq_left e] at *
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]
theorem body_take (y : Bytes) (n : ℕ) : Cost.body (y.take n) = Cost.body y % 2 ^ (8 * n) := by
  rcases le_total y.length n with e | e
  · rw [List.take_of_length_le e, Nat.mod_eq_of_lt ((body_lt y).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
  · have := body_lt (y.take n)
    conv_rhs => rw [← List.take_append_drop n y, body_append]
    rw [List.length_take, min_eq_left e] at *
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt this]
theorem cellOf_body (y : Bytes) (k j : ℕ) : cellOf (Cost.body y) (8 * k) j = Cost.body ((y.drop (k * j)).take k) := by
  rw [body_take, body_drop, cellOf, mul_assoc]
def levels (d : Bytes) : ℕ := (d.length / 64).size
theorem levels_lt (d : Bytes) : d.length / 64 < 2 ^ levels d := Nat.lt_size_self _
theorem levels_le (d : Bytes) : 2 ^ levels d ≤ 2 * (d.length / 64) + 1 := by
  unfold levels; generalize d.length / 64 = n
  rcases Nat.eq_zero_or_pos n with rfl | e
  · simp
  · have := Nat.size_pos.2 e
    have := (Nat.lt_size (m := n.size - 1) (n := n)).1 (by omega)
    rw [show n.size = n.size - 1 + 1 by omega, pow_succ]; omega
theorem levels_small (h : sized a d w) (e : a < 2 ^ 258) : levels d ≤ 258 :=
  Nat.size_le.2 (by have := (sized_pack.1 h).2; omega)
theorem wd_short (e : a < 2 ^ 258) : wd a ≤ 259 := wd_eq a ▸ Nat.succ_le_succ (Nat.size_le.2 e)
theorem evLevels (h : sized a d w) (e : a < 2 ^ 258) : Ev E w (levels d) (sized 10)
    (ap .bits (ap .shr (ap .shr (Cost.span .id) (.num 3)) (.num 6)) (.num 0)) (a + 2000) := by
  have : Has _ d w := ⟨h⟩
  have := wd_short e
  have L : Ev E w d.length (sized (wd a)) _ _ := inferInstance
  exact ((L.shr (ev_num 6 4)).bits.as fun _ u => ⟨u.1, u.1 ▸ Nat.succ_le_succ (Nat.size_le.2
    ((levels_small h e).trans_lt (by norm_num)))⟩).le (by omega)
theorem cells_made : Made 300 fun g => ∀ E a (d : Bytes) w, a < 2 ^ 258 → sized a d w →
    Ev E w (cellOf (Cost.body d) 512) (table (sized 513)) g (2 ^ 22 + 6300 * a) := by
  apply Exists.intro; refine ⟨fun E a d w e h => ?_, ?_⟩
  · have := wd_short e; have := levels_le d; have := levels_lt d; have := (sized_pack.1 h).2
    refine (((ev_id h).body.two ((ev_num 512 11).two (evLevels h e))).comp (c' := split_made.code) (m' := 258 * (6240 * 2 ^ levels d) + 2 ^ 21)
      fun _ ⟨_, _, q, q1, _, _, q', q2, q3⟩ => ?_).le (by omega)
    subst q q'; rw [q1.1, q2.1, q3.1]
    exact split_made.spec E _ 512 (levels d) (by norm_num) (levels_small h e)
      ((body_lt d).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  · exact Sized.out.trans (by decide +kernel)

def chop (n : ℕ) (d : Bytes) : Bytes := encode (pieces (.replicate n 64) d)
theorem chop_succ (h : 64 ≤ d.length) : chop (n + 1) d = ([2, 2, 0] ++ d.take 64) ++ chop n (d.drop 64) := by
  rw [chop, List.replicate_succ, pieces, Byte.encode_cons, List.length_take, min_eq_left h]
  congr 2
theorem chop_cell : ∀ (n : ℕ) (d : Bytes), 64 * n ≤ d.length → (chop n d).length = 67 * n ∧
    ∀ j < n, ((chop n d).drop (67 * j)).take 67 = [2, 2, 0] ++ (d.drop (64 * j)).take 64
  | 0, _, _ => ⟨rfl, fun _ e => absurd e (Nat.not_lt_zero _)⟩
  | n + 1, d, h => by
    obtain ⟨h1, h2⟩ := chop_cell n (d.drop 64) (by simp; omega)
    have l : ([2, 2, 0] ++ d.take 64 : Bytes).length = 67 := by simp; omega
    rw [chop_succ (by omega)]
    refine ⟨by rw [List.length_append, l, h1]; omega, fun j e => ?_⟩
    cases j with
    | zero => simpa using List.take_left' l
    | succ j =>
      rw [show 67 * (j + 1) = 67 + 67 * j by omega, ← List.drop_drop, List.drop_left' l, h2 j (by omega), List.drop_drop,
        show 64 + 64 * j = 64 * (j + 1) by omega]
theorem chop_made : Made 1000 fun g => ∀ E a (d : Bytes) w, a < 2 ^ 258 → sized a d w →
    Ev E w (chop (d.length / 64) d) (sized (2 * a)) g (2 ^ 24 + 16800 * a) := by
  apply Exists.intro; refine ⟨fun E a d w e h => ?_, ?_⟩
  · have := wd_short e; have := levels_le d; have := levels_lt d; have := (sized_pack.1 h).2
    obtain ⟨l, cell⟩ := chop_cell (d.length / 64) d (by omega)
    have lt := body_lt (chop (d.length / 64) d)
    have : Has _ d w := ⟨h⟩
    have L : Ev E w d.length (sized (wd a)) _ _ := inferInstance
    have N := L.shr (ev_num 6 4)
    have F : Ev E w (cellOf (Cost.body (chop (d.length / 64) d)) 536) (table (sized (536 + 1))) _ _ :=
      (cells_made.spec E a d w e h).keep fun t ht => evFill (N := d.length / 64) (n := d.length / 64) (m := 4000)
        (N.inRound.as fun _ u => ⟨u.1, le_rfl⟩) (fun j g => by
          have T : Ev E (pair (pair w t) (num j)) _ _ (.comp .snd .fst) 3 := ⟨_, _, rfl, ht, le_rfl⟩
          have A := (evGet T (ev_snd (num_sized (x := j) (by omega)))).shl (ev_num 24 6) le_rfl
          have B := ev_num (E := E) (v := pair (pair w t) (num j)) 514 11
          refine ((inferInstance : Ev E _ (514 + cellOf (Cost.body d) 512 j * 2 ^ 24) _ _ _).as fun _ u => ?_).le (by omega)
          have : cellOf (Cost.body (chop (d.length / 64) d)) 536 j = 514 + cellOf (Cost.body d) 512 j * 2 ^ 24 := by
            rw [show 536 = 8 * 67 from rfl, show 512 = 8 * 64 from rfl, cellOf_body, cellOf_body, cell j g, body_append]; rfl
          rw [u.1, ← this]; exact cellOf_sized)
        fun j => cellOf_far (by rw [l] at lt; rwa [show 536 * (d.length / 64) = 8 * (67 * (d.length / 64)) by omega])
    have G := (F.two ((ev_num 536 11).two (evLevels h e))).comp (c' := glue_made.code) (m' := 258 * (10336 * 2 ^ levels d) + 2 ^ 21 + 6)
      (r' := sized (536 * 2 ^ levels d + 1)) (e' := Cost.body (chop (d.length / 64) d)) fun _ ⟨_, _, q, q1, _, _, q', q2, q3⟩ => by
        subst q q'; rw [q2.1, q3.1]
        exact glue_made.spec E _ 536 (levels d) _ (by norm_num) (levels_small h e)
          (lt.trans_le (Nat.pow_le_pow_right two_pos (by omega))) q1
    have O := ev_num (E := E) (v := w) 536 11
    have T := (ev_num 1 2).shl (d := 536 * (d.length / 64)) (inferInstance : Ev E w (d.length / 2 ^ 6 * 536) _ _ _) (by omega)
    have s := Nat.size_le.2 (show d.length / 64 < 2 ^ 258 by omega)
    have := Nat.mul_le_mul_left (d.length / 64) (show 4000 + 4 * (d.length / 64).size + 30 ≤ 2 ^ 13 by omega)
    have := Nat.mul_le_mul_right 11 (wd_short e)
    refine ((inferInstance : Ev E w (Cost.body (chop (d.length / 64) d) + 1 * 2 ^ (d.length / 2 ^ 6 * 536)) _ _ _).as fun _ u =>
      sized_pack.2 ⟨?_, by omega⟩).le (by omega)
    rw [u.1, pack_eq, l, one_mul, show d.length / 2 ^ 6 * 536 = 8 * (67 * (d.length / 64)) by omega]; rfl
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Gate
