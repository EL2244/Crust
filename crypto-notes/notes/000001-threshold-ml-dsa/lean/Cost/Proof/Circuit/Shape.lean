import Cost.Statement.Terms
/-! # Shapes hold what their rules say, and needs fix what they read -/
namespace Cost.Circuit
open Common Val
variable {t u x y b : Shape} {v v' w p q : Val} {m n k : ℕ}

namespace Shape
theorem value_eq : ∀ {t : Shape} {v w : Val}, t.value = some v → t.Holds w → w = v
  | known _, _, _, e, h => h.trans (Option.some.inj e) | table .., _, _, e, h => h.1.trans (Option.some.inj e)
theorem width_le : ∀ {t : Shape} {v : Val}, t.Holds v → v.nat.size ≤ t.width
  | known _, _, h => h ▸ le_rfl | table .., _, h => h.1 ▸ le_rfl
  | node .., .pair .., _ | cell .., .pair .., _ => Nat.zero_le _ | node .., .num _, h => h.elim | cell .., .num _, h => h
theorem bits_holds (h : n.size ≤ k) : (bits k).Holds (num n) := by
  cases k
  exacts [congrArg num (Nat.size_eq_zero.1 (Nat.le_zero.1 h)), h]
theorem both_holds (h : x.Holds p) (h' : y.Holds q) : (both x y).Holds (pair p q) := by
  unfold both; split
  exacts [congrArg₂ pair h h', ⟨h, h'⟩]
theorem sides : ∀ {t : Shape}, t.Holds (pair p q) → t.left.Holds p ∧ t.right.Holds q
  | known _, h => by cases h; exact ⟨rfl, rfl⟩ | table .., h => by cases h.1; exact ⟨rfl, rfl⟩
  | node .., h | cell .., h => h
theorem sides' (c : ∀ w x y, t ≠ cell w x y) (h : t.Holds v) : t.left.Holds v.fst ∧ t.right.Holds v.snd := by
  cases t with
  | known => cases h; exact ⟨rfl, rfl⟩
  | table => cases h.1; exact ⟨rfl, rfl⟩
  | node => cases v; exacts [h.elim, h]
  | cell => exact absurd rfl (c _ _ _)
theorem orNum_new (x : Shape) : (x.orNum m).Holds (num m) := by
  unfold orNum; split
  · split_ifs with e; exacts [e ▸ rfl, bits_holds (le_max_right ..)]
  · exact le_max_right ..
theorem orNum_old (h : x.Holds v) : (x.orNum m).Holds v := by
  unfold orNum; split
  · cases h; split_ifs; exacts [rfl, bits_holds (le_max_left ..)]
  · cases v; exacts [(width_le h).trans (le_max_left ..), sides h]
theorem around_pair (h : x.Holds p) (h' : y.Holds q) : (t.around x y).Holds (pair p q) := by
  unfold around; split
  exacts [both_holds h h', both_holds h h', ⟨h, h'⟩]
theorem around_num (h : t.Holds (num n)) : (t.around x y).Holds (num n) := by
  unfold around; split
  exacts [h.elim, (nomatch h), width_le h]
theorem orVal_holds : ∀ (v : Val) (b : Shape), (orVal v b).Holds v ∧ ∀ w, b.Holds w → (orVal v b).Holds w
  | .num n, b => by rw [orVal]; exact ⟨orNum_new b, fun _ => orNum_old⟩
  | .pair p q, b => by
    have step : (b.around (orVal p b.left) (orVal q b.right)).Holds (pair p q) ∧
        ∀ w, b.Holds w → (b.around (orVal p b.left) (orVal q b.right)).Holds w :=
      ⟨around_pair (orVal_holds p _).1 (orVal_holds q _).1, fun
        | .num _, h => around_num h
        | .pair .., h => around_pair ((orVal_holds p _).2 _ (sides h).1) ((orVal_holds q _).2 _ (sides h).2)⟩
    rcases b with (m | _) | _ | _ | _
    · exact ⟨orNum_old (x := known _) rfl, fun w h => by cases h; exact orNum_new (known _)⟩
    all_goals exact step
theorem join_holds : ∀ (x b : Shape), (∀ v, x.Holds v → (x.join b).Holds v) ∧ ∀ w, b.Holds w → (x.join b).Holds w
  | known v, b => by rw [join]; exact ⟨fun _ h => h ▸ (orVal_holds v b).1, (orVal_holds v b).2⟩
  | table v _, b => by rw [join]; exact ⟨fun _ h => h.1 ▸ (orVal_holds v b).1, (orVal_holds v b).2⟩
  | node x y, b => by
    have step : (∀ v, (node x y).Holds v → (b.around (x.join b.left) (y.join b.right)).Holds v) ∧
        ∀ w, b.Holds w → (b.around (x.join b.left) (y.join b.right)).Holds w :=
      ⟨fun | .num _, h => h.elim | .pair .., h => around_pair ((join_holds x _).1 _ h.1) ((join_holds y _).1 _ h.2), fun
        | .num _, h => around_num h
        | .pair .., h => around_pair ((join_holds x _).2 _ (sides h).1) ((join_holds y _).2 _ (sides h).2)⟩
    rcases b with (m | _) | _ | _ | _
    · exact ⟨fun _ => orNum_old (x := node x y), fun w h => by cases h; exact orNum_new (node x y)⟩
    all_goals exact step
  | cell k x y, b => by
    have step : (∀ v, (cell k x y).Holds v → (cell (max k b.width) (x.join b.left) (y.join b.right)).Holds v) ∧
        ∀ w, b.Holds w → (cell (max k b.width) (x.join b.left) (y.join b.right)).Holds w :=
      ⟨fun | .num _, h => le_max_of_le_left h | .pair .., h => ⟨(join_holds x _).1 _ h.1, (join_holds y _).1 _ h.2⟩, fun
        | .num _, h => le_max_of_le_right (width_le h)
        | .pair .., h => ⟨(join_holds x _).2 _ (sides h).1, (join_holds y _).2 _ (sides h).2⟩⟩
    rcases b with (m | _) | _ | _ | _
    · exact ⟨fun _ => orNum_old (x := cell k x y), fun w h => by cases h; exact orNum_new (cell k x y)⟩
    all_goals exact step
theorem part_holds (h : t.Holds v) : (t.part t.left).1.Holds v.fst ∧ (t.part t.right).1.Holds v.snd := by
  unfold part; split
  · cases v; exacts [⟨orNum_new _, orNum_new _⟩, ⟨orNum_old h.1, orNum_old h.2⟩]
  · rename_i c; exact sides' (fun _ _ _ e => c _ _ _ e) h
end Shape

namespace Need
variable {d e : Need}
theorem Same.refl : ∀ (d : Need) (v : Val), d.Same v v
  | none, _ => trivial | all, _ => rfl | part _ d e, _ => ⟨rfl, Same.refl d _, Same.refl e _⟩
theorem Same.of_eq (h : v = v') : d.Same v v' := h ▸ Same.refl d v
theorem mod_less {r r' : ℕ} (h : r % 2 ^ n = r' % 2 ^ n) (e : m ≤ n) : r % 2 ^ m = r' % 2 ^ m :=
  Nat.ModEq.of_dvd (pow_dvd_pow 2 e) h
theorem Same.union : ∀ {d e : Need} {v v' : Val}, (d.union e).Same v v' → d.Same v v' ∧ e.Same v v'
  | none, e, _, _, h => ⟨trivial, by cases e <;> exact h⟩
  | all, none, _, _, h | part .., none, _, _, h => ⟨h, trivial⟩
  | all, all, _, _, h | all, part .., _, _, h | part .., all, _, _, h => ⟨.of_eq h, .of_eq h⟩
  | part .., part .., _, _, h => ⟨⟨mod_less h.1 (le_max_left ..), h.2.1.union.1, h.2.2.union.1⟩,
      mod_less h.1 (le_max_right ..), h.2.1.union.2, h.2.2.union.2⟩
theorem Same.pair {p' q' : Val} (h : d.fst.Same p p') (h' : d.snd.Same q q') : d.Same (pair p q) (pair p' q') := by
  cases d
  exacts [trivial, congrArg₂ Val.pair h h', ⟨rfl, h, h'⟩]
theorem nat_mark (v : Val) : v.nat = mark v / 2 := by cases v <;> simp only [nat, mark]; omega
theorem Same.low (h : (low n).Same v v') : v.nat % 2 ^ (n - 1) = v'.nat % 2 ^ (n - 1) := by
  unfold Need.low at h
  split_ifs at h with c
  · rw [show n - 1 = 0 by omega, pow_zero, Nat.mod_one, Nat.mod_one]
  · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have := h.1
    rw [pow_succ'] at this
    rw [nat_mark, nat_mark, Nat.add_sub_cancel, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, this]
theorem eq_of_mod {r r' : ℕ} (h : r.size ≤ k) (h' : r'.size ≤ k) (e : r % 2 ^ k = r' % 2 ^ k) : r = r' := by
  rwa [Nat.mod_eq_of_lt (Nat.size_le.1 h), Nat.mod_eq_of_lt (Nat.size_le.1 h')] at e
theorem Same.whole (h : (Need.low (x.width + 1)).Same v v') (s : x.Holds v) (s' : x.Holds v') : v.nat = v'.nat :=
  eq_of_mod (Shape.width_le s) (Shape.width_le s') h.low
theorem Same.num {r r' : ℕ} (h : r.size ≤ k) (h' : r'.size ≤ k)
    (e : r % 2 ^ (d.cut (k + 1) - 1) = r' % 2 ^ (d.cut (k + 1) - 1)) : d.Same (num r) (num r') := by
  cases d with
  | none => trivial
  | all => exact congrArg Val.num (eq_of_mod h h' e)
  | part n d₁ d₂ =>
    by_cases c : k + 1 ≤ n
    · rw [cut, min_eq_right c] at e; exact .of_eq (congrArg Val.num (eq_of_mod h h' e))
    refine ⟨?_, .refl .., .refl ..⟩
    rw [cut, min_eq_left (by omega)] at e
    rcases n with _ | n
    · rw [pow_zero, Nat.mod_one, Nat.mod_one]
    · have : 2 * r ≡ 2 * r' [MOD 2 * 2 ^ n] := Nat.ModEq.mul_left' 2 e
      rw [pow_succ']; exact this.add_right 1
/-- A test reads the first wire and the whole number. -/
theorem Same.zero (h : (part (k + 1) none none).Same v v') (s : (Shape.cell k x y).Holds v) (s' : (Shape.cell k x y).Holds v') :
    v = Val.num 0 ↔ v' = Val.num 0 := by
  have lt {v : Val} (s : (Shape.cell k x y).Holds v) : mark v < 2 ^ (k + 1) := by
    cases v with
    | num n => have := Nat.size_le.1 (show n.size ≤ k from s); simp only [mark, pow_succ]; omega
    | pair => exact Nat.two_pow_pos _
  have e := h.1
  rw [Nat.mod_eq_of_lt (lt s), Nat.mod_eq_of_lt (lt s')] at e
  cases v <;> cases v' <;> simp only [mark, Val.num.injEq, reduceCtorEq] at e ⊢
  all_goals omega
theorem mark_nat {c : ℕ} (h : mark v % 2 ^ c = mark v' % 2 ^ c) : v.nat % 2 ^ (c - 1) = v'.nat % 2 ^ (c - 1) := by
  rcases c with _ | c
  · rw [Nat.zero_sub, pow_zero, Nat.mod_one, Nat.mod_one]
  · rw [pow_succ'] at h
    rw [nat_mark, nat_mark, Nat.add_sub_cancel, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]
/-- On values that a shape holds, a need says no more than its cut to the wires. -/
theorem Same.of_trim : ∀ {u : Shape} {d : Need} {v v' : Val}, u.Holds v → u.Holds v' → (u.trim d).Same v v' → d.Same v v'
  | _, none, _, _, _, _, _ => trivial
  | .known _, all, _, _, s, s', _ | .known _, part .., _, _, s, s', _ => .of_eq (s.trans s'.symm)
  | .table .., all, _, _, s, s', _ | .table .., part .., _, _, s, s', _ => .of_eq (s.1.trans s'.1.symm)
  | .node .., all, .pair .., .pair .., s, s', h | .node .., part .., .pair .., .pair .., s, s', h
  | .cell .., all, .pair .., .pair .., s, s', h | .cell .., part .., .pair .., .pair .., s, s', h =>
    .pair (of_trim s.1 s'.1 h.2.1) (of_trim s.2 s'.2 h.2.2)
  | .node .., all, .num _, _, s, _, _ | .node .., part .., .num _, _, s, _, _
  | .node .., all, .pair .., .num _, _, s, _ | .node .., part .., .pair .., .num _, _, s, _ => s.elim
  | .cell .., all, .num _, .num _, s, s', h | .cell .., part .., .num _, .num _, s, s', h =>
    .num s s' (mark_nat (mod_less h.1 (le_max_right ..)))
  | .cell .., all, .num _, .pair .., _, _, h | .cell .., part .., .num _, .pair .., _, _, h
  | .cell .., all, .pair .., .num _, _, _, h | .cell .., part .., .pair .., .num _, _, _, h => by
    have := mod_less h.1 (le_max_left ..)
    simp only [mark, pow_one] at this; omega
end Need
end Cost.Circuit
