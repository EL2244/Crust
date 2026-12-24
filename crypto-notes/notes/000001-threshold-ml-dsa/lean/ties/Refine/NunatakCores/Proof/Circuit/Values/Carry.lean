import Refine.NunatakCores.Proof.Circuit.Values.Add
/-! # Digits as functions, and the carry -/
noncomputable section
namespace Refine.NunatakCores.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
variable {C B P : Type}

/-- The number with the digits f 0, …, f (n - 1). -/
def dig (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.ofDigits 2 ((List.range n).map f)
theorem dig_zero (f : ℕ → ℕ) : dig f 0 = 0 := rfl
theorem dig_succ (f : ℕ → ℕ) (n : ℕ) : dig f (n + 1) = dig f n + 2 ^ n * f n := by
  simp [dig, List.range_succ, Nat.ofDigits_append]
theorem dig_add (f g : ℕ → ℕ) (n : ℕ) : dig (fun i => f i + g i) n = dig f n + dig g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dig_succ, ih]; ring
/-- Digit i of a list, or zero. -/
def bitAt (v : B → Bit) (l : List B) (i : ℕ) : Bit := l[i]?.elim 0 v
theorem numeral_take (v : B → Bit) (l : List B) {n : ℕ} (h : n ≤ l.length) : numeral v (l.take n) = dig (fun i => (bitAt v l i).val) n := by
  unfold numeral dig; congr 1
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  have : i < l.length := by simp at h2; omega
  simp [bitAt, this]
theorem numeral_dig (v : B → Bit) (l : List B) : numeral v l = dig (fun i => (bitAt v l i).val) l.length := by
  rw [← numeral_take v l le_rfl, List.take_length]
theorem dig_not (b : ℕ → Bit) (n : ℕ) : dig (fun i => (1 + b i).val) n + dig (fun i => (b i).val) n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : ∀ x : Bit, (1 + x).val + x.val = 1 := by decide
    have := this (b n)
    simp only [dig_succ]
    calc _ = (dig (fun i => (1 + b i).val) n + dig (fun i => (b i).val) n + 1) + 2 ^ n * ((1 + b n).val + (b n).val) := by ring
      _ = _ := by rw [ih, this]; ring

/-- The carry into place m. -/
def car (f g : ℕ → ℕ) (m : ℕ) : ℕ := (dig f m + dig g m) / 2 ^ m
theorem car_succ (f g : ℕ → ℕ) (m : ℕ) : car f g (m + 1) = (car f g m + f m + g m) / 2 := by
  unfold car
  rw [dig_succ, dig_succ, pow_succ, ← Nat.div_div_eq_div_mul,
    show dig f m + 2 ^ m * f m + (dig g m + 2 ^ m * g m) = dig f m + dig g m + 2 ^ m * (f m + g m) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_assoc]
theorem two_places (a b x y c : Bit) : ((a * b + a * y + (b + y) * x) * c + ((a * b + a * y) * x + b * y)).val =
    ((c.val + a.val + x.val) / 2 + b.val + y.val) / 2 := by revert a b x y c; decide
theorem one_place (a x c : Bit) : ((a + x) * c + a * x).val = (c.val + a.val + x.val) / 2 := by revert a x c; decide

variable {G : circuit.Gates C B P} {Good : C → Prop} {v : B → Bit} {u : P → Bit} (L : Lawful G Good v u)
include L

theorem group_ok {y pairs : List B} {j : List P} {i g p c c'}
    (hp : ∀ i a b x, y[2 * i]? = some a → y[2 * i + 1]? = some b → pairs[i]? = some x → v x = v a * v b)
    (e : Gate.group G y pairs j i c = ok ((g, p), c')) (h : Good c') :
    let f := car (fun i => (bitAt v y i).val) (fun i => (bitAt u j i).val)
    Good c ∧ 2 * i < y.length ∧ min (2 * i + 2) y.length ≤ j.length ∧ ∀ z : Bit, z.val = f (2 * i) → (v p * z + v g).val = f (min (2 * i + 2) y.length) := by
  unfold Gate.group at e
  obtain ⟨a, c1, e1, k0⟩ := run_bind_ok e
  obtain ⟨x, c2, e2, k1⟩ := run_bind_ok k0
  obtain ⟨ha, rfl⟩ := item_ok e1
  obtain ⟨hx, rfl⟩ := item_ok e2
  have la := (List.getElem?_eq_some_iff.1 ha).1
  have lx := (List.getElem?_eq_some_iff.1 hx).1
  dsimp only at k1
  split at k1
  · rename_i h2
    obtain ⟨b, c3, e3, k⟩ := run_bind_ok k1
    obtain ⟨w, c4, e4, k⟩ := run_bind_ok k
    obtain ⟨low, c5, e5, k⟩ := run_bind_ok k
    obtain ⟨high, c6, e6, k⟩ := run_bind_ok k
    obtain ⟨q, c7, e7, k⟩ := run_bind_ok k
    obtain ⟨t, c8, e8, k⟩ := run_bind_ok k
    obtain ⟨both, c9, e9, k⟩ := run_bind_ok k
    obtain ⟨flipped, c10, e10, k⟩ := run_bind_ok k
    obtain ⟨g', c11, e11, k⟩ := run_bind_ok k
    obtain ⟨other, c12, e12, k⟩ := run_bind_ok k
    obtain ⟨p', c13, e13, k⟩ := run_bind_ok k
    obtain ⟨k', rfl⟩ := pure_ok k
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj k'
    obtain ⟨g12, v13⟩ := L.xor _ _ _ _ _ e13 h
    obtain ⟨g11, v12⟩ := L.and _ _ _ _ _ e12 g12
    obtain ⟨g10, v11⟩ := L.xor _ _ _ _ _ e11 g11
    obtain ⟨g9, v10⟩ := L.flip _ _ _ _ _ e10 g10
    obtain ⟨g8, v9⟩ := L.and _ _ _ _ _ e9 g9
    obtain ⟨g7, v8⟩ := L.xor _ _ _ _ _ e8 g8
    obtain ⟨hq, rfl⟩ := item_ok e7
    obtain ⟨g5, v6⟩ := L.and _ _ _ _ _ e6 g7
    obtain ⟨g4, v5⟩ := L.and _ _ _ _ _ e5 g5
    obtain ⟨hw, rfl⟩ := item_ok e4
    obtain ⟨hb, rfl⟩ := item_ok e3
    have lw := (List.getElem?_eq_some_iff.1 hw).1
    refine ⟨g4, la, by omega, fun z hz => ?_⟩
    rw [min_eq_left (by omega), car_succ, car_succ, ← hz, v13, v12, v11, v10, v9, v8, v6, v5, hp i a b q ha hb hq, two_places]
    simp [bitAt, ha, hb, hx, hw]
  · rename_i h2
    obtain ⟨g', c3, e3, k⟩ := run_bind_ok k1
    obtain ⟨p', c4, e4, k⟩ := run_bind_ok k
    obtain ⟨k', rfl⟩ := pure_ok k
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj k'
    obtain ⟨g3, v4⟩ := L.flip _ _ _ _ _ e4 h
    obtain ⟨g2, v3⟩ := L.and _ _ _ _ _ e3 g3
    refine ⟨g2, la, by omega, fun z hz => ?_⟩
    rw [show min (2 * i + 2) y.length = 2 * i + 1 by omega, car_succ, ← hz, v4, v3, one_place]
    simp [bitAt, ha, hx]

theorem carry_ok {y pairs : List B} {j : List P} {out c c'}
    (hp : ∀ i a b x, y[2 * i]? = some a → y[2 * i + 1]? = some b → pairs[i]? = some x → v x = v a * v b)
    (e : Gate.carry G y pairs j c = ok (out, c')) (h : Good c') :
    Good c ∧ (v out).val = (numeral v y + numeral u (j.take y.length)) / 2 ^ y.length := by
  unfold Gate.carry at e
  obtain ⟨a, c1, e1, k⟩ := run_bind_ok e
  obtain ⟨ha, rfl⟩ := item_ok e1
  have la := (List.getElem?_eq_some_iff.1 ha).1
  have := foldlM_ok Good (fun (pre : List ℕ) (w : B) => pre.length = 0 ∨ min (2 * pre.length) y.length ≤ j.length ∧
    (v w).val = car (fun i => (bitAt v y i).val) (fun i => (bitAt u j i).val) (min (2 * pre.length) y.length)) _ ?_ k h
  · obtain ⟨g0, b⟩ := this
    rcases b (.inl rfl) with b' | ⟨b1, b2⟩
    · rw [List.length_range] at b'; omega
    · rw [List.length_range, min_eq_right (by omega)] at b1 b2
      exact ⟨g0, by rw [b2, numeral_dig v y, numeral_take u j b1]; rfl⟩
  · intro pre i post s c s' c' el e g
    obtain rfl : i = pre.length := by
      have := congrArg (·[pre.length]?) el
      simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at this
      obtain ⟨_, t⟩ := List.getElem?_eq_some_iff.1 this
      simpa using t.symm
    obtain ⟨⟨gi, pi⟩, c2, e2, k⟩ := run_bind_ok e
    dsimp only at k
    split at k
    · rename_i h0
      obtain ⟨rfl, rfl⟩ := pure_ok k
      obtain ⟨g0, b1, b2, b3⟩ := group_ok L hp e2 g
      refine ⟨g0, fun _ => .inr ?_⟩
      simp only [List.length_append, List.length_singleton, Nat.mul_add, mul_one]
      exact ⟨b2, by rw [← b3 0 (by rw [h0]; simp [car, dig_zero])]; simp⟩
    · rename_i h0
      obtain ⟨g1, d⟩ := keep_ok L k g
      obtain ⟨g0, b1, b2, b3⟩ := group_ok L hp e2 g1
      refine ⟨g0, fun hi => .inr ?_⟩
      obtain ⟨-, hi⟩ := hi.resolve_left h0
      simp only [List.length_append, List.length_singleton, Nat.mul_add, mul_one]
      exact ⟨b2, by rw [← b3 (v s) (by rw [hi, min_eq_left b1.le]), d (by simp)]; simp⟩

end Refine.NunatakCores.Proof.Values
