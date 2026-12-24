import Refine.Seed.Statement.Keys
import Refine.Seed.Proof.Arith
import Rust.Std.Spec

/-! # The Varve keys' secret, matrix seed, packing and test of range -/

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve_keys Refine.Seed Rust Result ControlFlow


namespace VarveKeys

/-! ## The test of range -/

theorem getElem!_of_lt {α : Type} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) : l[i]! = l[i] := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem set_ne! {α : Type} [Inhabited α] (l : List α) {i j : ℕ} (x : α) (h : i ≠ j) : (l.set i x)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]

theorem set_self! {α : Type} [Inhabited α] (l : List α) {i : ℕ} (x : α) (h : i < l.length) : (l.set i x)[i]! = x := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]

@[step] theorem short_spec (v : Slice U16) :
    secret.short v ⦃ b => (b = true ↔ ∀ x ∈ v.val, (fv x + 2).val ≤ 4) ⦄ := by
  unfold secret.short secret.short_loop
  apply spec_mono (all_loop _ (fun j => (fv v.val[j]! + 2).val ≤ 4) _ _ _ (by simp) ?_ ?_)
  · intro b hb
    rw [hb]
    constructor
    · rintro ⟨-, h⟩ x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := h j (Nat.zero_le _) (by simpa using hj)
      rwa [getElem!_of_lt _ _ hj] at this
    · intro h
      refine ⟨rfl, fun j _ hj => ?_⟩
      have hj' : j < v.val.length := by simpa using hj
      rw [getElem!_of_lt _ _ hj']
      exact h _ (List.getElem_mem hj')
  · rintro i it it' x - hi e
    have hi' : i.val < v.val.length := by simpa using hi
    unfold secret.short_loop.body
    simp only [e, bind_tc_ok]
    by_cases hx : x = true
    · simp only [hx, if_true]
      step as ⟨y, hy⟩
      step as ⟨z, hz1, hz2⟩
      refine ⟨_, rfl, ?_⟩
      have e1 : z.val = (fv v.val[i.val]! + 2).val := by
        have h2 : fv z = fv v.val[i.val]! + 2 := by
          rw [hz2, hy, getElem!_of_lt _ _ hi']; simp [fv]
        rw [← h2]; simp [fv, ZMod.val_natCast, Nat.mod_eq_of_lt hz1]
      rw [decide_eq_true_iff, ← e1]
      constructor <;> intro h <;> scalar_tac
    · simp only [hx, Bool.false_eq_true, if_false]
      exact ⟨_, rfl, by simp⟩
  · rintro it it' x e
    unfold secret.short_loop.body
    simp only [e, bind_tc_ok]
    simp

/-! ## The matrix seed -/

theorem P_val : varve.field.P.val = 3329 := by simp [varve.field.P]

theorem number_take_succ (l : List U8) (b : ℕ) (h : b < l.length) :
    Rust.number (Rust.bytes (l.take (b + 1))) = Rust.number (Rust.bytes (l.take b)) + 256 ^ b * l[b].val := by
  rw [List.take_succ_eq_append_getElem h]
  simp only [Rust.number, Rust.bytes, List.map_append, List.map_map, Nat.ofDigits_append, List.length_map,
    List.length_take, Nat.min_eq_left h.le]
  simp [Rust.byte]

theorem number_lt (l : List U8) : Rust.number (Rust.bytes l) < 256 ^ l.length := by
  simp only [Rust.number, Rust.bytes, List.map_map]
  have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := l.map (Fin.val ∘ Rust.byte)) (by norm_num)
    (by intro x hx; simp only [List.mem_map, Function.comp] at hx; obtain ⟨y, -, rfl⟩ := hx; exact (Rust.byte y).isLt)
  simpa using this

theorem times_p_plus_loop_spec (x : Array U8 32#usize) (d : U16) (c0 : U32) (hc : c0.val = d.val) :
    secret.times_p_plus_loop ⟨0#usize, 32#usize⟩ x c0 ⦃ y =>
      Rust.number (Rust.bytes y.val) = (Rust.number (Rust.bytes x.val) * 3329 + d.val) % 2 ^ 256 ⦄ := by
  unfold secret.times_p_plus_loop
  have hx : x.val.length = 32 := by simp
  have hd : d.val < 65536 := by scalar_tac
  refine index_loop _ (fun b (s : Array U8 32#usize × U32) => s.2.val < 65536 ∧
      (∀ j, b ≤ j → j < 32 → s.1.val[j]! = x.val[j]!) ∧
      Rust.number (Rust.bytes (s.1.val.take b)) + 2 ^ (8 * b) * s.2.val =
        Rust.number (Rust.bytes (x.val.take b)) * 3329 + d.val) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨by scalar_tac, fun _ _ _ => rfl, ?_⟩
    simp [Rust.number, Rust.bytes, hc]
  · rintro b it it' ⟨y, c⟩ hb e ⟨hc1, hsame, hn⟩
    dsimp only at hc1 hsame hn
    unfold secret.times_p_plus_loop.body
    simp only [e, bind_tc_ok]
    have hb' : b.val < 32 := by simpa using hb
    have hy : y.val.length = 32 := by simp
    have hyb : y.val[b.val]! = x.val[b.val]! := hsame _ le_rfl hb'
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have e1 : i1.val = y.val[b.val].val := by rw [hi1, hi]; scalar_tac
    have hbyte : i1.val < 256 := by rw [e1]; scalar_tac
    step as ⟨i2, hi2⟩
    · rw [P_val]; scalar_tac
    rw [P_val] at hi2
    step as ⟨sum, hsum⟩
    step as ⟨i3, hi3⟩
    step as ⟨a, ha⟩
    step as ⟨c1, hc1', _⟩
    refine ⟨(a, c1), rfl, ?_, ?_, ?_⟩
    · rw [hc1', Nat.shiftRight_eq_div_pow]; omega
    · intro j hj hj'
      rw [ha]
      simp only [Std.Array.set_val_eq]
      rw [set_ne! _ _ (by omega)]
      exact hsame j (by omega) hj'
    · have ea : a.val = y.val.set b.val i3 := by rw [ha]; simp
      have hxb : x.val[b.val]! = y.val[b.val] := by rw [← hyb, getElem!_of_lt _ _ (by omega)]
      rw [ea, number_take_succ _ _ (by simp; omega), number_take_succ _ _ (by omega),
        List.take_set_of_le (by omega), List.getElem_set_self]
      have e3 : i3.val = sum.val % 256 := by rw [hi3]; simp
      have ex : x.val[b.val] = y.val[b.val] := by rw [← getElem!_of_lt _ _ (by omega)]; exact hxb
      dsimp only
      rw [ex, e3, show 2 ^ (8 * (b.val + 1)) = 2 ^ (8 * b.val) * 256 by ring, hc1',
        Nat.shiftRight_eq_div_pow, show (256 : ℕ) ^ b.val = 2 ^ (8 * b.val) by rw [pow_mul]; norm_num]
      have hs : sum.val = y.val[b.val].val * 3329 + c.val := by rw [hsum, hi2, e1]
      have key : 2 ^ (8 * b.val) * (sum.val % 256) + 2 ^ (8 * b.val) * 256 * (sum.val / 2 ^ 8) =
          2 ^ (8 * b.val) * sum.val := by
        rw [show (2 : ℕ) ^ 8 = 256 by norm_num, mul_assoc, ← mul_add, Nat.mod_add_div]
      generalize 2 ^ (8 * b.val) = w at key hn ⊢
      rw [add_assoc, key, hs, add_mul]
      linarith [hn, mul_add w (y.val[b.val].val * 3329) c.val, mul_assoc w y.val[b.val].val 3329]
  · rintro it it' ⟨y, c⟩ e ⟨-, -, h⟩
    dsimp only at h
    unfold secret.times_p_plus_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    have hy : y.val.length = 32 := by simp
    have h32 : (32#usize : Usize).val = 32 := by simp
    rw [h32, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h
    have hl := number_lt y.val
    rw [hy] at hl
    have : (256 : ℕ) ^ 32 = 2 ^ (8 * 32) := by norm_num
    omega

@[step] theorem times_p_plus_spec (x : Array U8 32#usize) (d : U16) :
    secret.times_p_plus x d ⦃ y =>
      Rust.number (Rust.bytes y.val) = (Rust.number (Rust.bytes x.val) * 3329 + d.val) % 2 ^ 256 ⦄ := by
  unfold secret.times_p_plus
  step as ⟨c, hc⟩
  exact times_p_plus_loop_spec x d c (by rw [hc]; scalar_tac)

/-- Horner's rule from the top digit. -/
theorem horner (w : ℕ → ℕ) (n k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.range k, w (n - k + i) * 3329 ^ i) * 3329 + w (n - 1 - k) =
      ∑ i ∈ Finset.range (k + 1), w (n - (k + 1) + i) * 3329 ^ i := by
  rw [Finset.sum_range_succ', Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n - (k + 1) + (i + 1) = n - k + i by omega]; ring
  · rw [show n - (k + 1) + 0 = n - 1 - k by omega]; ring

@[step] theorem matrix_seed_spec (d : Slice U16) (hl : d.length = 44) (hd : Reduced d.val) :
    secret.matrix_seed d ⦃ r => Rust.number (Rust.bytes r.val) =
      (_root_.Seed.Keys.rho fun i => fv d.val[i.val]!).val ⦄ := by
  unfold secret.matrix_seed secret.matrix_seed_loop
  have hl' : d.val.length = 44 := hl
  refine index_loop _ (fun k (x : Array U8 32#usize) => Rust.number (Rust.bytes x.val) =
    (∑ i ∈ Finset.range k, d.val[44 - k + i]!.val * 3329 ^ i) % 2 ^ 256) _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [Rust.number, Rust.bytes, Rust.byte, Nat.ofDigits]
  · rintro k it it' x hk e h
    unfold secret.matrix_seed_loop.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < 44 := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨v, hv⟩
    step as ⟨y, hy⟩
    refine ⟨y, rfl, ?_⟩
    have e2 : i2.val = 44 - 1 - k.val := by scalar_tac
    have ev : v = d.val[44 - 1 - k.val]! := by rw [hv, getElem!_of_lt _ _ (by omega)]; simp only [e2]
    rw [hy, h, ← horner (fun j => d.val[j]!.val) 44 k.val hk', ev, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
  · rintro it it' x e h
    unfold secret.matrix_seed_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    have hn : (Slice.len d).val = 44 := by scalar_tac
    rw [h, hn, _root_.Seed.Keys.rho, Fin.val_ofNat, Finset.sum_range]
    refine congrArg (· % 2 ^ 256) (Finset.sum_congr rfl fun i _ => ?_)
    have hi : i.val < d.val.length := by omega
    have : d.val[i.val]!.val < 3329 := by rw [getElem!_of_lt _ _ hi]; exact hd _ (List.getElem_mem hi)
    simp only [Nat.sub_self, zero_add, fv, ZMod.val_natCast, Nat.mod_eq_of_lt this]

/-! ## The table of inverse roots -/

theorem fv_val {x : U16} (h : x.val < 3329) : (fv x).val = x.val := by
  rw [fv, ZMod.val_natCast, Nat.mod_eq_of_lt h]

theorem cast_val {y : ℕ} (h : y < 3329) : (y : F).val = y := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-- Two values in [1, 1664] with one square are equal. -/
theorem root_unique {r s : F} (hr : 1 ≤ r.val ∧ r.val ≤ 1664) (hs : 1 ≤ s.val ∧ s.val ≤ 1664) (h : r * r = s * s) :
    r = s := by
  rcases mul_self_eq_mul_self_iff.1 h with e | e
  · exact e
  · have : (r + s).val = r.val + s.val := ZMod.val_add_of_lt (by omega)
    rw [e, neg_add_cancel, ZMod.val_zero] at this
    rw [← e] at this
    omega

theorem root_sq {y : ℕ} (h1 : 1 ≤ y) (h2 : y ≤ 1664) : _root_.Seed.Keys.root ((y : F) * y) = y := by
  have hy : (y : F).val = y := cast_val (by omega)
  have := Classical.epsilon_spec (p := fun r : F => 1 ≤ r.val ∧ r.val ≤ 1664 ∧ r * r = (y : F) * y)
    ⟨y, by omega, by omega, rfl⟩
  exact root_unique ⟨this.1, this.2.1⟩ ⟨by omega, by omega⟩ this.2.2

theorem invRoot_sq {y : ℕ} (h1 : 1 ≤ y) (h2 : y ≤ 1664) : invRoot ((y : F) * y) = (y : F)⁻¹ := by
  unfold invRoot
  rw [if_pos ⟨y, h1, h2, rfl⟩, root_sq h1 h2]

theorem invRoot_none {g : F} (h : ¬ HasRoot g) : invRoot g = 0 := by
  unfold invRoot
  rw [if_neg h]

theorem cast_ne_zero {y : ℕ} (h1 : 1 ≤ y) (h2 : y ≤ 1664) : (y : F) ≠ 0 := fun h => by
  have hy : (y : F).val = y := cast_val (by omega)
  rw [h, ZMod.val_zero] at hy
  omega

theorem invRoot_ne_zero {g : F} : invRoot g ≠ 0 ↔ HasRoot g := by
  refine ⟨fun h => by_contra fun c => h (invRoot_none c), ?_⟩
  rintro ⟨y, h1, h2, rfl⟩
  rw [invRoot_sq h1 h2]
  exact inv_ne_zero (cast_ne_zero h1 h2)

theorem not_hasRoot_zero : ¬ HasRoot 0 := by
  rintro ⟨y, h1, h2, h⟩
  exact cast_ne_zero h1 h2 (mul_self_eq_zero.1 h)

theorem reduced_set {l : List U16} (h : Reduced l) (i : ℕ) {x : U16} (hx : x.val < 3329) : Reduced (l.set i x) :=
  fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h y) fun e => e ▸ hx

theorem reduced_zeros (n : ℕ) : Reduced (List.replicate n 0#u16) := fun y hy => by
  rw [List.eq_of_mem_replicate hy]; decide

theorem fv_zeros (n g : ℕ) : fv (List.replicate n 0#u16)[g]! = 0 := by
  by_cases h : g < n
  · rw [getElem!_of_lt _ _ (by simpa using h), List.getElem_replicate]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

@[step] theorem inverse_roots_spec :
    secret.inverse_roots ⦃ r => r.length = 3329 ∧ Reduced r.val ∧ ∀ g : Fin 3329, fv r.val[g]! = invRoot g ⦄ := by
  unfold secret.inverse_roots secret.inverse_roots_loop
  step as ⟨n, hn⟩
  have en : n.val = 3329 := by rw [hn, ← P_val]; scalar_tac
  step as ⟨z, hz⟩
  refine span_loop steps16 _ (fun k (o : alloc.vec.Vec U16) => k ≤ 1665 ∧ o.val.length = 3329 ∧ Reduced o.val ∧
    (∀ y : ℕ, 1 ≤ y → y < k → fv o.val[((y : F) * y).val]! = (y : F)⁻¹) ∧
    ∀ g < 3329, (∀ y : ℕ, 1 ≤ y → y < k → ((y : F) * y).val ≠ g) → fv o.val[g]! = 0) _ _ _ _ ?_ ?_ ?_
  · refine ⟨by decide, by rw [hz, List.length_replicate, en], hz ▸ reduced_zeros _, fun y h1 h2 => ?_,
      fun g _ _ => hz ▸ fv_zeros _ _⟩
    have : (1#u16 : U16).val = 1 := rfl
    omega
  · rintro y it it' o h1 h2 e ⟨-, hl, hr, hs, h0⟩
    unfold secret.inverse_roots_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨v, hv1, hv2⟩
    step as ⟨s, hs1, hs2⟩
    step as ⟨j, hj⟩
    step as ⟨old, back, ho, hb⟩
    have y1 : 1 ≤ y.val := h1
    have y2 : y.val ≤ 1664 := Nat.le_of_lt_succ h2
    have ej : j.val = ((y.val : F) * y.val).val := by
      have : j.val = s.val := by rw [hj]; scalar_tac
      rw [this, ← fv_val hs1, hs2]; rfl
    have eb : (back v).val = o.val.set j.val v := by rw [hb]; simp
    have jl : j.val < o.val.length := by rw [ej, hl]; exact ZMod.val_lt _
    refine .inl ⟨_, rfl, by omega, by rw [eb, List.length_set, hl], eb ▸ reduced_set hr _ hv1, fun w w1 w2 => ?_,
      fun g hg hw => ?_⟩
    · rw [eb]
      rcases Nat.lt_succ_iff_lt_or_eq.1 w2 with c | rfl
      · rw [set_ne! _ _ fun q => ?_, hs w w1 c]
        have q' : (y.val : F) * y.val = (w : F) * w := ZMod.val_injective _ (ej ▸ q)
        have := congrArg ZMod.val (root_unique (r := y.val) (s := w) (by rw [cast_val (by omega)]; omega)
          (by rw [cast_val (by omega)]; omega) q')
        rw [cast_val (by omega), cast_val (by omega)] at this
        omega
      · rw [← ej, set_self! _ _ jl, hv2]; rfl
    · rw [eb, set_ne! _ _ (ej ▸ hw y.val y1 (by omega))]
      exact h0 g hg fun w w1 w2 => hw w w1 (by omega)
  · rintro it it' o e ⟨-, hl, hr, hs, h0⟩
    unfold secret.inverse_roots_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, hl, hr, fun g => ?_⟩
    have m : max (1#u16 : U16).val (1665#u16 : U16).val = 1665 := rfl
    rw [m] at hs h0
    by_cases c : HasRoot g
    · obtain ⟨y, y1, y2, q⟩ := c
      have := hs y y1 (by omega)
      rw [← invRoot_sq y1 y2, q] at this
      exact this
    · rw [invRoot_none c]
      exact h0 g.val g.isLt fun y y1 y2 q => c ⟨y, y1, by omega, ZMod.val_injective _ q⟩

/-! ## Sums that grow by one term a turn -/

/-- Terms are dealt in turn to cells of m terms each. Turn k adds its term to cell ⌊k / m⌋. -/
theorem cell_succ {m : ℕ} (hm : 0 < m) (T : ℕ → F) (g k : ℕ) :
    (∑ e : Fin m, if m * g + e.val < k + 1 then T (m * g + e.val) else 0) =
      (∑ e : Fin m, if m * g + e.val < k then T (m * g + e.val) else 0) + if g = k / m then T k else 0 := by
  have place : ∀ e : Fin m, m * g + e.val = k ↔ g = k / m ∧ e.val = k % m := fun e => by
    have := Nat.div_mod_unique (a := k) (c := e.val) (d := g) hm
    constructor
    · intro q
      have := this.2 ⟨by omega, e.isLt⟩
      omega
    · rintro ⟨q1, q2⟩
      have := this.1 ⟨q1.symm, q2.symm⟩
      omega
  have last : (∑ e : Fin m, if m * g + e.val = k then T k else 0) = if g = k / m then T k else 0 := by
    split_ifs with c
    · rw [Finset.sum_eq_single (⟨k % m, Nat.mod_lt _ hm⟩ : Fin m), if_pos ((place _).2 ⟨c, rfl⟩)]
      · exact fun e _ ne => if_neg fun q => ne (Fin.ext ((place e).1 q).2)
      · exact fun q => absurd (Finset.mem_univ _) q
    · exact Finset.sum_eq_zero fun e _ => if_neg fun q => c ((place e).1 q).1
  rw [← last, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases lt_trichotomy (m * g + e.val) k with c | c | c
  · rw [if_pos (by omega), if_pos c, if_neg c.ne, add_zero]
  · rw [if_pos (by omega), if_neg (by omega), if_pos c, zero_add, c]
  · rw [if_neg (by omega), if_neg (by omega), if_neg c.ne', add_zero]

theorem fvs_getD (l : List U16) (i : ℕ) : (fvs l).getD i 0 = fv l[i]! := by
  by_cases h : i < l.length
  · rw [getElem!_of_lt _ _ h]; simp [fvs, h]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega), List.getD_eq_default _ _ (by simpa [fvs] using h)]
    rfl

/-! ## Packing -/

/-- The powers of five, as the code lists them. -/
abbrev fives : Array U16 5#usize := Array.make 5#usize [1#u16, 5#u16, 25#u16, 125#u16, 625#u16]

theorem fives_val (e : ℕ) (h : e < 5) : (fives.val[e]'(by simpa using h)).val = 5 ^ e := by
  interval_cases e <;> rfl

theorem pack_loop_spec (s : Slice U16) (hs : 1024 ≤ s.length) (z : alloc.vec.Vec U16)
    (hz : z.val = List.replicate 205 0#u16) (n : Usize) (hn : n.val = 1024) :
    secret.pack_loop ⟨0#usize, n⟩ s z fives ⦃ r => r.length = 205 ∧ Reduced r.val ∧
      ∀ g : Fin 205, fv r.val[g]! = _root_.Seed.Keys.pack (kvec (fvs s.val)) g ⦄ := by
  unfold secret.pack_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U16) => o.val.length = 205 ∧ Reduced o.val ∧ ∀ g < 205,
    fv o.val[g]! = ∑ e : Fin 5, if 5 * g + e.val < k then
      5 ^ ((5 * g + e.val) % 5) * (fv s.val[5 * g + e.val]! + 2) else 0)
    _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨by rw [hz, List.length_replicate], hz ▸ reduced_zeros _, fun g _ => by rw [hz, fv_zeros]; simp⟩
  · rintro i it it' o hi e ⟨hl, hr, h⟩
    unfold secret.pack_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨old, ho⟩
    step as ⟨i2, h2⟩
    step as ⟨p, hp⟩
    step as ⟨x, hx⟩
    step as ⟨y, _, hy⟩
    step as ⟨t, _, ht⟩
    step as ⟨w, hw1, hw⟩
    step as ⟨i8, h8⟩
    step as ⟨old', back, _, hb⟩
    have hi' : i.val < s.val.length := by scalar_tac
    have eb : (back w).val = o.val.set (i.val / 5) w := by rw [hb, ← h8]; simp
    refine ⟨_, rfl, by rw [eb, List.length_set, hl], eb ▸ reduced_set hr _ hw1, fun g hg => ?_⟩
    rw [cell_succ (by norm_num) (fun n => 5 ^ (n % 5) * (fv s.val[n]! + 2)), ← h g hg, eb]
    split_ifs with c
    · have ep : fv p = 5 ^ (i.val % 5) := by
        rw [fv, hp, fives_val _ (by omega), h2]; norm_cast
      have eo : old = o.val[g]! := by rw [ho, getElem!_of_lt _ _ (by omega)]; simp only [h1, c]
      rw [c, set_self! _ _ (by omega), hw, ht, hy, ep, hx, getElem!_of_lt _ _ hi', eo, c]
      rfl
    · rw [set_ne! _ _ (Ne.symm c), add_zero]
  · rintro it it' o e ⟨hl, hr, h⟩
    unfold secret.pack_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, hl, hr, fun g => ?_⟩
    refine (h g.val g.isLt).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [hn, show (5 * g.val + a.val) % 5 = a.val by omega]
    split_ifs with c
    · rw [kvec, fvs_getD, Fin.val_ofNat, Nat.div_add_mod]
    · rw [mul_zero]

theorem tail_val : varve.setup.TAIL.val = 205 := by simp [varve.setup.TAIL]

@[step] theorem pack5_spec (s : Slice U16) (hs : 1024 ≤ s.length) :
    secret.pack s ⦃ r => r.length = 205 ∧ Reduced r.val ∧
      ∀ g : Fin 205, fv r.val[g]! = _root_.Seed.Keys.pack (kvec (fvs s.val)) g ⦄ := by
  unfold secret.pack
  step as ⟨z, hz⟩
  exact pack_loop_spec s hs z (by rw [hz, tail_val]) _ (by simp [ring.VECTOR])

theorem unpack5_loop_spec (u : Slice U16) (hu : u.val.length = 205) (z : alloc.vec.Vec U16) (hz : z.val = [])
    (n : Usize) (hn : n.val = 1024) :
    secret.unpack_loop ⟨0#usize, n⟩ u z true fives ⦃ r => Reduced r.1.val ∧
      fvs r.1.val = (List.range 1024).map (fun c => ((u.val[c / 5]!.val / 5 ^ (c % 5) % 5 : ℕ) : F) - 2) ∧
      (r.2 = true ↔ ∀ c < 1024, u.val[c / 5]!.val < 3125) ⦄ := by
  unfold secret.unpack_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U16 × Bool) => Reduced r.1.val ∧
      fvs r.1.val = (List.range k).map (fun c => ((u.val[c / 5]!.val / 5 ^ (c % 5) % 5 : ℕ) : F) - 2) ∧
      (r.2 = true ↔ ∀ c < k, u.val[c / 5]!.val < 3125)) _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [hz, Reduced, fvs]
  · rintro i it it' ⟨o, b⟩ hi e ⟨hr, h, hb⟩
    dsimp only at hr h hb
    unfold secret.unpack_loop.body
    simp only [e, bind_tc_ok]
    have hl : o.val.length = i.val := by simpa [fvs] using congrArg List.length h
    have flag : (if b = true then (do
        let i1 ← i / 5#usize
        let i2 ← Slice.index_usize u i1
        ok (decide (i2 < 3125#u16))) else ok false : Result Bool) ⦃ c =>
          (c = true ↔ ∀ c < i.val + 1, u.val[c / 5]!.val < 3125) ⦄ := by
      rw [Nat.forall_lt_succ_right, ← hb]
      split
      · step as ⟨i1, h1⟩
        step as ⟨x, hx⟩
        rw [getElem!_of_lt _ _ (by scalar_tac)]
        simp only [← h1, ← hx, decide_eq_true_eq]
        scalar_tac
      · simp [*]
    apply spec_bind flag
    intro c hc
    step as ⟨i1, h1⟩
    step as ⟨x, hx⟩
    step as ⟨i3, h3⟩
    step as ⟨p, hp⟩
    have ep : p.val = 5 ^ (i.val % 5) := by rw [hp, fives_val _ (by omega), h3]
    step as ⟨q, hq⟩
    · have : 0 < 5 ^ (i.val % 5) := by positivity
      omega
    step as ⟨d, hd⟩
    step as ⟨w, hw1, hw⟩
    step as ⟨o1, ho⟩
    refine ⟨_, rfl, ?_, ?_, hc⟩
    · exact ho ▸ List.forall_mem_append.2 ⟨hr, List.forall_mem_singleton.2 hw1⟩
    · have ex : x = u.val[i.val / 5]! := by rw [hx, getElem!_of_lt _ _ (by scalar_tac)]; simp only [h1]
      dsimp only
      rw [ho, List.range_succ, List.map_append, ← h, fvs, List.map_append, List.map_singleton, List.map_singleton, hw,
        ← ex, ← ep, ← hq, ← hd]
      rfl
  · rintro it it' ⟨o, b⟩ e h
    unfold secret.unpack_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, hn ▸ h⟩

@[step] theorem unpack5_spec (u : Slice U16) :
    secret.unpack u ⦃ r => (∀ y ∈ r, Reduced y.val) ∧ r.map (fun v => fvs v.val) =
      if u.length = 205 ∧ (∀ g < 204, u.val[g]!.val < 3125) ∧ u.val[204]!.val < 625 then
        some (List.ofFn fun c : Fin 1024 => _root_.Seed.Keys.unpack (fun g => fv u.val[g.val]!)
          ⟨c.val / 256, by omega⟩ ⟨c.val % 256, by omega⟩)
      else none ⦄ := by
  unfold secret.unpack
  have hT := tail_val
  dsimp only
  split
  · have : ¬ u.length = 205 := by scalar_tac
    simp [this]
  · have hu : u.val.length = 205 := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    have ex : x = u.val[204]! := by
      rw [hx, getElem!_of_lt _ _ (by omega)]; simp only [show j.val = 204 by scalar_tac]
    split
    · have : ¬ u.val[204]!.val < 625 := by rw [← ex]; scalar_tac
      simp only [spec_ok, Option.map_none]
      exact ⟨nofun, (if_neg fun q => this q.2.2).symm⟩
    · have last : u.val[204]!.val < 625 := by rw [← ex]; scalar_tac
      apply spec_bind (unpack5_loop_spec u hu _ (by simp [alloc.vec.Vec.with_capacity]) _ (by simp [ring.VECTOR]))
      rintro ⟨o, b⟩ ⟨hr, h, hb⟩
      dsimp only at hr h hb ⊢
      by_cases cb : b = true
      · have all := hb.1 cb
        subst cb
        refine ⟨fun y hy => Option.some.inj hy ▸ hr, ?_⟩
        rw [if_pos ⟨hu, fun g hg => by simpa using all (5 * g) (by omega), last⟩, Option.map_some, h]
        refine congrArg some (List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn])
          fun c h1 h2 => ?_)
        have hc : c < 1024 := h1.trans_eq ((List.length_map _).trans List.length_range)
        rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, _root_.Seed.Keys.unpack]
        simp only [Nat.div_add_mod]
        rw [fv_val ((all c hc).trans (by norm_num))]
      · have no : ¬ ∀ c < 1024, u.val[c / 5]!.val < 3125 := fun q => cb (hb.2 q)
        obtain rfl := Bool.eq_false_iff.2 cb
        refine ⟨nofun, (if_neg fun q => no fun c hc => ?_).symm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (show c / 5 < 205 by omega) with l | l
        · exact q.2.1 _ l
        · rw [l]; omega

/-! ## The secret -/

open Classical in
/-- The places below k whose square has a root. -/
noncomputable def rooted (q : List F) (k : ℕ) : List ℕ :=
  (List.range k).filter fun i => q.getD i 0 ≠ 0 ∧ HasRoot (q.getD i 0)

/-- The term that the n-th such place adds. -/
noncomputable def term (a q : List F) (n : ℕ) : F :=
  a.getD ((rooted q 8224).getD n 0) 0 * invRoot (q.getD ((rooted q 8224).getD n 0) 0) * 2⁻¹

open Classical in
theorem secretWith_eq (a q : List F) : secretWith a q =
    if (∀ i < 8224, q.getD i 0 = 0 ∨ HasRoot (q.getD i 0)) ∧ 8192 ≤ (rooted q 8224).length then
      some (List.ofFn fun c : Fin 2048 => ∑ e : Fin 4, term a q (4 * c.val + e.val)) else none := by
  unfold secretWith term
  generalize (8224 : ℕ) = N
  unfold rooted
  dsimp only
  congr

theorem rooted_yes {q : List F} {k : ℕ} (h : HasRoot (q.getD k 0)) : rooted q (k + 1) = rooted q k ++ [k] := by
  have : q.getD k 0 ≠ 0 := fun e => not_hasRoot_zero (e ▸ h)
  rw [rooted, List.range_succ, List.filter_append, List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact ⟨this, h⟩)]
  rfl

theorem rooted_no {q : List F} {k : ℕ} (h : ¬ HasRoot (q.getD k 0)) : rooted q (k + 1) = rooted q k := by
  rw [rooted, List.range_succ, List.filter_append,
    List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact fun c => h c.2), List.filter_nil, List.append_nil]
  rfl

/-- A place with a root comes after the earlier ones in the whole list. -/
theorem rooted_at {q : List F} {k : ℕ} (hk : k < 8224) (h : HasRoot (q.getD k 0)) :
    (rooted q 8224).getD (rooted q k).length 0 = k := by
  obtain ⟨t, ht⟩ : rooted q (k + 1) <+: rooted q 8224 :=
    List.IsPrefix.filter _ (by
      have := List.take_prefix (k + 1) (List.range 8224)
      rwa [List.take_range, Nat.min_eq_left hk] at this)
  rw [← ht, rooted_yes h, List.append_assoc, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

theorem half : fv secret.HALF = 2⁻¹ := by
  have : fv secret.HALF = 1665 := by simp [secret.HALF, fv]
  rw [this]
  exact eq_inv_of_mul_eq_one_left (by decide)

theorem add_signs_loop_spec (a q t : Slice U16) (ha : 8224 ≤ a.length) (hq : 8224 ≤ q.length) (rq : Reduced q.val)
    (ht : t.length = 3329) (rt : Reduced t.val) (et : ∀ g : Fin 3329, fv t.val[g]! = invRoot g)
    (z : Slice U16) (hz : z.val = List.replicate 2048 0#u16) (n : Usize)
    (hn : n.val = 8224) :
    secret.add_signs_loop ⟨0#usize, n⟩ a q t z 0#usize true ⦃ r => r.1.val.length = 2048 ∧ Reduced r.1.val ∧
      r.2.1.val = min 8192 (rooted (fvs q.val) 8224).length ∧
      (r.2.2 = true ↔ ∀ i < 8224, (fvs q.val).getD i 0 = 0 ∨ HasRoot ((fvs q.val).getD i 0)) ∧
      ∀ c < 2048, fv r.1.val[c]! = ∑ e : Fin 4,
        if 4 * c + e.val < r.2.1.val then term (fvs a.val) (fvs q.val) (4 * c + e.val) else 0 ⦄ := by
  unfold secret.add_signs_loop
  refine index_loop _ (fun k (r : Slice U16 × Usize × Bool) =>
      r.1.val.length = 2048 ∧ Reduced r.1.val ∧ r.2.1.val = min 8192 (rooted (fvs q.val) k).length ∧
      (r.2.2 = true ↔ ∀ i < k, (fvs q.val).getD i 0 = 0 ∨ HasRoot ((fvs q.val).getD i 0)) ∧
      ∀ c < 2048, fv r.1.val[c]! = ∑ e : Fin 4,
        if 4 * c + e.val < r.2.1.val then term (fvs a.val) (fvs q.val) (4 * c + e.val) else 0)
    _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨by rw [hz, List.length_replicate], hz ▸ reduced_zeros _, rfl, by simp,
      fun c _ => by rw [hz, fv_zeros]; simp⟩
  · rintro i it it' ⟨o, u, b⟩ hi e ⟨hl, hr, hu, hb, h⟩
    dsimp only at hl hr hu hb h
    unfold secret.add_signs_loop.body
    simp only [e, bind_tc_ok]
    have iq : i.val < q.val.length := by scalar_tac
    have ia : i.val < a.val.length := (hn ▸ hi).trans_le ha
    have xq : q.val[i.val].val < 3329 := rq _ (List.getElem_mem iq)
    step as ⟨x, hx⟩
    step as ⟨j, hj⟩
    have ej : j.val = x.val := by rw [hj]; scalar_tac
    step as ⟨y, hy⟩
    have ex : (fvs q.val).getD i.val 0 = fv x := by rw [fvs_getD, getElem!_of_lt _ _ iq, hx]
    have jl : j.val < t.val.length := by scalar_tac
    have ey : fv y = invRoot (fv x) := by
      have e1 : fv x = (⟨x.val, hx ▸ xq⟩ : Fin 3329) := ZMod.val_injective _ (fv_val (hx ▸ xq))
      rw [e1, ← et, hy, ← getElem!_of_lt _ _ jl, ej]
      rfl
    have ry : y.val < 3329 := hy ▸ rt _ (List.getElem_mem jl)
    have nz : ∀ {w : U16}, w.val < 3329 → (fv w = 0 ↔ w = 0#u16) := fun {w} hw =>
      ⟨fun c => UScalar.eq_of_val_eq (by rw [← fv_val hw, c]; rfl), fun c => by rw [c]; rfl⟩
    have root : (y != 0#u16) = true ↔ HasRoot (fv x) := by
      rw [← invRoot_ne_zero, ← ey, Ne, nz ry]; simp
    have flag : (if b = true then (do
        let i3 ← Slice.index_usize q i
        let c ← if i3 = 0#u16 then ok true else ok (y != 0#u16)
        ok (it', c)) else ok (it', false) : Result (Span × Bool)) ⦃ r => r.1 = it' ∧
          (r.2 = true ↔ ∀ k < i.val + 1, (fvs q.val).getD k 0 = 0 ∨ HasRoot ((fvs q.val).getD k 0)) ⦄ := by
      rw [Nat.forall_lt_succ_right, ← hb, ex, nz (hx ▸ xq), ← root]
      split
      · step as ⟨x', hx'⟩
        rw [hx', ← hx]
        split <;> rename_i c0 <;> simp [c0, ‹b = true›]
      · simp [*]
    apply spec_bind flag
    rintro ⟨it2, b1⟩ ⟨rfl, hb1⟩
    dsimp only at hb1 ⊢
    by_cases c : (y != 0#u16) = true
    · have yes := rooted_yes (ex ▸ root.1 c)
      have len : (rooted (fvs q.val) (i.val + 1)).length = (rooted (fvs q.val) i.val).length + 1 := by
        rw [yes, List.length_append, List.length_singleton]
      have hV : ring.VECTOR.val = 1024 := by simp [ring.VECTOR]
      simp only [c, if_true]
      step as ⟨m, hm⟩
      split
      · have lt : u.val < 8192 := by scalar_tac
        step as ⟨i4, h4⟩
        step as ⟨old, ho⟩
        step as ⟨w, hw⟩
        step as ⟨i6, _, h6⟩
        step as ⟨i7, _, h7⟩
        step as ⟨i8, r8, h8⟩
        step as ⟨i9, h9⟩
        step as ⟨o1, ho1⟩
        step as ⟨u1, hu1⟩
        have eb : o1.val = o.val.set (u.val / 4) i8 := by rw [ho1, ← h9]; simp
        have eu : u.val = (rooted (fvs q.val) i.val).length := by omega
        refine ⟨_, rfl, by dsimp only; rw [eb, List.length_set, hl], eb ▸ reduced_set hr _ r8, by dsimp only; omega, hb1,
          fun g hg => ?_⟩
        dsimp only
        rw [hu1, cell_succ (by norm_num) (term (fvs a.val) (fvs q.val)), ← h g hg, eb]
        split_ifs with cg
        · have eo : old = o.val[g]! := by
            rw [ho, getElem!_of_lt _ _ (by omega)]; simp only [h4, cg]
          rw [cg, set_self! _ _ (by omega), h8, h7, h6, half, ey, eo, cg, term, eu,
            rooted_at (by omega) (ex ▸ root.1 c), ex, fvs_getD, getElem!_of_lt a.val _ ia, hw]
        · rw [set_ne! _ _ (Ne.symm cg), add_zero]
      · exact ⟨_, rfl, hl, hr, by dsimp only; scalar_tac, hb1, h⟩
    · simp only [c]
      exact ⟨_, rfl, hl, hr, by rw [rooted_no (ex ▸ mt root.2 c)]; exact hu, hb1, h⟩
  · rintro it it' ⟨o, u, b⟩ e h
    unfold secret.add_signs_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, hn ▸ h⟩

@[step] theorem squares_spec : secret.SQUARES ⦃ n => n.val = 8224 ⦄ := by
  unfold secret.SQUARES
  have hV : ring.VECTOR.val = 1024 := by simp [ring.VECTOR]
  step as ⟨m, hm⟩
  step as ⟨n, hn⟩
  omega

/-- The flag says whether there is a secret, and the slice then holds it. -/
@[step] theorem add_signs_spec (a q t : Slice U16) (ha : 8224 ≤ a.length) (hq : 8224 ≤ q.length) (rq : Reduced q.val)
    (ht : t.length = 3329) (rt : Reduced t.val) (et : ∀ g : Fin 3329, fv t.val[g]! = invRoot g)
    (z : Slice U16) (hz : z.val = List.replicate 2048 0#u16) :
    secret.add_signs a q t z ⦃ b o => Reduced o.val ∧
      (if b = true then some (fvs o.val) else none) = secretWith (fvs a.val) (fvs q.val) ⦄ := by
  unfold secret.add_signs
  have hV : ring.VECTOR.val = 1024 := by simp [ring.VECTOR]
  step as ⟨n, hn⟩
  apply spec_bind (add_signs_loop_spec a q t ha hq rq ht rt et z hz n hn)
  rintro ⟨o, u, b⟩ ⟨hl, hr, hu, hb, h⟩
  dsimp only at hl hr hu hb h ⊢
  rw [secretWith_eq]
  by_cases cb : b = true
  · subst cb
    show (do let k ← 8#usize * ring.VECTOR; ok (decide (u = k), o)) ⦃ _ ⦄
    step as ⟨k, hk⟩
    refine ⟨hr, ?_⟩
    by_cases cu : u = k
    · have full : u.val = 8192 := by rw [cu]; omega
      rw [if_pos (decide_eq_true cu), if_pos ⟨hb.1 rfl, by omega⟩]
      refine congrArg some (List.ext_getElem (by rw [List.length_ofFn, ← hl, fvs, List.length_map]) fun c h1 h2 => ?_)
      have hc : c < 2048 := h2.trans_eq List.length_ofFn
      rw [List.getElem_ofFn, ← List.getD_eq_getElem _ 0, fvs_getD, h c hc]
      exact Finset.sum_congr rfl fun e _ => if_pos (by omega)
    · have : u.val ≠ 8192 := fun e => cu (UScalar.eq_of_val_eq (by omega))
      rw [if_neg (by simpa using cu), if_neg fun w => by omega]
  · have no := mt hb.2 cb
    obtain rfl := Bool.eq_false_iff.2 cb
    exact ⟨hr, (if_neg fun w => no w.1).symm⟩

@[step] theorem secret_spec (a q t : Slice U16) (ha : 8224 ≤ a.length) (hq : 8224 ≤ q.length) (rq : Reduced q.val)
    (ht : t.length = 3329) (rt : Reduced t.val) (et : ∀ g : Fin 3329, fv t.val[g]! = invRoot g) :
    secret.secret a q t ⦃ r => (∀ y ∈ r, Reduced y.val.val) ∧
      r.map (fun v => fvs v.val.val) = secretWith (fvs a.val) (fvs q.val) ⦄ := by
  unfold secret.secret
  have hV : ring.VECTOR.val = 1024 := by simp [ring.VECTOR]
  step as ⟨m, hm⟩
  step as ⟨v, hv⟩
  step as ⟨z, hz⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok,
    Std.uncurry_apply_pair]
  apply spec_bind (add_signs_spec a q t ha hq rq ht rt et _ (by rw [hz]; exact hv.trans (by rw [hm, hV])))
  rintro ⟨b, o⟩ ⟨hr, h⟩
  cases b
  · exact ⟨nofun, h⟩
  · exact ⟨fun y hy => Option.some.inj hy ▸ hr, h⟩

/-! ## The model's secret -/

/-- The elements of a set of places, in order, are the places that pass its test. -/
theorem sort_filter {N : ℕ} (p : ℕ → Bool) (s : Finset (Fin N)) (hs : ∀ u, u ∈ s ↔ p u.val) :
    s.sort.map Fin.val = (List.range N).filter p := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (s.sortedLT_sort.pairwise.map _ fun _ _ h => h)
    (List.pairwise_lt_range.filter _) fun i => ?_
  simp only [List.mem_map, Finset.mem_sort, List.mem_filter, List.mem_range, hs]
  exact ⟨by rintro ⟨u, h, rfl⟩; exact ⟨u.isLt, h⟩, fun ⟨h1, h2⟩ => ⟨⟨i, h1⟩, h2, rfl⟩⟩

theorem emb_filter {N k : ℕ} {L : List ℕ} {s : Finset (Fin N)} (e : s.sort.map Fin.val = L) (h : k ≤ s.card)
    (n : Fin k) : (s.orderEmbOfCardLe h n).val = L.getD n.val 0 := by
  have : n.val < s.sort.length := by rw [Finset.length_sort]; omega
  rw [← e, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
  rfl

theorem hasRoot_sq {x : F} (h : x * x ≠ 0) : HasRoot (x * x) := by
  have h0 : x ≠ 0 := fun e => h (by rw [e, mul_zero])
  have h1 : x.val ≠ 0 := fun e => h0 ((ZMod.val_eq_zero x).1 e)
  have h2 : x.val < 3329 := ZMod.val_lt x
  by_cases c : x.val ≤ 1664
  · exact ⟨x.val, by omega, c, by rw [ZMod.natCast_zmod_val]⟩
  · have : (-x).val = 3329 - x.val := by rw [ZMod.neg_val, if_neg h0]
    exact ⟨(-x).val, by omega, by omega, by rw [ZMod.natCast_zmod_val, neg_mul_neg]⟩

theorem secretWith_squares (a : List F) : secretWith a (a.map fun x => x * x) =
    (_root_.Seed.Keys.secret fun u => a.getD u.val 0).map fun y => List.ofFn fun c : Fin 2048 =>
      y ⟨c.val / 1024, by omega⟩ ⟨c.val % 1024 / 256, by omega⟩ ⟨c.val % 256, by omega⟩ := by
  have sq : ∀ i, (a.map fun x => x * x).getD i 0 = a.getD i 0 * a.getD i 0 := fun i => by
    simpa using List.getD_map (f := fun x : F => x * x) (l := a) (n := i) (d := 0)
  rw [secretWith_eq, _root_.Seed.Keys.secret]
  generalize hs : @Finset.filter (Fin 8224) _ (_) Finset.univ = s
  have mem : ∀ u : Fin 8224, u ∈ s ↔ a.getD u.val 0 * a.getD u.val 0 ≠ 0 := fun u => by
    rw [← hs, Finset.mem_filter_univ]
  have e : s.sort.map Fin.val = rooted (a.map fun x => x * x) 8224 := sort_filter _ s fun u => by
    rw [mem, @decide_eq_true_eq _ (_), sq]
    exact ⟨fun h => ⟨h, hasRoot_sq h⟩, fun h => h.1⟩
  have card : (rooted (a.map fun x => x * x) 8224).length = s.card := by
    rw [← e, List.length_map, Finset.length_sort]
  by_cases h : 8192 ≤ s.card
  · rw [dif_pos h, if_pos ⟨fun i _ => by rw [sq]; exact (eq_or_ne _ _).imp_right hasRoot_sq, card ▸ h⟩,
      Option.map_some]
    refine congrArg some (congrArg List.ofFn (funext fun c => ?_))
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ne := (mem _).1 (s.orderEmbOfCardLe_mem h (_root_.Seed.Keys.slot ⟨c.val / 1024, by omega⟩
      ⟨c.val % 1024 / 256, by omega⟩ ⟨c.val % 256, by omega⟩ k))
    rw [emb_filter e h] at ne ⊢
    have place : (_root_.Seed.Keys.slot ⟨c.val / 1024, by omega⟩ ⟨c.val % 1024 / 256, by omega⟩
        ⟨c.val % 256, by omega⟩ k).val = 4 * c.val + k.val := by
      simp only [_root_.Seed.Keys.slot]; omega
    rw [place] at ne ⊢
    rw [term, sq, invRoot, if_pos (hasRoot_sq ne), div_eq_mul_inv, mul_comm]
  · rw [dif_neg h, if_neg fun w => h (card ▸ w.2), Option.map_none]

end VarveKeys

open VarveKeys

theorem secrets [varve_keys.Ext] : Secrets :=
  ⟨inverse_roots_spec, secret_spec, fun a _ => secretWith_squares a⟩

theorem packs [varve_keys.Ext] : Packs :=
  ⟨matrix_seed_spec, pack5_spec, unpack5_spec, short_spec⟩

end Refine.Seed.Proof
