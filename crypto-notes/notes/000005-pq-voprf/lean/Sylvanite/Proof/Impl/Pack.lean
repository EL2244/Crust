import Sylvanite.Gen.Pack
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Impl.ZqDefs
/-! `pack`, `unpack` and the byte conversions compute their specifications. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl

/-- Machine integers as natural numbers. -/
abbrev nats {ty} (l : List (UScalar ty)) : List ℕ := l.map (·.val)

theorem Bd_iff {B : ℕ} {l : List U64} : Bd B l ↔ ∀ y ∈ nats l, y < B := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact h.get hi
  · intro h i hi
    rw [getElem!_pos l i hi]; exact h _ (List.mem_map_of_mem (List.getElem_mem hi))

theorem nats_lt (l : List U64) : ∀ y ∈ nats l, y < 2 ^ 64 := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  exact x.hBounds

namespace Pack

theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]

/-- Adding `x` at bit `nb` of a word: the word, and what spills over. -/
theorem spill {nb acc x : ℕ} (h : nb < 64) (ha : acc < 2 ^ nb) :
    acc + x * 2 ^ nb % 2 ^ 64 < 2 ^ 64 ∧
    acc + x * 2 ^ nb = (acc + x * 2 ^ nb % 2 ^ 64) + 2 ^ 64 * (x / 2 / 2 ^ (63 - nb)) := by
  have e : 2 ^ 64 = 2 ^ (64 - nb) * 2 ^ nb := by rw [← pow_add]; congr 1; omega
  have e2 : x / 2 / 2 ^ (63 - nb) = x / 2 ^ (64 - nb) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ']; congr 2; omega
  have h1 := Nat.div_add_mod x (2 ^ (64 - nb))
  have h2 := Nat.mod_lt x (show 0 < 2 ^ (64 - nb) by positivity)
  rw [e2, e, Nat.mul_mod_mul_right]
  generalize 2 ^ (64 - nb) = m at *
  generalize 2 ^ nb = s at *
  generalize x / m = a at *
  generalize x % m = b at *
  subst h1
  constructor
  · nlinarith
  · ring

@[step] theorem packed_words_spec (bits : U32) (n : Usize) (h : n.val * bits.val + 63 ≤ Usize.max) :
    pack.packed_words bits n ⦃ r => r.val = packedWords bits.val n.val ⦄ := by
  unfold pack.packed_words
  step as ⟨i, hi⟩
  have e : i.val = bits.val := by rw [hi]; exact UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨r, hr⟩
  rw [hr, h2, h1, e]; rfl

theorem pack_loop_spec (bits : U32) (v : Slice U64) (out : alloc.vec.Vec U64)
    (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 64) (hv : Bd (2 ^ bits.val) v.val)
    (hl : out.length + packedWords bits.val v.length ≤ Usize.max) :
    pack.pack_loop bits v out 0#u64 0#u32 0#usize ⦃ o acc nb => ∃ e : List U64, o.val = out.val ++ e ∧
      64 * e.length + nb.val = bits.val * v.length ∧ nb.val < 64 ∧ acc.val < 2 ^ nb.val ∧
      Nat.ofDigits (2 ^ 64) (nats e) + (2 ^ 64) ^ e.length * acc.val =
        Nat.ofDigits (2 ^ bits.val) (nats v.val) ⦄ := by
  unfold pack.pack_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U64 × U64 × U32 × Usize) => v.length - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ v.length ∧ ∃ e : List U64, p.1.val = out.val ++ e ∧
      64 * e.length + p.2.2.1.val = bits.val * p.2.2.2.val ∧ p.2.2.1.val < 64 ∧
      p.2.1.val < 2 ^ p.2.2.1.val ∧
      Nat.ofDigits (2 ^ 64) (nats e) + (2 ^ 64) ^ e.length * p.2.1.val =
        Nat.ofDigits (2 ^ bits.val) (nats (v.val.take p.2.2.2.val)))
  · rintro ⟨o, acc, nb, i⟩ ⟨a1, e, a2, a3, a4, a5, a6⟩
    dsimp only at a1 a2 a3 a4 a5 a6 ⊢
    unfold pack.pack_loop.body
    dsimp only
    split
    · have hi : i.val < v.val.length := by scalar_tac
      step as ⟨x, hx⟩
      have bx : x.val < 2 ^ bits.val := hx ▸ hv.get hi
      step as ⟨y, hy, _⟩
      rw [Nat.shiftLeft_eq, size64] at hy
      obtain ⟨s1, s2⟩ := spill (x := x.val) a4 a5
      rw [← hy] at s1 s2
      step as ⟨acc1, hacc1⟩
      step as ⟨nb1, hnb1⟩
      have tk : Nat.ofDigits (2 ^ bits.val) (nats (v.val.take (i.val + 1))) =
          Nat.ofDigits (2 ^ 64) (nats e) + (2 ^ 64) ^ e.length * (acc.val + x.val * 2 ^ nb.val) := by
        rw [List.take_succ_eq_append_getElem hi, nats, List.map_append, Nat.ofDigits_append, ← nats, ← a6,
          List.length_map, List.length_take, min_eq_left hi.le, ← hx, ← pow_mul _ bits.val, ← a3]
        simp only [List.map_cons, List.map_nil, Nat.ofDigits_singleton]
        rw [pow_add, pow_mul]; ring
      have hm : bits.val * (i.val + 1) ≤ v.length * bits.val := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
      rw [mul_add, mul_one] at hm
      split
      · have c : 64 ≤ nb1.val := by scalar_tac
        have : o.val.length < Usize.max := by
          rw [a2, List.length_append]; unfold packedWords at hl; scalar_tac
        step as ⟨o2, ho2⟩
        step as ⟨nb3, hnb3⟩
        step as ⟨i3, hi3, _⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨acc3, hacc3, _⟩
        step as ⟨i6, hi6⟩
        rw [hi3, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          show i5.val = 63 - nb.val by omega] at hacc3
        simp only [pow_one] at hacc3
        refine ⟨by scalar_tac, ⟨e ++ [acc1], by rw [ho2, a2, List.append_assoc], ?_, by omega, ?_, ?_⟩,
          by scalar_tac⟩
        · rw [hi6, mul_add]; simp; omega
        · rw [hacc3, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ', ← pow_add]
          convert bx using 2; omega
        · rw [hi6, tk, s2, ← hacc3, ← hacc1, nats, List.map_append, Nat.ofDigits_append]
          simp only [List.length_append, List.length_map, List.map_cons, List.map_nil,
            Nat.ofDigits_singleton, List.length_singleton, pow_succ _ e.length]
          ring
      · have c : nb1.val < 64 := by scalar_tac
        step as ⟨i6, hi6⟩
        have b1 : acc.val + x.val * 2 ^ nb.val < 2 ^ nb1.val := by
          rw [hnb1, pow_add]; nlinarith
        have b2 : 2 ^ nb1.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) c
        have e1 : acc1.val = acc.val + x.val * 2 ^ nb.val := by omega
        refine ⟨by scalar_tac, ⟨e, a2, ?_, c, by omega, by rw [hi6, tk, e1]⟩, by scalar_tac⟩
        rw [hi6, mul_add]; omega
    · have hi : i.val = v.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [hi, List.take_length] at a6
      exact ⟨e, a2, by rw [a3, hi], a4, a5, a6⟩
  · exact ⟨by simp, [], by simp, by simp, by simp, by simp, by simp⟩

/-- `pack` appends the packed words. -/
@[step] theorem pack_spec (bits : U32) (v : Slice U64) (out : alloc.vec.Vec U64)
    (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 64) (hv : Bd (2 ^ bits.val) v.val)
    (hl : out.length + packedWords bits.val v.length ≤ Usize.max) :
    pack.pack bits v out ⦃ o => ∃ e : List U64, o.val = out.val ++ e ∧
      nats e = Sylvanite.pack bits.val (nats v.val) ⦄ := by
  unfold pack.pack
  step with pack_loop_spec as ⟨o, acc, nb, e, a2, a3, a4, a5, a6⟩
  have key : ∀ e : List U64, e.length = packedWords bits.val v.length →
      Nat.ofDigits (2 ^ 64) (nats e) = Nat.ofDigits (2 ^ bits.val) (nats v.val) →
      nats e = Sylvanite.pack bits.val (nats v.val) := fun e l h => by
    have := digitsN_ofDigits (nats_lt e)
    rw [List.length_map] at this
    rw [Sylvanite.pack, ← h, List.length_map, ← l, this]
  rw [mul_comm bits.val] at a3
  unfold packedWords at key hl
  split
  · have c : 0 < nb.val := by scalar_tac
    have : o.val.length < Usize.max := by rw [a2, List.length_append]; scalar_tac
    step as ⟨o2, ho2⟩
    refine ⟨e ++ [acc], by rw [ho2, a2, List.append_assoc], key _ (by simp; scalar_tac) ?_⟩
    rw [← a6, nats, List.map_append, Nat.ofDigits_append]; simp
  · have c : nb.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    have : acc.val = 0 := by rw [c] at a5; omega
    exact ⟨e, a2, key _ (by scalar_tac) (by rw [← a6, this]; simp)⟩

/-- One step of the reader, when the buffer holds a whole value. -/
theorem take_buf {b nb acc Y Z : ℕ} (h : b ≤ nb) (ha : acc < 2 ^ nb) (e : Y = acc + 2 ^ nb * Z) :
    Y % 2 ^ b = acc % 2 ^ b ∧ Y / 2 ^ b = acc / 2 ^ b + 2 ^ (nb - b) * Z ∧ acc / 2 ^ b < 2 ^ (nb - b) := by
  have p : 2 ^ nb = 2 ^ b * 2 ^ (nb - b) := by rw [← pow_add]; congr 1; omega
  rw [e, p, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity)]
  exact ⟨rfl, rfl, Nat.div_lt_of_lt_mul (p ▸ ha)⟩

/-- One step of the reader, when it loads the word `y`. -/
theorem take_word {b nb acc y Y Z : ℕ} (h : nb < b) (hb : b ≤ 64) (ha : acc < 2 ^ nb) (hy : y < 2 ^ 64)
    (e : Y = acc + 2 ^ nb * (y + 2 ^ 64 * Z)) :
    Y % 2 ^ b = (acc + y * 2 ^ nb % 2 ^ 64) % 2 ^ b ∧
    Y / 2 ^ b = y / 2 / 2 ^ (b - nb - 1) + 2 ^ (nb + (64 - b)) * Z ∧
    y / 2 / 2 ^ (b - nb - 1) < 2 ^ (nb + (64 - b)) := by
  have e2 : y / 2 / 2 ^ (b - nb - 1) = y / 2 ^ (b - nb) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ']; congr 2; omega
  have p1 : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by rw [← pow_add]; congr 1; omega
  have p2 : 2 ^ b = 2 ^ nb * 2 ^ (b - nb) := by rw [← pow_add]; congr 1; omega
  have p3 : 2 ^ 64 = 2 ^ (b - nb) * 2 ^ (nb + (64 - b)) := by rw [← pow_add]; congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · have s := (spill (x := y) (show nb < 64 by omega) ha).2
    have : Y = (acc + y * 2 ^ nb % 2 ^ 64) +
        2 ^ b * (2 ^ (64 - b) * (y / 2 / 2 ^ (63 - nb) + 2 ^ nb * Z)) := by
      rw [← mul_assoc, ← p1, mul_add, ← add_assoc, ← s, e]; ring
    rw [this, Nat.add_mul_mod_self_left]
  · rw [e2, p2, ← Nat.div_div_eq_div_mul, e, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt ha, zero_add, p3, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  · rw [e2]; exact Nat.div_lt_of_lt_mul (p3 ▸ hy)

theorem unpack_loop_spec (bits : U32) (n : Usize) (bound : U64) (w : Slice U64) (mask : U64)
    (r : alloc.vec.Vec U64) (pos : Usize) (X : ℕ) (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 64)
    (hm : mask.val = 2 ^ bits.val - 1) (hr : r.length = n.val)
    (hp : pos.val + packedWords bits.val n.val ≤ w.length)
    (hX : X = Nat.ofDigits (2 ^ 64) (nats ((w.val.drop pos.val).take (packedWords bits.val n.val)))) :
    pack.unpack_loop bits n bound w mask r true 0#u64 0#u32 pos 0#usize ⦃ r' ok acc =>
      nats r'.val = digitsN (2 ^ bits.val) n.val X ∧ (ok = true ↔ ∀ y ∈ nats r'.val, y < bound.val) ∧
      acc.val = X / 2 ^ (bits.val * n.val) ⦄ := by
  have hlen : (nats ((w.val.drop pos.val).take (packedWords bits.val n.val))).length =
      packedWords bits.val n.val := by simp; scalar_tac
  have hXlt : X < (2 ^ 64) ^ packedWords bits.val n.val := by
    rw [hX]; conv_rhs => rw [← hlen]
    exact ofDigits_lt (by positivity) (nats_lt _)
  have hw : ∀ t, t < packedWords bits.val n.val → ∀ h : pos.val + t < w.val.length,
      X / (2 ^ 64) ^ t = w.val[pos.val + t].val + 2 ^ 64 * (X / (2 ^ 64) ^ (t + 1)) := fun t ht h => by
    have d := digitsN_ofDigits (nats_lt ((w.val.drop pos.val).take (packedWords bits.val n.val)))
    rw [← hX, hlen] at d
    have := getElem_digitsN (2 ^ 64) (packedWords bits.val n.val) X t (by simpa using ht)
    simp only [d, List.getElem_map, List.getElem_take, List.getElem_drop] at this
    rw [this, pow_succ _ t, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  clear hX hlen
  unfold pack.unpack_loop
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec U64 × Bool × U64 × U32 × Usize × Usize) => n.val - p.2.2.2.2.2.val)
    (fun p => p.2.2.2.2.2.val ≤ n.val ∧ p.1.length = n.val ∧ ∃ t, p.2.2.2.2.1.val = pos.val + t ∧
      64 * t = bits.val * p.2.2.2.2.2.val + p.2.2.2.1.val ∧ p.2.2.2.1.val < 64 ∧
      p.2.2.1.val < 2 ^ p.2.2.2.1.val ∧
      X / (2 ^ bits.val) ^ p.2.2.2.2.2.val = p.2.2.1.val + 2 ^ p.2.2.2.1.val * (X / (2 ^ 64) ^ t) ∧
      (∀ j < p.2.2.2.2.2.val, p.1.val[j]!.val = X / (2 ^ bits.val) ^ j % 2 ^ bits.val) ∧
      (p.2.1 = true ↔ ∀ j < p.2.2.2.2.2.val, p.1.val[j]!.val < bound.val))
  · rintro ⟨v, ok, acc, nb, p, i⟩ ⟨a1, a2, t, a3, a4, a5, a6, a7, a8, a9⟩
    dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 ⊢
    unfold pack.unpack_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      have hm' : bits.val * (i.val + 1) ≤ n.val * bits.val := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
      rw [mul_add, mul_one] at hm'
      have fin : ∀ x : U64, x.val = X / (2 ^ bits.val) ^ i.val % 2 ^ bits.val →
          (∀ j < i.val + 1, (v.val.set i.val x)[j]!.val = X / (2 ^ bits.val) ^ j % 2 ^ bits.val) ∧
          ((ok && decide (x < bound)) = true ↔ ∀ j < i.val + 1, (v.val.set i.val x)[j]!.val < bound.val) := by
        intro x hx
        have g := get_set v.val x (show i.val < v.val.length by scalar_tac)
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [g]; split_ifs with c
          · rw [c, hx]
          · exact a8 j (by omega)
        · rw [Bool.and_eq_true, a9, decide_eq_true_iff, Nat.forall_lt_succ_right, g, if_pos rfl]
          refine and_congr (forall₂_congr fun j hj => by rw [g, if_neg (by omega)]) (by scalar_tac)
      split
      · have c : bits.val ≤ nb.val := by scalar_tac
        obtain ⟨b1, b2, b3⟩ := take_buf c a6 a7
        step as ⟨x, hx, _⟩
        step as ⟨acc2, hacc2, _⟩
        step as ⟨nb2, hnb2⟩
        step as ⟨_, back, _, hback⟩
        step as ⟨i1, hi1⟩
        rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, ← b1] at hx
        rw [Nat.shiftRight_eq_div_pow] at hacc2
        obtain ⟨f1, f2⟩ := fin x hx
        subst hback
        refine ⟨by omega, by simpa using a2, ⟨t, a3, by rw [hi1, mul_add]; omega, by omega,
          by rw [hacc2, hnb2]; exact b3, ?_, by rw [hi1, alloc.vec.Vec.set_val_eq]; exact f1, by rw [hi1, alloc.vec.Vec.set_val_eq]; exact f2⟩, by omega⟩
        rw [hi1, pow_succ, ← Nat.div_div_eq_div_mul, b2, hacc2, hnb2]
      · have c : nb.val < bits.val := by scalar_tac
        have ht : t < packedWords bits.val n.val := by unfold packedWords; omega
        have hp' : p.val < w.val.length := by scalar_tac
        step as ⟨y, hy⟩
        have e := hw t ht (a3 ▸ hp')
        simp only [← a3, ← hy] at e
        rw [e] at a7
        obtain ⟨b1, b2, b3⟩ := take_word c h2 a6 y.hBounds a7
        step as ⟨p2, hp2⟩
        step as ⟨i1, hi1, _⟩
        rw [Nat.shiftLeft_eq, size64] at hi1
        have := (spill (x := y.val) a5 a6).1
        step as ⟨i2, hi2⟩
        step as ⟨x, hx, _⟩
        step as ⟨i3, hi3, _⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨acc2, hacc2, _⟩
        step as ⟨i6, hi6⟩
        step as ⟨nb2, hnb2⟩
        step as ⟨_, back, _, hback⟩
        step as ⟨j1, hj1⟩
        rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, hi2, hi1, ← b1] at hx
        rw [hi3, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hi5, hi4] at hacc2
        simp only [pow_one] at hacc2
        obtain ⟨f1, f2⟩ := fin x hx
        subst hback
        refine ⟨by omega, by simpa using a2, ⟨t + 1, by omega, by rw [hj1, mul_add bits.val]; omega, by omega,
          by rw [hacc2, hnb2, hi6]; exact b3, ?_, by rw [hj1, alloc.vec.Vec.set_val_eq]; exact f1, by rw [hj1, alloc.vec.Vec.set_val_eq]; exact f2⟩, by omega⟩
        rw [hj1, pow_succ, ← Nat.div_div_eq_div_mul, b2, hacc2, hnb2, hi6]
    · have hi : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hi] at a4 a7 a8 a9
      have ht : t = packedWords bits.val n.val := by
        unfold packedWords; rw [mul_comm bits.val] at a4; omega
      rw [ht, Nat.div_eq_of_lt hXlt, ← pow_mul] at a7
      have hl : v.val.length = n.val := a2
      refine ⟨?_, ?_, by omega⟩
      · apply List.ext_getElem (by simp [hl])
        intro j h1 h2
        have := a8 j (by simpa using h2)
        rw [getElem!_pos v.val j (by simpa using h1)] at this
        rw [getElem_digitsN, List.getElem_map, this]
      · rw [a9, ← Bd_iff, Bd, hl]
  · exact ⟨by simp, hr, 0, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- `unpack` reads the words at `pos`; if there are too few, the specification refuses their length. -/
@[step] theorem unpack_spec (bits : U32) (n : Usize) (bound : U64) (w : Slice U64) (pos : Usize)
    (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 64) (hn : n.val * bits.val + 63 ≤ Usize.max) :
    pack.unpack bits n bound w pos ⦃ r => r.map (fun v => nats v.val) =
      if pos.val ≤ w.length then Sylvanite.unpack bits.val n.val bound.val
        (nats ((w.val.drop pos.val).take (packedWords bits.val n.val))) else none ⦄ := by
  unfold pack.unpack
  step as ⟨k, hk⟩
  split
  · simp only [WP.spec_ok]; rw [if_neg (by scalar_tac)]; rfl
  have hp : pos.val ≤ w.length := by scalar_tac
  rw [if_pos hp]
  step as ⟨i2, hi2⟩
  split
  · simp only [WP.spec_ok, Sylvanite.unpack]
    rw [if_neg]; · rfl
    rintro ⟨c, -⟩
    simp at c; scalar_tac
  have hk' : pos.val + packedWords bits.val n.val ≤ w.length := by scalar_tac
  step as ⟨i3, hi3⟩
  step as ⟨mask, hmask, _⟩
  have hm : mask.val = 2 ^ bits.val - 1 := by
    have : U64.rMax = 2 ^ 64 - 1 := by decide
    rw [hmask, this, hi3]
    generalize bits.val = b at h1 h2
    interval_cases b <;> rfl
  step as ⟨r, hr⟩
  have := unpack_loop_spec bits n bound w mask r pos _ h1 h2 hm (by simp [*]) hk' rfl
  step with this as ⟨r1, ok, acc, b1, b2, b3⟩
  have hl : (nats ((w.val.drop pos.val).take (packedWords bits.val n.val))).length =
      packedWords bits.val n.val := by simp; scalar_tac
  simp only [Sylvanite.unpack, ← b1, ← b2, hl, true_and]
  have z := Nat.div_eq_zero_iff_lt (show 0 < 2 ^ (bits.val * n.val) by positivity)
    (x := Nat.ofDigits (2 ^ 64) (nats ((w.val.drop pos.val).take (packedWords bits.val n.val))))
  simp only [← z, ← b3]
  split
  · split
    · simp only [WP.spec_ok]; rw [if_pos ⟨by scalar_tac, by assumption⟩]; rfl
    · simp only [WP.spec_ok]; rw [if_neg (by scalar_tac)]; rfl
  · simp only [WP.spec_ok]; rw [if_neg (by simp [*])]; rfl

theorem cast8 (x : U64) : (UScalar.cast .U8 x).val = x.val % 256 := by
  rw [UScalar.cast_val_eq]; rfl

theorem cast64 (x : U8) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide)

@[step] theorem words_to_bytes_spec (w : Slice U64) (out : alloc.vec.Vec U8)
    (hl : out.length + 8 * w.length ≤ Usize.max) :
    pack.words_to_bytes w out ⦃ o => ∃ e : List U8, o.val = out.val ++ e ∧
      nats e = wordsToBytes (nats w.val) ⦄ := by
  unfold pack.words_to_bytes pack.words_to_bytes_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U8 × Usize) => w.length - p.2.val)
    (fun p => p.2.val ≤ w.length ∧ ∃ e : List U8, p.1.val = out.val ++ e ∧ e.length = 8 * p.2.val ∧
      nats e = wordsToBytes (nats (w.val.take p.2.val)))
  · rintro ⟨o, i⟩ ⟨a1, e, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    unfold pack.words_to_bytes_loop.body
    dsimp only
    split
    · have hi : i.val < w.val.length := by scalar_tac
      have : o.val.length + 8 ≤ Usize.max := by rw [a2, List.length_append]; scalar_tac
      step as ⟨x, hx⟩
      step as ⟨c0, hc0⟩
      step as ⟨o0, ho0⟩
      have l0 : o0.val.length = o.val.length + 1 := by simp [ho0]
      step as ⟨s1, hs1, _⟩
      step as ⟨c1, hc1⟩
      step as ⟨o1, ho1⟩
      have l1 : o1.val.length = o.val.length + 2 := by simp [ho1, l0]
      step as ⟨s2, hs2, _⟩
      step as ⟨c2, hc2⟩
      step as ⟨o2, ho2⟩
      have l2 : o2.val.length = o.val.length + 3 := by simp [ho2, l1]
      step as ⟨s3, hs3, _⟩
      step as ⟨c3, hc3⟩
      step as ⟨o3, ho3⟩
      have l3 : o3.val.length = o.val.length + 4 := by simp [ho3, l2]
      step as ⟨s4, hs4, _⟩
      step as ⟨c4, hc4⟩
      step as ⟨o4, ho4⟩
      have l4 : o4.val.length = o.val.length + 5 := by simp [ho4, l3]
      step as ⟨s5, hs5, _⟩
      step as ⟨c5, hc5⟩
      step as ⟨o5, ho5⟩
      have l5 : o5.val.length = o.val.length + 6 := by simp [ho5, l4]
      step as ⟨s6, hs6, _⟩
      step as ⟨c6, hc6⟩
      step as ⟨o6, ho6⟩
      have l6 : o6.val.length = o.val.length + 7 := by simp [ho6, l5]
      step as ⟨s7, hs7, _⟩
      step as ⟨c7, hc7⟩
      step as ⟨o7, ho7⟩
      have l7 : o7.val.length = o.val.length + 8 := by simp [ho7, l6]
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, ⟨e ++ [c0, c1, c2, c3, c4, c5, c6, c7],
        by rw [ho7, ho6, ho5, ho4, ho3, ho2, ho1, ho0, a2]; simp, by simp [a3, hi1]; omega, ?_⟩, by scalar_tac⟩
      rw [hi1, List.take_succ_eq_append_getElem hi, ← hx]
      simp only [nats, wordsToBytes, List.map_append, List.flatMap_append] at a4 ⊢
      rw [a4]
      simp [digitsN, List.range_succ, cast8, Nat.shiftRight_eq_div_pow, hc0, hc1, hc2, hc3, hc4, hc5, hc6,
        hc7, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
    · have hi : i.val = w.val.length := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨e, a2, by rw [a4, hi, List.take_length]⟩
  · exact ⟨by simp, [], by simp, by simp, by simp [wordsToBytes]⟩

@[step] theorem word_at_spec (b : Slice U8) (o : Usize) (h : o.val + 8 ≤ b.length) :
    pack.word_at b o ⦃ r => r.val = Nat.ofDigits 256 (((nats b.val).drop o.val).take 8) ⦄ := by
  unfold pack.word_at
  have hb : ∀ x : U8, x.val < 256 := fun x => x.hBounds
  step as ⟨a0, ha0⟩
  step as ⟨c0, hc0⟩
  have e0 : c0.val = a0.val := hc0 ▸ cast64 _
  have := hb a0
  step as ⟨o1, ho1⟩
  step as ⟨a1, ha1⟩
  step as ⟨c1, hc1⟩
  step as ⟨s1, hs1, _⟩
  have := hb a1
  have e1 : s1.val = a1.val * 2 ^ 8 := by
    rw [hs1, hc1, cast64, Nat.shiftLeft_eq, size64]; exact Nat.mod_eq_of_lt (by omega)
  clear hs1
  step as ⟨t1, ht1⟩
  step as ⟨o2, ho2⟩
  step as ⟨a2, ha2⟩
  step as ⟨c2, hc2⟩
  step as ⟨s2, hs2, _⟩
  have := hb a2
  have e2 : s2.val = a2.val * 2 ^ 16 := by
    rw [hs2, hc2, cast64, Nat.shiftLeft_eq, size64]; exact Nat.mod_eq_of_lt (by omega)
  clear hs2
  step as ⟨t2, ht2⟩
  step as ⟨o3, ho3⟩
  step as ⟨a3, ha3⟩
  step as ⟨c3, hc3⟩
  step as ⟨s3, hs3, _⟩
  have := hb a3
  have e3 : s3.val = a3.val * 2 ^ 24 := by
    rw [hs3, hc3, cast64, Nat.shiftLeft_eq, size64]; exact Nat.mod_eq_of_lt (by omega)
  clear hs3
  step as ⟨t3, ht3⟩
  step as ⟨o4, ho4⟩
  step as ⟨a4, ha4⟩
  step as ⟨c4, hc4⟩
  step as ⟨s4, hs4, _⟩
  have := hb a4
  have e4 : s4.val = a4.val * 2 ^ 32 := by
    rw [hs4, hc4, cast64, Nat.shiftLeft_eq, size64]; exact Nat.mod_eq_of_lt (by omega)
  clear hs4
  step as ⟨t4, ht4⟩
  step as ⟨o5, ho5⟩
  step as ⟨a5, ha5⟩
  step as ⟨c5, hc5⟩
  step as ⟨s5, hs5, _⟩
  have := hb a5
  have e5 : s5.val = a5.val * 2 ^ 40 := by
    rw [hs5, hc5, cast64, Nat.shiftLeft_eq, size64]; exact Nat.mod_eq_of_lt (by omega)
  clear hs5
  step as ⟨t5, ht5⟩
  step as ⟨o6, ho6⟩
  step as ⟨a6, ha6⟩
  step as ⟨c6, hc6⟩
  step as ⟨s6, hs6, _⟩
  have := hb a6
  have e6 : s6.val = a6.val * 2 ^ 48 := by
    rw [hs6, hc6, cast64, Nat.shiftLeft_eq, size64]; exact Nat.mod_eq_of_lt (by omega)
  clear hs6
  step as ⟨t6, ht6⟩
  step as ⟨o7, ho7⟩
  step as ⟨a7, ha7⟩
  step as ⟨c7, hc7⟩
  step as ⟨s7, hs7, _⟩
  have := hb a7
  have e7 : s7.val = a7.val * 2 ^ 56 := by
    rw [hs7, hc7, cast64, Nat.shiftLeft_eq, size64]; exact Nat.mod_eq_of_lt (by omega)
  clear hs7
  step as ⟨t7, ht7⟩
  have hl : o.val + 8 ≤ b.val.length := h
  have : ((nats b.val).drop o.val).take 8 = [a0.val, a1.val, a2.val, a3.val, a4.val, a5.val, a6.val, a7.val] := by
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
    interval_cases j <;> simp [*]
  rw [this]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
  omega

@[step] theorem bytes_to_words_spec (b : Slice U8) :
    pack.bytes_to_words b ⦃ r => r.map (fun v => nats v.val) = bytesToWords (nats b.val) ⦄ := by
  unfold pack.bytes_to_words
  step as ⟨m, hm⟩
  split
  · simp only [WP.spec_ok, bytesToWords]; rw [if_neg (by simp; scalar_tac)]; rfl
  have h8 : b.val.length % 8 = 0 := by scalar_tac
  step as ⟨n, hn⟩
  step as ⟨r, hr⟩
  have hn' : n.val = b.val.length / 8 := by scalar_tac
  have : pack.bytes_to_words_loop b n r 0#usize ⦃ r1 => nats r1.val =
      (List.range n.val).map fun i => Nat.ofDigits 256 (((nats b.val).drop (8 * i)).take 8) ⦄ := by
    unfold pack.bytes_to_words_loop
    apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U64 × Usize) => n.val - p.2.val)
      (fun p => p.2.val ≤ n.val ∧ p.1.val.length = n.val ∧
        ∀ j < p.2.val, p.1.val[j]!.val = Nat.ofDigits 256 (((nats b.val).drop (8 * j)).take 8))
    · rintro ⟨v, i⟩ ⟨a1, a2, a3⟩
      dsimp only at a1 a2 a3 ⊢
      unfold pack.bytes_to_words_loop.body
      split
      · have hi : i.val < n.val := by scalar_tac
        step as ⟨o, ho⟩
        step as ⟨x, hx⟩
        step as ⟨_, back, _, hback⟩
        step as ⟨i1, hi1⟩
        subst hback
        refine ⟨by omega, by simpa using a2, fun j hj => ?_, by omega⟩
        have := get_set v.val x (show i.val < v.val.length by omega) j
        simp only [alloc.vec.Vec.set_val_eq]
        rw [this]; split_ifs with c
        · rw [c, hx, ho]
        · exact a3 j (by omega)
      · have hi : i.val = n.val := by scalar_tac
        simp only [WP.spec_ok]
        apply List.ext_getElem (by simp [a2])
        intro j h1 h2
        have := a3 j (by simpa [hi] using h2)
        rw [getElem!_pos v.val j (by simpa using h1)] at this
        simp only [List.getElem_map, List.getElem_range, this]
    · exact ⟨by simp, by simp [*], by simp⟩
  step with this as ⟨r1, h1⟩
  simp only [bytesToWords, List.length_map, h8, if_true, Option.map_some, h1, hn']

end Pack
end Sylvanite.Impl
