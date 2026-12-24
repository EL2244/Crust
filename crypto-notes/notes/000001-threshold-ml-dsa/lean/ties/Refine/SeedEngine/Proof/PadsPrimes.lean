import Refine.SeedEngine.Proof.Pads
/-! # Pads modulo the second prime -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
open ControlFlow Rust.Scalar
namespace Pads

theorem wideP_val : wideP = 362484545617921 := by decide
theorem wideRoom_val : wideRoom = 18446476041950381769 := by decide
theorem size64' : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem size128' : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem prime_spec : prime.P ⦃ r => r.val = 362484545617921 ⦄ := by
  unfold prime.P
  step as ⟨i, hi⟩
  have hi : i.val = 131072 := by rw [hi, size64']; decide
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  omega
theorem room_spec : prime.ROOM ⦃ r => r.val = wideRoom ⦄ := by
  unfold prime.ROOM
  have m : U64.rMax = 2 ^ 64 - 1 := by simp [U64.rMax]
  step with prime_spec as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  rw [m, hi] at h1
  step with prime_spec as ⟨i2, h2⟩
  have h1 : i1.val = 50889 := by omega
  step as ⟨i3, h3⟩
  rw [h3, h1, h2, wideRoom_val]
theorem fitsPrime_spec (x : U64) : prime.fits x ⦃ b => (b = true ↔ x.val < wideRoom) ⦄ := by
  unfold prime.fits
  step with room_spec as ⟨i, hi⟩
  step as ⟨b, hb⟩
  rw [hb, ← hi, decide_eq_true_iff]; rfl
theorem prime_once (x : U64) (h : x.val < 2 ^ 63) :
    prime.once x ⦃ r => r.val = if x.val < 362484545617921 then x.val else x.val - 362484545617921 ⦄ := by
  unfold prime.once
  step with prime_spec as ⟨p, hp⟩
  step as ⟨y, hy⟩
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step with prime_spec as ⟨p', hp'⟩
  step as ⟨i2, h2⟩
  have e : i.val = if x.val < p.val then 1 else 0 := by
    rw [hi, hy]; exact top_of_sub (ty := .U64) (k := 63) rfl h (by omega)
  have m : Mask i1 (x.val < p.val) := Mask.of_val (by rw [h1, e]; split <;> rfl)
  have e2 : i2.val = if x.val < p.val then p'.val else 0 := by rw [h2]; exact m.and_right _
  simp only [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, hy, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq,
    Refine.Mldsa.size64, e2, hp, hp']
  split <;> omega
theorem prime_add (a b : U64) (ha : a.val < wideP) (hb : b.val < wideP) : prime.add a b ⦃ r => r.val = (a.val + b.val) % wideP ⦄ := by
  rw [wideP_val] at *
  unfold prime.add
  step as ⟨x, hx⟩
  have e : x.val = a.val + b.val := by
    simp only [hx, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64]; omega
  exact spec_mono (prime_once x (by omega)) fun r hr => by rw [hr, e]; split <;> omega
theorem prime_sub (a b : U64) (ha : a.val < wideP) (hb : b.val < wideP) :
    prime.sub a b ⦃ r => r.val = (a.val + (wideP - b.val)) % wideP ⦄ := by
  rw [wideP_val] at *
  unfold prime.sub
  step with prime_spec as ⟨p, hp⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have e : y.val = a.val + (362484545617921 - b.val) := by
    simp only [hx, hy, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq,
      Refine.Mldsa.size64, hp]; omega
  exact spec_mono (prime_once y (by omega)) fun r hr => by rw [hr, e]; split <;> omega
theorem over_spec : prime.OVER ⦃ r => r.val = 14324188220724309553 ⦄ := by
  unfold prime.OVER
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ 112 := by rw [hi, size128']; decide
  step with prime_spec as ⟨p, hp⟩
  step as ⟨i2, h2⟩
  have h2 : i2.val = 362484545617921 := by rw [h2, U64.cast_U128_val_eq, hp]
  step as ⟨r, hr⟩
  rw [hr, hi, h2]; norm_num
/-- reduce on one word. The guess of the quotient is short by two at most. -/
theorem prime_reduce (x : U128) (h : x.val < 2 ^ 64) : prime.reduce x ⦃ r => r.val = x.val % wideP ⦄ := by
  rw [wideP_val]
  unfold prime.reduce
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step with over_spec as ⟨o, ho⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨g, hg⟩
  step as ⟨i6, h6⟩
  step with prime_spec as ⟨p, hp⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  have s128 : UScalar.size .U128 = 2 ^ 128 := by rw [size_eq]; rfl
  rw [Nat.shiftRight_eq_div_pow] at hi h5
  have e1 : i1.val = x.val / 2 ^ 47 := by rw [h1, UScalar.cast_val_eq, hi]; show _ % 2 ^ 64 = _; omega
  have e2 : i2.val = x.val / 2 ^ 47 := by rw [h2, U64.cast_U128_val_eq, e1]
  have e4 : i4.val = x.val / 2 ^ 47 * 14324188220724309553 := by
    rw [h4, core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, s128, e2, ho]; omega
  have eg : g.val = x.val / 2 ^ 47 * 14324188220724309553 / 2 ^ 65 := by
    rw [hg, UScalar.cast_val_eq, h5, e4]; show _ % 2 ^ 64 = _; omega
  have e6 : i6.val = x.val := by rw [h6, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  have lo : g.val * 362484545617921 ≤ x.val := by omega
  have up : x.val < (g.val + 3) * 362484545617921 := by omega
  have e9 : i9.val = x.val - g.val * 362484545617921 := by
    simp only [h9, h8, core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq,
      Refine.Mldsa.size64, hp, e6]; omega
  step with prime_once i9 (by omega) as ⟨y, hy⟩
  clear eg e4 e2 e1 hi h5
  refine spec_mono (prime_once y (by rw [hy]; split <;> omega)) fun r hr => ?_
  split at hr <;> split at hy <;> omega

/-- The string of eight bytes from place i on. -/
abbrev eight (t : Tape) (i : ℕ) : ℕ := number (read t i 8)
theorem belowWide_now {t i} (h : eight t i < wideRoom) : belowWide t i = some (eight t i % wideP, i + 8) := by
  have e : ∃ k, number (read t (i + 8 * k) 8) < wideRoom := ⟨0, h⟩
  rw [belowWide, dif_pos e, (Nat.find_eq_zero e).2 h]; rfl
theorem belowWide_later {t i} (h : ¬ eight t i < wideRoom) : belowWide t i = belowWide t (i + 8) := by
  have a : ∀ k, i + 8 * (k + 1) = i + 8 + 8 * k := fun k => by omega
  by_cases e : ∃ k, number (read t (i + 8 + 8 * k) 8) < wideRoom
  · have e' : ∃ k, number (read t (i + 8 * k) 8) < wideRoom := let ⟨k, hk⟩ := e; ⟨k + 1, a k ▸ hk⟩
    have f : Nat.find e' = Nat.find e + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨a _ ▸ Nat.find_spec e, fun k hk => ?_⟩
      cases k with
      | zero => exact h
      | succ k => rw [a]; exact Nat.find_min e (by omega)
    rw [belowWide, belowWide, dif_pos e, dif_pos e', f, a]
  · rw [belowWide, belowWide, dif_neg e, dif_neg]
    rintro ⟨k, hk⟩
    cases k with
    | zero => exact h hk
    | succ k => exact e ⟨k, a k ▸ hk⟩
theorem belowWide_far {t i x j} (e : belowWide t i = some (x, j)) : x < wideP ∧ i + 8 ≤ j := by
  unfold belowWide at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨Nat.mod_lt _ (by rw [wideP_val]; norm_num), by omega⟩
  · cases e
theorem manyWide_cons {t n i l j} (e : manyBelowWide t (n + 1) i = some (l, j)) :
    ∃ x k l', l = x :: l' ∧ belowWide t i = some (x, k) ∧ manyBelowWide t n k = some (l', j) := by
  rw [manyBelowWide, Option.bind_eq_some_iff] at e
  obtain ⟨⟨x, k⟩, e1, e2⟩ := e
  obtain ⟨⟨l', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  exact ⟨x, k, l', rfl, e1, e3⟩
theorem manyWide_far {t n i l j} (e : manyBelowWide t n i = some (l, j)) : l.length = n ∧ i ≤ j := by
  induction n generalizing i l with
  | zero => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); simp
  | succ n ih =>
    obtain ⟨x, k, l', rfl, e1, e2⟩ := manyWide_cons e
    have := (belowWide_far e1).2
    exact ⟨by simp [(ih e2).1], by have := (ih e2).2; omega⟩
/-- The next eight bytes as a word. -/
theorem next_word (W : Words64) {β : Type} {p n t next a} (i : Usize) (h : Holds p n t (Function.update next i.val a)) (hi : i.val < n)
    (ha : a + 8 ≤ 2 ^ 56) {f : pads.Pads → U64 → Result β} {post : β → Prop}
    (hf : ∀ p' (x : U64), Holds p' n t (Function.update next i.val (a + 8)) → x.val = eight (t i.val) a → f p' x ⦃ post ⦄) :
    (do let (s, p') ← pads.Pads.next p i 8#usize; let x ← lanes.word s 0#usize; f p' x) ⦃ post ⦄ := by
  step with pads_next_spec W i 8#usize h hi (by rw [Function.update_self]; exact ha) as ⟨b, p', hb, hp⟩
  rw [Function.update_self] at hb hp
  rw [Function.update_idem] at hp
  have lb : b.val.length = 8 := by simpa using congrArg List.length hb
  step with word_spec W b 0#usize (by simp [lb]) as ⟨x, hx⟩
  refine hf p' x hp ?_
  rw [hx, hb]
  exact congrArg number (List.take_of_length_le (by simp))
theorem retry_loop (W : Words64) {p n t next a v k} (i : Usize) (x : U64) (h : Holds p n t (Function.update next i.val (a + 8)))
    (hi : i.val < n) (hx : x.val = eight (t i.val) a) (e : belowWide (t i.val) a = some (v, k)) (hk : k ≤ 2 ^ 56) :
    pads.Pads.add_loop2_loop0 p i x ⦃ p' y => Holds p' n t (Function.update next i.val k) ∧ y.val % wideP = v ⦄ := by
  unfold pads.Pads.add_loop2_loop0
  refine ghost_loop _ (fun g (z : pads.Pads × U64) => ∃ a, g = k - a ∧ Holds z.1 n t (Function.update next i.val (a + 8)) ∧
    z.2.val = eight (t i.val) a ∧ belowWide (t i.val) a = some (v, k)) _ ?_ _ _ ⟨a, rfl, h, hx, e⟩
  rintro g ⟨s, y⟩ ⟨a, rfl, h1, h2, h3⟩
  dsimp only at h1 h2 ⊢
  unfold pads.Pads.add_loop2_loop0.body
  step with fitsPrime_spec y as ⟨b, hb⟩
  split
  · rename_i c
    rw [belowWide_now (h2 ▸ hb.1 c)] at h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h3)
    exact (spec_ok _).2 (.inr ⟨_, rfl, h1, by rw [h2]⟩)
  · rename_i c
    rw [belowWide_later (h2 ▸ mt hb.2 c)] at h3
    have := (belowWide_far h3).2
    refine next_word W i h1 hi (by omega) (f := fun p' x => ok (cont (p', x))) fun p' x g1 g2 => ?_
    exact (spec_ok _).2 (.inl ⟨_, _, rfl, by omega, a + 8, rfl, g1, g2, h3⟩)

end Pads
open Pads
theorem add_primes_spec (W : Words64) {p n t next l j} (i : Usize) (x : alloc.vec.Vec U64) (plus : Bool) (h : Holds p n t next) (hi : i.val < n)
    (hj : j ≤ 2 ^ 56) (hx : ∀ a ∈ x.val, a.val < wideP) (e : manyBelowWide (t i.val) x.val.length (next i.val) = some (l, j)) :
    pads.Pads.add p i (.Primes x) plus ⦃ p' r =>
      ∃ y, r = .Primes y ∧ nats y.val = moved wideP plus (nats x.val) l ∧ Holds p' n t (Function.update next i.val j) ⦄ := by
  simp only [pads.Pads.add]
  apply spec_bind (Pₘ := fun z : pads.Pads × alloc.vec.Vec U64 =>
    nats z.2.val = moved wideP plus (nats x.val) l ∧ Holds z.1 n t (Function.update next i.val j))
  swap
  · rintro ⟨p', y⟩ ⟨h1, h2⟩
    exact (spec_ok _).2 ⟨y, rfl, h1, h2⟩
  unfold pads.Pads.add_loop2
  refine index_loop _ (fun k (z : pads.Pads × alloc.vec.Vec U64) => ∃ a l1 l', Holds z.1 n t (Function.update next i.val a) ∧
    l = l1 ++ l' ∧ l1.length = k ∧ z.2.val.length = x.val.length ∧
    (∀ u < x.val.length, (z.2.val[u]!).val = if u < k then shift wideP plus (x.val[u]!).val l[u]! else (x.val[u]!).val) ∧
    manyBelowWide (t i.val) (x.val.length - k) a = some (l', j)) _ _ _ _ (by simp)
    ⟨next i.val, [], l, by simpa using h, rfl, rfl, rfl, by simp, by simpa using e⟩ ?_ ?_
  · rintro k it it' ⟨s, y⟩ hk e' ⟨a, l1, l', h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h4 h5
    have hk : k.val < x.val.length := by simpa using hk
    simp only [pads.Pads.add_loop2.body, e', bind_tc_ok]
    rw [show x.val.length - k.val = x.val.length - (k.val + 1) + 1 by omega] at h6
    obtain ⟨v, c, l'', rfl, g1, g2⟩ := manyWide_cons h6
    obtain ⟨vl, far⟩ := belowWide_far g1
    have far' := (manyWide_far g2).2
    refine next_word W i h1 hi (by omega) fun s1 w u1 u2 => ?_
    step with retry_loop W i w u1 hi u2 g1 (by omega) as ⟨s2, w1, u3, u4⟩
    step as ⟨w2, u5⟩
    have u5 : w2.val = w1.val := by rw [u5, U64.cast_U128_val_eq]
    step with prime_reduce w2 (u5 ▸ w1.hBounds) as ⟨r, hr⟩
    rw [u5, u4] at hr
    have ey : ∀ z : U64, z = y.val[k.val] → z.val = (x.val[k.val]!).val := fun z hz => by
      have := h5 _ hk
      rwa [if_neg (lt_irrefl _), getElem!_pos y.val _ (by omega), ← hz] at this
    have xl : (x.val[k.val]!).val < wideP := by rw [getElem!_pos x.val _ hk]; exact hx _ (List.getElem_mem hk)
    apply spec_bind (Pₘ := fun z : U64 => z.val = shift wideP plus (x.val[k.val]!).val v)
    · cases plus
      · simp only [Bool.false_eq_true, if_false]
        step as ⟨z, hz⟩
        exact spec_mono (prime_sub z r (ey z hz ▸ xl) (hr ▸ vl)) fun o ho => by rw [ho, ey z hz, hr]; rfl
      · simp only [if_true]
        step as ⟨z, hz⟩
        exact spec_mono (prime_add z r (ey z hz ▸ xl) (hr ▸ vl)) fun o ho => by rw [ho, ey z hz, hr]; rfl
    intro z hz
    step as ⟨o, back, _, hb⟩
    refine ⟨_, rfl, c, l1 ++ [v], l'', u3, by simp [h2], by simp [h3], by simp [hb, h4], fun u hu => ?_, g2⟩
    dsimp only
    rw [hb, alloc.vec.Vec.set_val_eq]
    by_cases q : u = k.val
    · subst q
      have : l[k.val]! = v := by rw [h2, ← h3]; simp
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, if_pos (Nat.lt_succ_self _), hz, this]
    · have : (y.val.set k.val z)[u]! = y.val[u]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
      rw [this, h5 u hu]
      exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨s, y⟩ e' ⟨a, l1, l', h1, -, -, h4, h5, h6⟩
    dsimp only at h1 h4 h5
    simp only [pads.Pads.add_loop2.body, e', bind_tc_ok]
    rw [vec_len_val, Nat.sub_self] at h6
    have ll := (manyWide_far e).1
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [moved, h4, ll]) fun u u1 u2 => ?_,
      (Prod.mk.inj (Option.some.inj h6)).2 ▸ h1⟩
    have hu : u < x.val.length := by simpa [h4] using u1
    have := h5 u hu
    rw [if_pos (by simpa using hu), getElem!_pos y.val u (by omega), getElem!_pos x.val u hu, getElem!_pos l u (by omega)] at this
    simpa [nats, moved, shift] using this
theorem addsPrimes_holds : AddsPrimes := fun W _ _ _ _ i plus h hi x _ _ => add_primes_spec W i x plus h hi

end Refine.SeedEngine.Proof
