import Aggregate.Unregistered.Proof.Key.BlockSys

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Rows

open Aggregate.Circuit.Rounds.Circ

def xorAll (v : Var → Bool) (vs : List Var) : Bool := vs.foldr (fun x b => v x ^^ b) false

theorem eval_eq (v : Var → Bool) (l : Lin) : l.eval v = (l.k ^^ xorAll v l.vs) := by
  obtain ⟨vs, k⟩ := l
  simp only [Lin.eval, xorAll]
  induction vs with
  | nil => simp
  | cons x vs ih =>
    simp only [List.foldr_cons, ih]
    cases v x <;> cases k <;> simp

theorem one_shift (q p : ℕ) (hp : p < 64) : (1#64 <<< q).getLsbD p = decide (p = q) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases h : p = q
  · subst h; simp [hp]
  · by_cases h2 : p < q
    · simp [h, h2]
    · have : p - q ≠ 0 := by omega
      simp [h, this]

theorem place_bit (z : ℕ → W) (q p : ℕ) (hp : p < 64) (vs : List Var) :
    (evalTerms z (vs.map fun x => Term.spread (loc x).1 (loc x).2 (1#64 <<< q))).getLsbD p =
      (decide (p = q) && xorAll (bitOf z) vs) := by
  induction vs with
  | nil => simp [evalTerms, xorAll]
  | cons x vs ih =>
    rw [List.map_cons, evalTerms, BitVec.getLsbD_xor, ih]
    have hx : xorAll (bitOf z) (x :: vs) = (bitOf z x ^^ xorAll (bitOf z) vs) := rfl
    rw [hx]
    have ht : (Term.eval z (Term.spread (loc x).1 (loc x).2 (1#64 <<< q))).getLsbD p =
        (decide (p = q) && bitOf z x) := by
      simp only [Term.eval, bitOf]
      split_ifs with h
      · rw [one_shift q p hp, h]; simp
      · rw [Bool.not_eq_true] at h; rw [h]; simp
    rw [ht]
    cases decide (p = q) <;> simp

theorem places_bit (z : ℕ → W) (f : ℕ → Lin) (p : ℕ) (hp : p < 64) (n : ℕ) :
    (evalTerms z ((List.range n).flatMap fun q =>
      (f q).vs.map fun x => Term.spread (loc x).1 (loc x).2 (1#64 <<< q))).getLsbD p =
      (decide (p < n) && xorAll (bitOf z) (f p).vs) := by
  induction n with
  | zero => simp [evalTerms]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, evalTerms_append, BitVec.getLsbD_xor, ih, List.flatMap_singleton,
      place_bit z n p hp]
    by_cases h : p = n
    · subst h; simp
    · by_cases h2 : p < n
      · have : p < n + 1 := by omega
        simp [h, h2, this]
      · have : ¬ p < n + 1 := by omega
        simp [h, h2, this]

theorem linWord_bit (z : ℕ → W) (f : ℕ → Lin) (p : ℕ) (hp : p < 64) :
    ((linWord f).eval z).getLsbD p = (f p).eval (bitOf z) := by
  rw [eval_eq, linWord, WordExpr.eval, BitVec.getLsbD_xor, places_bit z f p hp, BitVec.getLsbD_ofFnLE, dif_pos hp]
  simp [hp]

theorem andWord_ok (z : ℕ → W) (f : ℕ → Con) : (andWord f).Ok z ↔ ∀ p < 64, (f p).Ok (bitOf z) := by
  simp only [AndW.Ok, andWord, Con.Ok]
  constructor
  · intro h p hp
    have := congrArg (fun w => BitVec.getLsbD w p) h
    simpa only [BitVec.getLsbD_and, linWord_bit z _ p hp] using this
  · intro h
    refine BitVec.eq_of_getLsbD_eq fun p hp => ?_
    rw [BitVec.getLsbD_and, linWord_bit z _ p hp, linWord_bit z _ p hp, linWord_bit z _ p hp]
    exact h p hp

theorem group_ok (z : ℕ → W) (n : ℕ) (f : ℕ → ℕ → Con) :
    (∀ x ∈ group n f, x.Ok z) ↔ ∀ i < n, ∀ p < 64, (f i p).Ok (bitOf z) := by
  simp only [group, List.mem_map, List.mem_range, forall_exists_index, and_imp]
  constructor
  · intro h i hi
    exact (andWord_ok z _).1 (h _ i hi rfl)
  · rintro h x i hi rfl
    exact (andWord_ok z _).2 (h i hi)

theorem only_ok (P : Prop) [Decidable P] (c : Con) (v : Var → Bool) : (only P c).Ok v ↔ (P → c.Ok v) := by
  unfold only
  split_ifs with h
  · simp [h]
  · simp [h, Con.Ok, nil, Lin.eval]

theorem cover8 (P : ℕ → ℕ → Prop) :
    (∀ i < 35, ∀ p < 64, P (8 * i + p / 8) (p % 8)) ↔ ∀ a < 280, ∀ k < 8, P a k := by
  constructor
  · intro h a ha k hk
    have := h (a / 8) (by omega) (8 * (a % 8) + k) (by omega)
    rwa [show 8 * (a / 8) + (8 * (a % 8) + k) / 8 = a by omega, show (8 * (a % 8) + k) % 8 = k by omega] at this
  · intro h i hi p hp
    exact h _ (by omega) _ (by omega)

theorem inv16 : ∀ a < 280, ∀ k < 4,
    16 * (a / 16) + 8 * ((8 * (a % 8) + 2 * k + a / 8 % 2) % 2) + (8 * (a % 8) + 2 * k + a / 8 % 2) / 8 = a ∧
    (8 * (a % 8) + 2 * k + a / 8 % 2) % 8 / 2 = k := by decide +kernel

theorem inv32 : ∀ a < 280, ∀ k < 2,
    32 * (a / 32) + 8 * ((8 * (a % 8) + 4 * k + a / 8 % 4) % 4) + (8 * (a % 8) + 4 * k + a / 8 % 4) / 8 = a ∧
    (8 * (a % 8) + 4 * k + a / 8 % 4) % 8 / 4 = k := by decide +kernel

theorem cell2 : ∀ i < 280, ∀ e < 23,
    cell 2 (6 * (i / 16) + 2 * (e / 8) + e % 2) (8 * (i % 8) + 2 * (e % 8 / 2) + i / 8 % 2) = (i, e) := by
  decide +kernel

theorem cell3 : ∀ i < 256, ∀ e < 23,
    cell 3 (8 * (4 * (e / 8) + e % 4) + i / 32) (8 * (i % 8) + 4 * (e % 8 / 4) + i / 8 % 4) = (i, e) := by
  decide +kernel

theorem cover16 (P : ℕ → ℕ → Prop) :
    (∀ i < 18, ∀ p < 64, 16 * i + 8 * (p % 2) + p / 8 < 280 → P (16 * i + 8 * (p % 2) + p / 8) (p % 8 / 2)) ↔
      ∀ a < 280, ∀ k < 4, P a k := by
  constructor
  · intro h a ha k hk
    obtain ⟨e, e'⟩ := inv16 a ha k hk
    have := h (a / 16) (by omega) (8 * (a % 8) + 2 * k + a / 8 % 2) (by omega) (by rw [e]; exact ha)
    rwa [e, e'] at this
  · intro h i _ p _ ha
    exact h _ ha _ (by omega)

theorem cover32 (P : ℕ → ℕ → Prop) :
    (∀ i < 9, ∀ p < 64, 32 * i + 8 * (p % 4) + p / 8 < 280 → P (32 * i + 8 * (p % 4) + p / 8) (p % 8 / 4)) ↔
      ∀ a < 280, ∀ k < 2, P a k := by
  constructor
  · intro h a ha k hk
    obtain ⟨e, e'⟩ := inv32 a ha k hk
    have := h (a / 32) (by omega) (8 * (a % 8) + 4 * k + a / 8 % 4) (by omega) (by rw [e]; exact ha)
    rwa [e, e'] at this
  · intro h i _ p _ ha
    exact h _ ha _ (by omega)

theorem cover64 (P : ℕ → Prop) (n m : ℕ) (hm : m ≤ 64 * n) :
    (∀ i < n, ∀ p < 64, 64 * i + p < m → P (64 * i + p)) ↔ ∀ a < m, P a := by
  constructor
  · intro h a ha
    have := h (a / 64) (by omega) (a % 64) (by omega) (by omega)
    rwa [show 64 * (a / 64) + a % 64 = a by omega] at this
  · intro h i _ p _ ha
    exact h _ ha

theorem cell_onto (b : ℕ) (hb : b < 5) (i : ℕ) (hi : i < places (b + 1)) (e : ℕ) (he : e < 23) :
    ∃ n < [105, 105, 108, 102, 92].getD b 0, ∃ p < 64, cell b n p = (i, e) := by
  interval_cases b
  · have hi' : i < 280 := hi
    refine ⟨(24 * i + e) / 64, by show _ < 105; omega, (24 * i + e) % 64, by omega, ?_⟩
    simp only [cell, Prod.mk.injEq]; omega
  · have hi' : i < 280 := hi
    refine ⟨3 * (i / 8) + e / 8, by show _ < 105; omega, 8 * (i % 8) + e % 8, by omega, ?_⟩
    simp only [cell, Prod.mk.injEq]; omega
  · have hi' : i < 280 := hi
    exact ⟨6 * (i / 16) + 2 * (e / 8) + e % 2, by show _ < 108; omega,
      8 * (i % 8) + 2 * (e % 8 / 2) + i / 8 % 2, by omega, cell2 i hi' e he⟩
  · have hi' : i < 272 := hi
    by_cases h : 256 ≤ i
    · refine ⟨96 + 3 * (i / 8 - 32) + e / 8, by show _ < 102; omega, 8 * (i % 8) + e % 8, by omega, ?_⟩
      simp only [cell]
      rw [if_pos (by omega)]
      simp only [Prod.mk.injEq]; omega
    · exact ⟨8 * (4 * (e / 8) + e % 4) + i / 32, by show _ < 102; omega,
        8 * (i % 8) + 4 * (e % 8 / 4) + i / 8 % 4, by omega, cell3 i (by omega) e he⟩
  · have hi' : i < 256 := hi
    refine ⟨i / 64 + 4 * e, by show _ < 92; omega, i % 64, by omega, ?_⟩
    simp only [cell, Prod.mk.injEq]; omega

theorem coverCell (P : ℕ → ℕ → Prop) (b : ℕ) (hb : b < 5) :
    (∀ n < [105, 105, 108, 102, 92].getD b 0, ∀ p < 64,
      (cell b n p).1 < places (b + 1) ∧ (cell b n p).2 < 23 → P (cell b n p).1 (cell b n p).2) ↔
      ∀ i < places (b + 1), ∀ e < 23, P i e := by
  constructor
  · intro h i hi e he
    obtain ⟨n, hn, p, hp, hc⟩ := cell_onto b hb i hi e he
    have := h n hn p hp
    rw [hc] at this
    exact this ⟨hi, he⟩
  · intro h n _ p _ hv
    exact h _ hv.1 _ hv.2

theorem flat_ok (z : ℕ → W) (n : ℕ) (g : ℕ → List AndW) :
    (∀ x ∈ (List.range n).flatMap g, x.Ok z) ↔ ∀ j < n, ∀ x ∈ g j, x.Ok z := by
  simp only [List.mem_flatMap, List.mem_range, forall_exists_index, and_imp]
  exact ⟨fun h j hj x hx => h x j hj hx, fun h x j hj hx => h j hj x hx⟩

end Aggregate.Circuit.Unregistered.Rows

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Unregistered.Rows

theorem rows_iff : RowsIff := by
  intro z
  have hrows : blockCirc.genRows = pairUp blockAnds := rfl
  rw [hrows, pairUp_ok]
  unfold blockAnds
  simp only [List.forall_mem_append, flat_ok, group_ok, only_ok]
  have h1 := cover8 fun a k => (c1 a k).Ok (bitOf z)
  have h2 := cover8 fun a k => (c2 a k).Ok (bitOf z)
  have h3 := cover16 fun a k => (c3 a k).Ok (bitOf z)
  have h4 := cover32 fun a k => (c4 a k).Ok (bitOf z)
  have h5 := fun j => cover64 (fun a => (cCnt j a).Ok (bitOf z)) 5 280 (by norm_num)
  have h8 := fun b => cover64 (fun i => (cTk b i).Ok (bitOf z)) ((takers b + 63) / 64) (takers b) (by omega)
  have h9 := fun b hb => coverCell (fun i e => (cVal b i e).Ok (bitOf z)) b hb
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩
    exact ⟨h1.1 a1, h2.1 a2, h3.1 a3, h4.1 a4, fun j hj => (h5 j).1 (a5 j hj), a6 0 (by norm_num) 0 (by norm_num) rfl,
      fun j hj => a7 0 (by norm_num) j (by omega) hj, fun b hb => (h8 b).1 (a8 b hb), fun b hb => (h9 b hb).1 (a9 b hb)⟩
  · intro s
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1.2 s.l1, h2.2 s.l2⟩, h3.2 s.l3⟩, h4.2 s.l4⟩, fun j hj => (h5 j).2 (s.cnt j hj)⟩,
      fun _ _ _ _ _ => s.high⟩, fun _ _ p _ hp => s.low p hp⟩, fun b hb => (h8 b).2 (s.tk b hb)⟩,
      fun b hb => (h9 b hb).2 (s.val b hb)⟩

end Aggregate.Circuit.Unregistered
