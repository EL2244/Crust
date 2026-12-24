import GyreHelped.Engine.Proof.Deal.Moves
/-! # A move of random sharings alone

The shift of `Deal.Moves` with no move of covers, written so that it does not read the counts of the dealing: it moves every
random sharing that a receiver extracts, and, when the dealing deals each moved sharing, it keeps what a dealer sends and every
cover. -/
noncomputable section
namespace GyreHelped.Engine.Luck.Hide
open Classical Finset Function Common Polynomial Deal

variable {g : Geometry} {Ch D : Finset (Fin g.M)} {Δ : ℕ → Fq[X]} {B : ℕ}

/-- The shift of the streams between honest helpers that moves the extracted random sharings by `Δ`, with the dealers `D`. -/
def rshift (g : Geometry) (Ch D : Finset (Fin g.M)) (Δ : ℕ → Fq[X]) : Streams g.M := fun i j x =>
  if i ∈ Ch ∨ j ∈ Ch then 0
  else if (Nat.unpair x).1 = 0 then (comb D #D Δ i (Nat.unpair x).2).eval (helperPt j)
  else if (Nat.unpair x).1 = 2 ∧ j ∉ seeded g i then -(comb D #D Δ i (Nat.unpair x).2).eval (helperPt j)
  else 0
/-- The premises: `M - h` honest dealers, and moves of degree at most `D₀` that vanish at the corrupt helpers and from place `B` on. -/
structure Fair (g : Geometry) (Ch D : Finset (Fin g.M)) (Δ : ℕ → Fq[X]) (B : ℕ) : Prop where
  (ok : g.Ok) (card : #D = g.M - g.h) (honest : ∀ i ∈ D, i ∉ Ch) (deg : ∀ x, (Δ x).natDegree ≤ g.D₀)
  (zero : ∀ x, ∀ j ∈ Ch, (Δ x).eval (helperPt j) = 0) (small : ∀ x, B ≤ x → Δ x = 0)

theorem rshift_bad {i j : Fin g.M} (h : i ∈ Ch ∨ j ∈ Ch) (x : ℕ) : rshift g Ch D Δ i j x = 0 := if_pos h
namespace Fair
variable (h : Fair g Ch D Δ B)
include h
theorem eval_bad {i j : Fin g.M} (hb : i ∈ Ch ∨ j ∈ Ch) (u : ℕ) : (comb D #D Δ i u).eval (helperPt j) = 0 := by
  rcases hb with hb | hb
  · rw [comb_out fun hi => h.honest i hi hb, eval_zero]
  · rw [comb_eval]; exact comb_eq_zero D _ (fun x => h.zero x j hb) i u
theorem comb_small (i : Fin g.M) {u : ℕ} (hu : dealings g B ≤ u) : comb D #D Δ i u = 0 := by
  have hf := ok_facts h.ok
  have hn : 0 < g.M - g.h := by omega
  have : B ≤ u * #D := by
    rw [h.card]
    have h1 := Nat.div_add_mod (B + (g.M - g.h) - 1) (g.M - g.h)
    have h2 := Nat.mod_lt (B + (g.M - g.h) - 1) hn
    have h3 := Nat.mul_le_mul_left (g.M - g.h) hu
    unfold dealings at h3
    rw [mul_comm]; omega
  unfold comb
  split_ifs
  · exact sum_eq_zero fun o _ => by rw [h.small _ (by omega), smul_zero]
  · rfl
theorem random (i j : Fin g.M) (u : ℕ) : rshift g Ch D Δ i j (place .random u) = (comb D #D Δ i u).eval (helperPt j) := by
  by_cases hb : i ∈ Ch ∨ j ∈ Ch
  · rw [rshift_bad hb, h.eval_bad hb]
  · simp [rshift, hb, place, Use.tag]
theorem pad (i j : Fin g.M) (u : ℕ) :
    rshift g Ch D Δ i j (place .pad u) = if j ∈ seeded g i then 0 else -(comb D #D Δ i u).eval (helperPt j) := by
  by_cases hb : i ∈ Ch ∨ j ∈ Ch
  · rw [rshift_bad hb, h.eval_bad hb]; simp
  · simp [rshift, hb, place, Use.tag]
omit h in
theorem cover (i j : Fin g.M) (u : ℕ) : rshift g Ch D Δ i j (place .cover u) = 0 := by simp [rshift, place, Use.tag]
/-- The shift is zero at large places. -/
theorem far (hB : B ≤ 2 ^ 24) (i j : Fin g.M) {x : ℕ} (hx : 2 ^ 60 ≤ x) : rshift g Ch D Δ i j x = 0 := by
  have hf := ok_facts h.ok
  have hd : dealings g B ≤ B + 1024 := (Nat.div_le_self _ _).trans (by omega)
  have big (h1 : (Nat.unpair x).1 ≤ 2) : comb D #D Δ i (Nat.unpair x).2 = 0 := h.comb_small i (by
    by_contra hlt
    have h2 := Nat.pair_lt_max_add_one_sq (Nat.unpair x).1 (Nat.unpair x).2
    rw [Nat.pair_unpair] at h2
    have h3 : max (Nat.unpair x).1 (Nat.unpair x).2 + 1 ≤ 2 ^ 30 := by omega
    have h4 := Nat.pow_le_pow_left h3 2
    omega)
  unfold rshift
  split_ifs with h1 h2 h3
  · rfl
  · rw [big (by omega), eval_zero]
  · rw [big (by omega), eval_zero, neg_zero]
  · rfl
theorem randomPoly_eq (st : Streams g.M) (i : Fin g.M) (u : ℕ) :
    randomPoly g (st + rshift g Ch D Δ) i u = randomPoly g st i u + comb D #D Δ i u := by
  unfold randomPoly
  rw [show (fun j => (st + rshift g Ch D Δ) i j (place .random u)) =
      (fun j => st i j (place .random u)) + (fun j => rshift g Ch D Δ i j (place .random u)) from rfl, map_add]
  congr 1
  exact interpolate_eq_of_agree _ _ (helper_inj (hM h.ok)).injOn _
    (degree_lt_of_natDegree_le (natDegree_comb D _ h.deg i u) (by rw [card_seeded h.ok]; omega)) fun j _ => h.random i j u
omit h in
theorem coverPoly_eq (st : Streams g.M) (i : Fin g.M) (u : ℕ) : coverPoly g (st + rshift g Ch D Δ) i u = coverPoly g st i u := by
  simp only [coverPoly, Pi.add_apply, cover, add_zero]
/-- Every extracted random sharing moves by `Δ` at the receiver's point. -/
theorem tape_eq (st : Streams g.M) (got : Fin g.M → List Fq) (j : Fin g.M) (x : ℕ) :
    tape g (st + rshift g Ch D Δ) got j x = tape g st got j x + (Δ x).eval (helperPt j) := by
  have hf := ok_facts h.ok
  have e (i : Fin g.M) (u : ℕ) : takenRandom g (st + rshift g Ch D Δ) i j (got i) u =
      takenRandom g st i j (got i) u + (comb D #D Δ i u).eval (helperPt j) := by
    unfold takenRandom
    split_ifs with h1 h2
    · rw [h.randomPoly_eq, eval_add]
    · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, h.random]
    · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, h.pad, if_neg h2]; ring
  have ho : x % (g.M - g.h) < #D := by rw [h.card]; exact Nat.mod_lt _ (by omega)
  have hx : x / (g.M - g.h) * #D + x % (g.M - g.h) = x := by rw [h.card]; exact Nat.div_add_mod' x _
  simp only [tape, extract_eq, e, mul_add, sum_add_distrib]
  rw [sum_mul_eval_comb (hM h.ok) D Δ _ ho, hx]
/-- No cover moves. -/
theorem covers_eq {c : Count} (hc : B ≤ c.random) (st : Streams g.M) (got : Fin g.M → List Fq) (j : Fin g.M) :
    covers g c (st + rshift g Ch D Δ) got j = covers g c st got j := by
  have hd : dealings g B ≤ dealings g c.random := Nat.div_le_div_right (by omega)
  unfold covers
  congr 1
  funext i u
  unfold takenCover
  simp only [coverPoly_eq, Pi.add_apply, cover, add_zero, h.pad]
  split_ifs with h1 h2 h3
  · rfl
  · rw [add_zero]
  · rw [h.comb_small i (by omega), eval_zero, neg_zero, add_zero]
  · rfl
/-- What a dealer sends stays. -/
theorem sent_eq {c : Count} (hc : B ≤ c.random) (st : Streams g.M) (i j : Fin g.M) :
    sent g c (st + rshift g Ch D Δ) i j = sent g c st i j := by
  have hd : dealings g B ≤ dealings g c.random := Nat.div_le_div_right (by omega)
  by_cases hij : i = j
  · simp [sent, hij]
  rw [sent_eq_map c _ hij, sent_eq_map c _ hij]
  refine List.map_congr_left fun n _ => ?_
  simp only [sentVal, h.randomPoly_eq, coverPoly_eq, Pi.add_apply, h.pad, eval_add]
  by_cases hs : j ∈ seeded g i
  · simp [hs]
  · by_cases hn : n < dealings g c.random
    · simp only [hs, hn, not_false_eq_true, and_self, if_true, if_false]; ring
    · simp [hs, hn, h.comb_small i (show dealings g B ≤ n by omega)]
end Fair
end GyreHelped.Engine.Luck.Hide
