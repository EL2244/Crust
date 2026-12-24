import Refine.GlazeLasting.Proof.Coin.Base
import Glaze.Lasting.Proof.Lane
/-! # Roots and places -/
noncomputable section
namespace Refine.GlazeLasting.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical
open Glaze (F Four Runs Flow cshake stream firstKept draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Coin (Has word_zero word_one)

open _root_.Glaze.Lasting (root)

theorem no_square_spec {a : U64} {x : F} (h : Word a x) : claims.no_square a ⦃ r => (r = true ↔ ¬ IsSquare x) ⦄ := by
  unfold claims.no_square
  step with Coin.fp_ne h word_zero as ⟨b, hb⟩
  by_cases z : x ≠ 0
  · rw [if_pos (hb.2 z)]
    step with Refine.Moulin.inverse_root_spec a h.okp.1 as ⟨o, ho, _⟩
    rw [h.okp.2, Refine.Moulin.invRootOf] at ho
    cases o <;> by_cases c : IsSquare x <;> simp_all [core.option.Option.is_none]
  · rw [if_neg fun e => z (hb.1 e)]
    simp [not_not.1 z]
theorem root_unique {y z : F} (e : y ^ 2 = z ^ 2) (hy : 2 * y.val < Moulin.P) (hz : 2 * z.val < Moulin.P) : y = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with c | c
  · exact c
  · by_cases z0 : z = 0
    · simp [c, z0]
    · rw [c, ZMod.neg_val, if_neg z0] at hy
      have : Moulin.P % 2 = 1 := by decide
      omega
theorem root_low {x : F} (hx : IsSquare x) : root x ^ 2 = x ∧ 2 * (root x).val < Moulin.P := by
  have e := Glaze.Lasting.root_sq Glaze.Lasting.seven_no_square hx
  refine ⟨e, ?_⟩
  unfold root at *
  split
  · rename_i c; exact c.choose_spec.2
  · decide
theorem root_of_not {x : F} (hx : ¬ IsSquare x) : root x = 0 := dif_neg fun ⟨y, e, _⟩ => hx ⟨y, by rw [← e, sq]⟩
theorem root_zero : root (0 : F) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (root_low IsSquare.zero).1
theorem sqrtLow_eq {x : F} (hx : IsSquare x) : Moulin.Proof.sqrtLow x = root x := by
  have r := root_low hx
  have s := epsilon_spec (p := fun s : F => 2 * s.val < Moulin.P ∧ s * s = x) ⟨root x, r.2, by rw [← sq, r.1]⟩
  exact root_unique (by rw [r.1, sq]; exact s.2) s.1 r.2
theorem root_spec {a : U64} {x : F} (h : Word a x) : claims.root a ⦃ r => Word r (root x) ⦄ := by
  unfold claims.root
  step with Refine.Moulin.inverse_root_spec a h.okp.1 as ⟨o, ho, ok⟩
  rw [h.okp.2, Refine.Moulin.invRootOf] at ho
  cases o with
  | none =>
    refine (spec_ok _).2 (Coin.Word.congr word_zero ?_)
    by_cases z : x = 0
    · rw [z, root_zero]
    · exact (root_of_not fun c => by simp [z, c] at ho).symm
  | some u =>
    split at ho
    · rename_i c
      have e : Refine.Moulin.fpOf u = (root x)⁻¹ := by rw [← sqrtLow_eq c.2]; simpa using ho
      refine spec_mono (MoulinUnaided.fp_mul (MoulinUnaided.Word.ofp ⟨ok u rfl, e⟩) h) fun r hr => Coin.Word.congr hr ?_
      have r := (root_low c.2).1
      have : root x ≠ 0 := fun z => c.1 (by rw [← r, z]; simp)
      rw [inv_mul_eq_iff_eq_mul₀ this, ← sq, r]
    · cases ho

/-- The place of atom s, where p names the masks whose factor is no square. -/
def placeOf (ns nm : ℕ) (p : ℕ → Prop) (s : ℕ) : ℕ :=
  if ns ≤ s ∧ p (s - ns) then Nat.count p (s - ns) else Nat.count p nm + Nat.count (fun s => ¬ (ns ≤ s ∧ p (s - ns))) s
theorem places_spec {l L} (h : LayoutIs l L) (odd : Slice Bool) (p : ℕ → Prop) (hl : odd.val.length = L.masks) (hp : ∀ j < L.masks, odd.val[j]! = true ↔ p j) :
    claims.places l odd ⦃ v => v.val.length = L.squares ∧ ∀ s < L.squares, v.val[s]!.val = placeOf L.sources L.masks p s ⦄ := by
  have hq := h.fits.squares_le
  have sq : L.squares = L.sources + L.masks := rfl
  have big := usize_big
  have top : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  unfold claims.places claims.places_loop0 claims.places_loop1
  step with Coin.sources_spec h as ⟨ns, hns⟩
  step with Coin.squares_spec h as ⟨nq, hnq⟩
  step as ⟨v0, hv0, _⟩
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec Usize × Usize) => x.1.val.length = L.squares ∧ x.2.val = Nat.count p k ∧
      ∀ s < L.squares, x.1.val[s]!.val = if L.sources ≤ s ∧ p (s - L.sources) ∧ s - L.sources < k then Nat.count p (s - L.sources) else Usize.max)
      (fun x => x.1.val.length = L.squares ∧ x.2.val = Nat.count p L.masks ∧
      ∀ s < L.squares, x.1.val[s]!.val = if L.sources ≤ s ∧ p (s - L.sources) then Nat.count p (s - L.sources) else Usize.max) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · refine ⟨by simp [hv0, hnq], by simp, fun s hs => ?_⟩
    simp [hv0, hnq, hs, top]
  · rintro j it it' ⟨v, next⟩ hj e ⟨h1, h2, h3⟩
    have hj : j.val < L.masks := by simpa [hl] using hj
    have := Nat.count_le (p := p) (n := j.val)
    simp only [claims.places_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    step as ⟨b, hb⟩
    have hb' : b = true ↔ p j.val := by rw [← hp j hj, hb, getElem!_pos _ _ (by omega)]
    by_cases c : p j.val
    · rw [if_pos (hb'.2 c)]
      step as ⟨i, hi⟩
      step as ⟨_, back, _, hback⟩
      step as ⟨n1, hn1⟩
      refine ⟨_, rfl, by simp [hback, h1], by rw [Nat.count_succ, if_pos c]; dsimp only; omega, fun s hs => ?_⟩
      rw [hback]
      by_cases es : s = i.val
      · subst es; rw [if_pos ⟨by omega, by rwa [show i.val - L.sources = j.val by omega], by omega⟩, show i.val - L.sources = j.val by omega, ← h2]
        simp [h1, hs]
      · have := h3 s hs
        simp only [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm es)] at this ⊢
        rw [this]
        exact if_congr ⟨fun x => ⟨x.1, x.2.1, by omega⟩, fun x => ⟨x.1, x.2.1, by omega⟩⟩ rfl rfl
    · rw [if_neg fun x => c (hb'.1 x)]
      refine (spec_ok _).2 ⟨_, rfl, h1, by rw [Nat.count_succ, if_neg c]; omega, fun s hs => ?_⟩
      rw [h3 s hs]
      refine if_congr ⟨fun x => ⟨x.1, x.2.1, by omega⟩, fun x => ⟨x.1, x.2.1, ?_⟩⟩ rfl rfl
      by_contra n
      exact c (by rw [show j.val = s - L.sources by omega]; exact x.2.1)
  · rintro it it' ⟨v, next⟩ e ⟨h1, h2, h3⟩
    simp only [claims.places_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    have : odd.len.val = L.masks := by simpa using hl
    rw [this] at h2 h3
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun s hs => ?_⟩
    rw [h3 s hs]
    exact if_congr ⟨fun x => ⟨x.1, x.2.1⟩, fun x => ⟨x.1, x.2, by omega⟩⟩ rfl rfl
  rintro ⟨v, next⟩ ⟨g1, g2, g3⟩
  have cm := Nat.count_le (p := p) (n := L.masks)
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize × Usize) => x.1.val.length = L.squares ∧
      x.2.val = Nat.count p L.masks + Nat.count (fun s => ¬ (L.sources ≤ s ∧ p (s - L.sources))) k ∧
      ∀ s < L.squares, x.1.val[s]!.val = if s < k then placeOf L.sources L.masks p s else v.val[s]!.val) _ _ _ _ (by simp) ⟨g1, by simpa using g2, by simp⟩ ?_ ?_
  · rintro j it it' ⟨w, next⟩ hj e ⟨h1, h2, h3⟩
    have hj : j.val < L.squares := by simpa [g1] using hj
    have := Nat.count_le (p := fun s => ¬ (L.sources ≤ s ∧ p (s - L.sources))) (n := j.val)
    have := Nat.count_le (p := p) (n := j.val - L.sources)
    simp only [claims.places_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    step as ⟨i, hi⟩
    have hi' : i.val = if L.sources ≤ j.val ∧ p (j.val - L.sources) then Nat.count p (j.val - L.sources) else Usize.max := by
      rw [← g3 j hj, hi, ← getElem!_pos w.val _ (by omega), h3 j hj, if_neg (lt_irrefl _)]
    by_cases c : L.sources ≤ j.val ∧ p (j.val - L.sources)
    · rw [if_pos c] at hi'
      rw [if_neg fun x => by rw [x, top] at hi'; omega]
      refine (spec_ok _).2 ⟨_, rfl, h1, by rw [Nat.count_succ, if_neg (not_not.2 c)]; omega, fun s hs => ?_⟩
      rw [h3 s hs]
      by_cases es : s = j.val
      · subst es; rw [if_neg (lt_irrefl _), if_pos (by omega), g3 _ hs, placeOf, if_pos c, if_pos c]
      · exact if_congr (by omega) rfl rfl
    · rw [if_neg c] at hi'
      rw [if_pos (UScalar.eq_of_val_eq (hi'.trans top.symm))]
      step as ⟨_, back, _, hback⟩
      step as ⟨n1, hn1⟩
      refine ⟨_, rfl, by simp [hback, h1], by rw [Nat.count_succ, if_pos c]; dsimp only; omega, fun s hs => ?_⟩
      rw [hback]
      by_cases es : s = j.val
      · subst es; rw [if_pos (by omega), placeOf, if_neg c, ← h2]
        simp [h1, hs]
      · have := h3 s hs
        simp only [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm es)] at this ⊢
        rw [this]
        exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨w, next⟩ e ⟨h1, h2, h3⟩
    simp only [claims.places_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    refine (spec_ok _).2 ⟨_, rfl, h1, fun s hs => ?_⟩
    rw [h3 s hs, if_pos (by simpa [g1] using hs)]

end Refine.GlazeLasting.Lanes
