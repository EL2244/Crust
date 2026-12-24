-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.RedrawHide`.
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgPlan
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawRead
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeForms
import MoulinHelped.Adaptive.Static.Proof.Redraw.SwapBase
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Redraw
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {V V' : Dealt} {δ : Bool → Vals}

theorem div_mod_of {w a r : ℕ} (hr : r < w) : (w * a + r) / w = a ∧ (w * a + r) % w = r :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
theorem le_mul_per {n c : ℕ} (hc : 0 < c) : n ≤ c * ceilDiv n c := by
  have := Nat.div_add_mod (n + c - 1) c; have := Nat.mod_lt (n + c - 1) hc; rw [ceilDiv]; omega
theorem live_lt (h3 : Test t γ 3) {τ : ℕ} (h : τ < t.attempts) : candidateOf t (γ 3) τ < t.candidates ∧ candidateOf t (γ 3) τ ∉ (γ 3).audited := by
  have len := lives_length (t := t) (r := γ 3) (by simpa [Test] using h3)
  exact mem_lives.1 (by rw [live_eq, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
variable (hS : Sized t)
include hS
theorem mixAt_parts (p : ℕ) : mixAt t p / width t = polysPerUnit t * (p / polysPerUnit t / width t) + p % polysPerUnit t ∧ mixAt t p % width t = p / polysPerUnit t % width t :=
  div_mod_of (Nat.mod_lt _ (width_pos hS))
theorem mixAt_unit (p e : ℕ) : mixAt t (p - p % polysPerUnit t + e % polysPerUnit t) = width t * (polysPerUnit t * (p / polysPerUnit t / width t) + e % polysPerUnit t) + p / polysPerUnit t % width t := by
  have e' : p - p % polysPerUnit t + e % polysPerUnit t = polysPerUnit t * (p / polysPerUnit t) + e % polysPerUnit t := by have := Nat.div_add_mod p (polysPerUnit t); omega
  have := div_mod_of (a := p / polysPerUnit t) (Nat.mod_lt e (c_pos hS))
  rw [mixAt, e', this.1, this.2]
theorem tieMove_mix {p : ℕ} (hp : p < polysPerVector t) (s : ℕ) : tieMove t δ s (mixAt t p) =
    unmix (fun e => (δ false (t.slots * mixAt t (p - p % polysPerUnit t + e % polysPerUnit t) + e / polysPerUnit t)).1) (polysPerUnit t * s + p % polysPerUnit t) := by
  have lt : mixAt t p / width t < mixing t := (Nat.div_lt_iff_lt_mul (width_pos hS)).2 (by
    have := mixAt_lt hS hp; rwa [rest, if_neg Bool.false_ne_true, mul_comm] at this)
  have m := (div_mod_of (a := p / polysPerUnit t / width t) (Nat.mod_lt p (c_pos hS))).2
  rw [tieMove, if_pos lt]
  simp only [(mixAt_parts hS p).1, (mixAt_parts hS p).2, m, Nat.add_sub_cancel, mixAt_unit hS]
theorem tieMove_tied {x : ℕ} (hx : x < width t * tied t) (s : ℕ) : tieMove t δ s (width t * mixing t + x) = (δ true (tieAt t x s)).1 := by
  have e : (width t * mixing t + x) / width t = mixing t + x / width t := Nat.mul_add_div (width_pos hS) _ _
  have : x / width t < tied t := (Nat.div_lt_iff_lt_mul (width_pos hS)).2 (by rwa [mul_comm])
  simp only [tieMove, e, Nat.add_sub_cancel_left]
  rw [if_neg (by simp), if_pos (by omega)]
theorem tieMove_zero {n : ℕ} (hn : width t * (mixing t + tied t) ≤ n) (s : ℕ) : tieMove t δ s n = 0 := by
  have : mixing t + tied t ≤ n / width t := (Nat.le_div_iff_mul_le (width_pos hS)).2 (by rwa [mul_comm])
  simp only [tieMove]
  rw [if_neg (by omega), if_neg (by omega)]
theorem tied_le : 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t ≤ width t * tied t := le_mul_per (width_pos hS)
theorem tieAt_lt {x s : ℕ} (hx : x < width t * tied t) (hs : s < t.slots) : tieAt t x s < rest t true := by
  have hw := width_pos hS
  have g : x / width t + 1 ≤ tied t := (Nat.div_lt_iff_lt_mul hw).2 (by rwa [mul_comm])
  have a : t.slots * (x / width t) + s + 1 ≤ t.slots * tied t := by have := Nat.mul_le_mul_left t.slots g; rw [mul_add] at this; omega
  have := Nat.mul_le_mul_left (width t) a; have := Nat.mod_lt x hw
  simp only [tieAt, rest, if_true]
  rw [mul_add _ _ 1] at *; omega
theorem tieAt_inj {x s x' s' : ℕ} (hs : s < t.slots) (hs' : s' < t.slots) (h : tieAt t x s = tieAt t x' s') : x = x' ∧ s = s' := by
  have hw := width_pos hS
  have a := div_mod_of (a := t.slots * (x / width t) + s) (Nat.mod_lt x hw)
  have a' := div_mod_of (a := t.slots * (x' / width t) + s') (Nat.mod_lt x' hw)
  simp only [tieAt] at h
  rw [h] at a
  have e := a.1.symm.trans a'.1; have r := a.2.symm.trans a'.2
  have b := div_mod_of (a := x / width t) hs; have b' := div_mod_of (a := x' / width t) hs'
  rw [e] at b
  have := Nat.div_add_mod x (width t); have := Nat.div_add_mod x' (width t)
  exact ⟨by rw [b.1.symm.trans b'.1] at *; omega, b.2.symm.trans b'.2⟩
theorem tiedOf_six (h3 : Test t γ 3) {p : ℕ} (hp : p < polysPerVector t) : tiedOf t (γ 3) 6 p < 11 * polysPerUnit t * t.candidates := by
  have hc : 0 < 11 * polysPerUnit t := by have := c_pos hS; omega
  have l := (live_lt h3 ((Nat.div_lt_iff_lt_mul hc).2 (by rwa [polysPerVector, mul_comm] at hp))).1
  have := Nat.mul_le_mul_left (11 * polysPerUnit t) (show _ + 1 ≤ _ from l); have := Nat.mod_lt p hc
  simp only [tiedOf, if_true]
  rw [mul_add] at *; omega

omit hS in
theorem coverOf_cases (r : Broadcast G) (n j : ℕ) : coverOf t r n j = if n = 5 ∧ j < polysPerVector t then mixAt t j
    else if n = 6 ∧ j < polysPerVector t ∨ n = 11 ∧ 2 * attemptGroups t ≤ j then width t * mixing t + tiedOf t r n j
    else width t * (mixing t + tied t) + start t n + j - ahead t n := by
  unfold coverOf ahead
  by_cases h5 : n = 5 <;> by_cases h6 : n = 6 <;> by_cases hj : j < polysPerVector t <;> simp [h5, h6, hj]
structure Step (t : Task G) (δ : Bool → Vals) (V V' : Dealt) : Prop where
  plain : ∀ n, (count t false).1 ≤ n / t.slots → V' false n = V false n
  kept : ∀ n, (count t true).1 ≤ n → V' true n = V true n
  mixing : ∀ n, n / t.slots < rest t false → (δ false n).1 = V' false n - V false n
  tied : ∀ n < rest t true, (δ true n).1 = V' true n - V true n
omit hS in
theorem Step.given (h : Step t δ V V') (b : Bool) {n : ℕ} (hn : 3 ≤ n) (g : ℕ) {s : ℕ} (hs : s < t.slots) :
    Packed.given t b n g (atSlot t V' s) = Packed.given t b n g (atSlot t V s) := by
  have := count_le_place (t := t) b hn
  cases b
  · exact h.plain _ (by rw [(slot_div hs _).1]; omega)
  · exact h.kept _ (by omega)
omit hS in
theorem unmix_sub (x x' : ℕ → Moulin.Fp) (p : ℕ) : unmix x' p - unmix x p = unmix (fun e => x' e - x e) p := by
  simp only [unmix, mix]
  split_ifs
  · rw [← smul_sub, ← sum_sub_distrib]; simp only [smul_sub]
  · rfl
theorem hides (sh : Shaped t γ) (h3 : Test t γ 3) (h : Step t δ V V') (r : Rooted t V) (m : Masked t γ V) (g : Good t γ V)
    (r' : Rooted t V') (m' : Masked t γ V') (g' : Good t γ V') {n j : ℕ} (hn : n ∈ Icc 3 11) {x : SlotRelation}
    (hx : (showsAt t (γ 3) n)[j]? = some x) {s : ℕ} (hs : s < t.slots) :
    onPoints (read (atSlot t V' s)) (x.pairs, x.l) - onPoints (read (atSlot t V s)) (x.pairs, x.l) =
      tieMove t δ s (coverOf t (γ 3) n j) := by
  have lt : j < openedIn t n := sh.lengths.1 n hn ▸ (List.getElem?_eq_some_iff.1 hx).1
  have tl := tied_le hS
  rw [mem_Icc] at hn
  rw [coverOf_cases]
  by_cases n3 : n = 3
  · subst n3
    simp only [showsAt, if_true, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨le, rfl⟩ := List.getElem?_eq_some_iff.1 he
    rw [List.length_range] at le
    have a := (r j le s hs).1; have a' := (r' j le s hs).1
    have β : betaAt t V' j s = betaAt t V j s := h.given false le_rfl j hs
    rw [if_neg (by omega), if_neg (by omega), tieMove_zero hS (by simp [ahead])]
    simp only [onPoints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.getElem_range, read]
    rw [β] at a'
    simp only [aAt] at a a'
    change _ + 0 + 0 - (_ + 0 + 0) = 0
    linear_combination a' - a
  by_cases n11 : n = 11
  · subst n11
    simp only [showsAt, if_neg n3, lt_irrefl, if_false, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have tr (W : Dealt) : onPoints (read (atSlot t W s)) (z.pairs, z.v) = truthAt t W 11 j s := by rw [truthAt, hz]; rfl
    rw [tr, tr, if_neg (by omega)]
    by_cases lo : j < 2 * attemptGroups t
    · rw [if_neg (by omega), tieMove_zero hS (by simp [ahead]; omega), g j lo s hs, g' j lo s hs, sub_self]
    · obtain ⟨e, rfl⟩ : ∃ e, j = 2 * attemptGroups t + e := ⟨j - 2 * attemptGroups t, by omega⟩
      rw [shown_11] at lt
      have x : tiedOf t (γ 3) 11 (2 * attemptGroups t + e) < width t * tied t := by simp only [tiedOf]; rw [if_neg (by omega)]; omega
      rw [if_pos (.inr ⟨rfl, by omega⟩), tieMove_tied hS x, m.ties e (by omega) s hs, m'.ties e (by omega) s hs,
        h.tied _ (tieAt_lt hS x hs)]
      simp only [got, if_neg lo]
      change atSlot t V' s true _ + _ * 1 - (atSlot t V s true _ + _ * 1) = _
      exact add_sub_add_right_eq_sub _ _ _
  simp only [showsAt, if_neg n3, if_pos (by omega : n < 11), less] at hx
  have len : (leading t (γ 3) n).length = ahead t n := by simp [leading]
  by_cases lo : j < ahead t n
  · rw [List.getElem?_append_left (by omega)] at hx
    have ld (W : Dealt) : onPoints (read (atSlot t W s)) (x.pairs, x.l) = leadAt t γ W n j s := by rw [leadAt, hx]; rfl
    have jB : j < polysPerVector t := by unfold ahead at lo; split_ifs at lo <;> omega
    rw [ld, ld]
    by_cases n5 : n = 5
    · subst n5
      rw [if_pos ⟨rfl, jB⟩, tieMove_mix hS jB, m.mixed j jB s hs, m'.mixed j jB s hs, unmix_sub]
      refine unmix_congr (m := polysPerUnit t * t.slots) hS.units.1 ?_ fun e he => ?_
      · have : polysPerUnit t * (s + 1) ≤ polysPerUnit t * t.slots := Nat.mul_le_mul_left _ hs
        have := Nat.mod_lt j (c_pos hS)
        rw [mul_add] at *; omega
      · have es : e / polysPerUnit t < t.slots := (Nat.div_lt_iff_lt_mul (c_pos hS)).2 (by rwa [mul_comm])
        have gv := h.given false (n := 5) (by omega) (j - j % polysPerUnit t + e % polysPerUnit t) es
        rw [h.mixing _ (by rw [(slot_div es _).1]; exact mixAt_lt hS (unit_lt hS jB e))]
        change _ + given t false 5 _ _ - (_ + given t false 5 _ _) = _
        rw [gv]; exact add_sub_add_right_eq_sub _ _ _
    · obtain rfl : n = 6 := by unfold ahead at lo; split_ifs at lo <;> omega
      have x := (tiedOf_six hS h3 jB).trans_le ((Nat.le_add_right _ _).trans tl)
      rw [if_neg (by omega), if_pos (.inl ⟨rfl, jB⟩), tieMove_tied hS x, m.nx j jB s hs, m'.nx j jB s hs, h.tied _ (tieAt_lt hS x hs)]
      have gv := h.given true (n := 6) (by omega) (t.slots * j + s) hs
      change _ + given t true 6 _ _ - (_ + given t true 6 _ _) = _
      rw [gv]; exact add_sub_add_right_eq_sub _ _ _
  · rw [List.getElem?_append_right (by omega), len] at hx
    simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff, Function.comp, zero_add] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have jz : j - ahead t n < zeroed t n := by rw [openedIn, if_neg n11] at lt; omega
    have tr (W : Dealt) (hW : Masked t γ W) : onPoints (read (atSlot t W s)) (z.pairs, z.v - plainValue t (start t n + (j - ahead t n))) =
        given t false n (if n = 5 then polysPerVector t + (j - ahead t n) else j - ahead t n) (atSlot t W s) := by
      have e := hW.masked n (mem_Icc.2 ⟨by omega, by omega⟩) _ jz s hs
      rw [truthAt, hz] at e
      simp only [Option.elim, Relation.truth, onPoints, read, out, AffineMap.coe_add, AffineMap.coe_sub, Pi.add_apply, Pi.sub_apply] at e ⊢
      linear_combination e
    have aB : ∀ m, n = m → m = 5 ∨ m = 6 → ¬ j < polysPerVector t := fun m e hm => by subst e; simpa [ahead, hm] using lo
    rw [tr V m, tr V' m', h.given false (by omega) _ hs, sub_self, if_neg fun e => aB 5 e.1 (.inl rfl) e.2,
      if_neg fun e => e.elim (fun e => aB 6 e.1 (.inr rfl) e.2) fun e => n11 e.1, tieMove_zero hS (by omega)]
theorem idle (r : Broadcast G) (hp : ∀ n, n / t.slots < rest t false → ¬ Free t r false n → (δ false n).1 = 0)
    (hk : ∀ n < rest t true, ¬ Free t r true n → (δ true n).1 = 0) {n : ℕ}
    (h : ∀ f ∈ Icc 3 11, ∀ j < openedIn t f, coverOf t r f j ≠ n) {s : ℕ} (hs : s < t.slots) : tieMove t δ s n = 0 := by
  have hw := width_pos hS; have hc := c_pos hS
  by_cases h1 : n < width t * mixing t
  · let p := polysPerUnit t * (width t * (n / width t / polysPerUnit t) + n % width t) + n / width t % polysPerUnit t
    have pp := div_mod_of (a := width t * (n / width t / polysPerUnit t) + n % width t) (Nat.mod_lt (n / width t) hc)
    have uu := div_mod_of (a := n / width t / polysPerUnit t) (Nat.mod_lt n hw)
    have e : mixAt t p = n := by
      simp only [mixAt, p, pp.1, pp.2, uu.1, uu.2, Nat.div_add_mod]
    have hB : polysPerVector t ≤ p := not_lt.1 fun lt => h 5 (by simp) p (by rw [shown_5]; omega) (by rw [coverOf_cases, if_pos ⟨rfl, lt⟩, e])
    have g : n / width t < mixing t := (Nat.div_lt_iff_lt_mul hw).2 (by rwa [mul_comm])
    simp only [tieMove, if_pos g]
    refine (unmix_congr (x := 0) (m := polysPerUnit t * t.slots) hS.units.1 ?_ fun e' he => ?_).trans (by simp [unmix, mix])
    · have : polysPerUnit t * (s + 1) ≤ polysPerUnit t * t.slots := Nat.mul_le_mul_left _ hs
      have := Nat.mod_lt (n / width t) hc
      rw [mul_add] at *; omega
    have es : e' / polysPerUnit t < t.slots := (Nat.div_lt_iff_lt_mul hc).2 (by rwa [mul_comm])
    have i := Nat.mod_lt e' hc
    have low : n / width t - n / width t % polysPerUnit t + e' % polysPerUnit t + 1 ≤ mixing t := by
      have := Nat.div_add_mod (n / width t) (polysPerUnit t)
      have q : n / width t / polysPerUnit t + 1 ≤ ceilDiv (11 * t.attempts) (width t) := (Nat.div_lt_iff_lt_mul hc).2 (by rwa [mixing, mul_comm] at g)
      have := Nat.mul_le_mul_left (polysPerUnit t) q
      rw [mixing]; rw [mul_add] at *; omega
    have lt : width t * (n / width t - n / width t % polysPerUnit t + e' % polysPerUnit t) + n % width t < rest t false := by
      have := Nat.mul_le_mul_left (width t) low; have := Nat.mod_lt n hw
      simp only [rest, Bool.false_eq_true, if_false]; rw [mul_add _ _ 1] at *; omega
    refine hp _ (by rwa [(slot_div es _).1]) ?_
    simp only [Free, Bool.false_eq_true, if_false, (slot_div es _).1]
    rintro (⟨q, hq, eq⟩ | f)
    swap
    · omega
    have a := mixAt_parts hS q
    rw [← eq, (div_mod_of (Nat.mod_lt n hw)).1, (div_mod_of (Nat.mod_lt n hw)).2] at a
    have d : n / width t - n / width t % polysPerUnit t + e' % polysPerUnit t = polysPerUnit t * (n / width t / polysPerUnit t) + e' % polysPerUnit t := by
      have := Nat.div_add_mod (n / width t) (polysPerUnit t); omega
    have b := (div_mod_of (a := n / width t / polysPerUnit t) i).1
    rw [← d, a.1, (div_mod_of (Nat.mod_lt q hc)).1] at b
    have u : p / polysPerUnit t = q / polysPerUnit t := by rw [pp.1, ← b, a.2, Nat.div_add_mod]
    have e' : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by rw [polysPerVector]; ring
    have : q / polysPerUnit t < 11 * t.attempts := (Nat.div_lt_iff_lt_mul hc).2 (by rw [mul_comm]; omega)
    have : 11 * t.attempts ≤ p / polysPerUnit t := (Nat.le_div_iff_mul_le hc).2 (by rw [mul_comm]; omega)
    omega
  by_cases h2 : n < width t * (mixing t + tied t)
  swap
  · exact tieMove_zero hS (not_lt.1 h2) s
  obtain ⟨x, rfl⟩ : ∃ x, n = width t * mixing t + x := ⟨n - width t * mixing t, by omega⟩
  have hx : x < width t * tied t := by rw [mul_add] at h2; omega
  have lt := tieAt_lt hS hx hs
  rw [tieMove_tied hS hx]
  refine hk _ lt ?_
  simp only [Free, if_true]
  rintro (⟨p, hp, s', hs', e⟩ | ⟨j, hj, s', hs', e⟩ | f)
  · exact h 6 (by simp) p (by rw [shown_6]; omega)
      (by rw [coverOf_cases, if_neg (by omega), if_pos (.inl ⟨rfl, hp⟩), (tieAt_inj hS hs hs' e).1])
  · refine h 11 (by simp) (2 * attemptGroups t + j) (by rw [shown_11]; omega) ?_
    rw [coverOf_cases, if_neg (by omega), if_pos (.inr ⟨rfl, by omega⟩), (tieAt_inj hS hs hs' e).1]
    simp only [tiedOf]; rw [if_neg (by omega)]; omega
  · have := top_true (t := t)
    have : top t true = rest t true + 2816 + 256 * t.attempts := rfl
    omega
end MoulinHelped.Adaptive.Packed.Redraw
