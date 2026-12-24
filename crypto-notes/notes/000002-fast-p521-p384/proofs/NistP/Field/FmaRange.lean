import NistP.Field.Binary64
import NistP.Field.FmaToep4
import NistP.Field.Fma384
import NistP.Field.FmaMore

/-!
# What the models in doubles round

The models are run on numbers that record whether all roundings on the way to them were in order (`Seen`). With `watch`, in
order means that the rounded value was a multiple of `2^f` of at most `2^(53+g)` in size; with `machine`, that the processor
model returned a normal number, or zero for zero. For the splits, and for the multiplications for P-521 on integer limbs, `f = -1` and `g = 52`
will do: what is rounded is zero or between `1/2` and `2^105` in size, times the scale at which an operation works.
-/
namespace NistP.Limbs
open Finset Isa

/-- A number, and whether all roundings that went into it were in order. -/
structure Seen where
  val : ℚ
  ok : Prop

instance : Add Seen := ⟨fun x y => ⟨x.val + y.val, x.ok ∧ y.ok⟩⟩
instance : Sub Seen := ⟨fun x y => ⟨x.val - y.val, x.ok ∧ y.ok⟩⟩
instance : Mul Seen := ⟨fun x y => ⟨x.val * y.val, x.ok ∧ y.ok⟩⟩
instance : Div Seen := ⟨fun x y => ⟨x.val / y.val, x.ok ∧ y.ok⟩⟩
instance : Neg Seen := ⟨fun x => ⟨-x.val, x.ok⟩⟩
instance : Pow Seen ℕ := ⟨fun x n => ⟨x.val ^ n, x.ok⟩⟩
instance : IntCast Seen := ⟨fun k => ⟨k, True⟩⟩
instance (n : ℕ) : OfNat Seen n := ⟨⟨n, True⟩⟩

/-- A number into which no rounding went. -/
def given (x : ℚ) : Seen := ⟨x, True⟩

/-- Rounds by `rnd`, and asks that the value is a multiple of `2^f` of at most `2^(53+g)` in size. -/
def watch (f g : ℤ) (rnd : ℚ → ℚ) (x : Seen) : Seen := ⟨rnd x.val, x.ok ∧ Grid f x.val ∧ |x.val| ≤ 2 ^ 53 * 2 ^ g⟩

/-- Rounds as the processor model does at the scale `2^(σ x)`, and asks that the result is normal, or zero for zero. -/
def machine (σ : ℚ → ℤ) (x : Seen) : Seen :=
  ⟨binary64 (σ x.val) x.val,
    x.ok ∧ F64.plain (toDouble (σ x.val) x.val) = true ∧ (binary64 (σ x.val) x.val = 0 → x.val = 0)⟩

/-- `u` has the value `v`, and all was in order. -/
def Gives (u : Seen) (v : ℚ) : Prop := u.val = v ∧ u.ok

/-- On the multiples of `2^f` up to `2^(53+g)` in size, `ρ` is in order and rounds as `rnd` does. -/
def Rounds (f g : ℤ) (ρ : Seen → Seen) (rnd : ℚ → ℚ) : Prop :=
  ∀ x : Seen, x.ok → Grid f x.val → |x.val| ≤ 2 ^ 53 * 2 ^ g → Gives (ρ x) (rnd x.val)

theorem watch_rounds (f g : ℤ) (rnd : ℚ → ℚ) : Rounds f g (watch f g rnd) rnd := fun _ h1 h2 h3 => ⟨rfl, h1, h2, h3⟩

theorem Faithful.eq_zero {rnd : ℚ → ℚ} (hr : Faithful rnd) {x : ℚ} (h : rnd x = 0) : x = 0 := by
  by_contra h0
  have p := two_zpow_pos (ilog2 x)
  have r : Rep ((2 : ℚ) ^ ilog2 x) := ⟨1, ilog2 x, by norm_num, by simp⟩
  rcases le_abs.1 (ilog2_spec h0).1 with a | a
  · have := hr.ge x _ r a; linarith
  · have := hr.le x _ r.neg (by linarith); linarith

theorem machine_rounds {f g : ℤ} {σ : ℚ → ℤ} (h : ∀ x, -1022 ≤ f + σ x ∧ 53 + g + σ x < 1023) :
    Rounds f g (machine σ) rne := fun x h1 h2 h3 =>
  ⟨(binary64_eq (h _).1 (h _).2 h2 h3).2, h1, (binary64_eq (h _).1 (h _).2 h2 h3).1,
    fun z => rne_nearest.faithful.eq_zero ((binary64_eq (h _).1 (h _).2 h2 h3).2 ▸ z)⟩

variable {ρ : Seen → Seen} {rnd : ℚ → ℚ} {f g : ℤ}

theorem Faithful.grid_of_grid (hr : Faithful rnd) {x : ℚ} (hx : Grid f x) : Grid f (rnd x) := by
  have hu := two_zpow_pos f
  by_cases h : |x| ≤ 2 ^ 53 * 2 ^ f
  · rwa [hr.exact_grid hx h]
  · rcases lt_abs.1 (not_le.1 h) with h | h
    · exact hr.grid (by linarith)
    · have := hr.le x _ (rep_two52 f).neg (by linarith)
      exact (hr.rep x).grid (le_abs.2 (.inr (by linarith)))

theorem Rounds.mono {f' g' : ℤ} (h : Rounds f g ρ rnd) (hf : f ≤ f') (hg : g' ≤ g) : Rounds f' g' ρ rnd :=
  fun x ok hx hb => h x ok (hx.mono hf) (hb.trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (by norm_num) hg) (by norm_num)))

namespace Gives
variable {u x : Seen} {v y : ℚ}
theorem add (h : Gives u v) (k : Gives x y) : Gives (u + x) (v + y) := ⟨by rw [← h.1, ← k.1]; rfl, h.2, k.2⟩
theorem sub (h : Gives u v) (k : Gives x y) : Gives (u - x) (v - y) := ⟨by rw [← h.1, ← k.1]; rfl, h.2, k.2⟩
theorem mul (h : Gives u v) (k : Gives x y) : Gives (u * x) (v * y) := ⟨by rw [← h.1, ← k.1]; rfl, h.2, k.2⟩
theorem div (h : Gives u v) (k : Gives x y) : Gives (u / x) (v / y) := ⟨by rw [← h.1, ← k.1]; rfl, h.2, k.2⟩
theorem neg (h : Gives u v) : Gives (-u) (-v) := ⟨by rw [← h.1]; rfl, h.2⟩
theorem int (k : ℤ) : Gives k k := ⟨rfl, trivial⟩
theorem two_pow (w : ℕ) : Gives (2 ^ w) (2 ^ w) := ⟨rfl, trivial⟩
theorem eqTo (h : Gives u v) (e : v = y) : Gives u y := e ▸ h

/-- An integer of 53 bits times `2^0` to `2^52` is in the range and is kept. -/
theorem keep (hr : Faithful rnd) (hA : Rounds (-1) 52 ρ rnd) {m : ℤ} {s : ℕ} (h : Gives u (m * 2 ^ s))
    (hm : |m| ≤ 2 ^ 53) (hs : s ≤ 52) : Gives (ρ u) (m * 2 ^ s) := by
  have h1 : |(m : ℚ)| ≤ 2 ^ 53 := by exact_mod_cast hm
  have h2 : (2 : ℚ) ^ s ≤ 2 ^ 52 := pow_le_pow_right₀ (by norm_num) hs
  refine (hA u h.2 ⟨m * 2 ^ (s + 1), by rw [h.1]; push_cast; rw [zpow_neg_one]; field_simp; ring⟩ ?_).eqTo
    (by rw [h.1, hr.keepsInt m s hm hs])
  rw [h.1, abs_mul, abs_of_pos (show (0 : ℚ) < 2 ^ s by positivity), zpow_ofNat]
  exact mul_le_mul h1 h2 (by positivity) (by norm_num)

theorem keepInt (hr : Faithful rnd) (hA : Rounds (-1) 52 ρ rnd) {m : ℤ} (h : Gives u m) (hm : |m| ≤ 2 ^ 53) :
    Gives (ρ u) m := by
  simpa using keep hr hA (s := 0) (by simpa using h) hm (by norm_num)
end Gives

/-- `u` gives `v`, a multiple of `2^f` in `[lo, hi]`. -/
structure Same (f : ℤ) (lo hi : ℚ) (u : Seen) (v : ℚ) : Prop where
  eq : Gives u v
  grid : Grid f v
  lo : lo ≤ v
  hi : v ≤ hi

namespace Same
variable {a b c d v y : ℚ} {u x : Seen}

theorem const (h : Grid f y) : Same f y y (given y) y := ⟨⟨rfl, trivial⟩, h, le_rfl, le_rfl⟩
theorem pt (e : Gives u v) (h : Grid f v) : Same f v v u v := ⟨e, h, le_rfl, le_rfl⟩
theorem add (h : Same f a b u v) (k : Same f c d x y) : Same f (a + c) (b + d) (u + x) (v + y) :=
  ⟨h.eq.add k.eq, h.grid.add k.grid, add_le_add h.lo k.lo, add_le_add h.hi k.hi⟩
theorem sub (h : Same f a b u v) (k : Same f c d x y) : Same f (a - d) (b - c) (u - x) (v - y) :=
  ⟨h.eq.sub k.eq, h.grid.sub k.grid, sub_le_sub h.lo k.hi, sub_le_sub h.hi k.lo⟩
theorem round (h : Same f a b u v) (hr : Faithful rnd) (hA : Rounds f g ρ rnd) (h1 : -(2 ^ 53 * 2 ^ g) ≤ a)
    (h2 : b ≤ 2 ^ 53 * 2 ^ g) : Same f (a - 2 ^ g) (b + 2 ^ g) (ρ u) (rnd v) := by
  have hb : |v| ≤ 2 ^ 53 * 2 ^ g := abs_le.2 ⟨h1.trans h.lo, h.hi.trans h2⟩
  obtain ⟨e1, e2⟩ := abs_lt.1 (hr.err hb)
  exact ⟨h.eq.1 ▸ hA u h.eq.2 (h.eq.1 ▸ h.grid) (h.eq.1 ▸ hb), hr.grid_of_grid h.grid, by linarith [h.lo],
    by linarith [h.hi]⟩
end Same

/-! ## Chains -/

theorem chain_gives (hr : Faithful rnd) (hA : Rounds f g ρ rnd) {Us : List Seen} {Ps : List ℚ}
    (hU : List.Forall₂ Gives Us Ps) {U V : Seen} {H L : ℚ} (eH : Gives U H) (eL : Gives V L) (gH : Grid f H)
    (gL : Grid f L) (gP : ∀ P ∈ Ps, Grid f P)
    (h : |H| + (Ps.map (|·|)).sum + (Ps.length + 1) * 2 ^ g ≤ 2 ^ 53 * 2 ^ g)
    (hl : |L| + 4 * Ps.length * 2 ^ g ≤ 2 ^ 53 * 2 ^ g) :
    (Gives (fmaChain ρ U V Us).1 (fmaChain rnd H L Ps).1 ∧ Gives (fmaChain ρ U V Us).2 (fmaChain rnd H L Ps).2) ∧
      Grid f (fmaChain rnd H L Ps).1 ∧ Grid f (fmaChain rnd H L Ps).2 ∧
      |(fmaChain rnd H L Ps).1 - (H + Ps.sum)| ≤ Ps.length * 2 ^ g ∧
      |(fmaChain rnd H L Ps).2 - L| ≤ 4 * Ps.length * 2 ^ g := by
  induction hU generalizing U V H L with
  | nil => simp [fmaChain, gH, gL, eH, eL]
  | @cons Q P Us Ps eP _ ih =>
    have hu := two_zpow_pos g
    have n0 : (0 : ℚ) ≤ Ps.length * 2 ^ g := by positivity
    have s0 : (0 : ℚ) ≤ (Ps.map (|·|)).sum := List.sum_nonneg (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at h hl ⊢
    have p := Same.pt eP (gP P List.mem_cons_self)
    have := le_abs_self P; have := neg_abs_le P; have := le_abs_self H; have := neg_abs_le H
    have := le_abs_self L; have := neg_abs_le L
    have h1 := (p.add (.pt eH gH)).round hr hA (by linarith) (by linarith)
    have h2 := ((Same.pt eH gH).sub h1).round hr hA (by linarith) (by linarith)
    have h3 := (p.add h2).round hr hA (by linarith) (by linarith)
    have h4 := ((Same.pt eL gL).add h3).round hr hA (by linarith) (by linarith)
    have b1 : |rnd (P + H)| ≤ |H| + |P| + 2 ^ g := abs_le.2 ⟨by linarith [h1.lo], by linarith [h1.hi]⟩
    have b4 : |rnd (L + rnd (P + rnd (H - rnd (P + H))))| ≤ |L| + 4 * 2 ^ g :=
      abs_le.2 ⟨by linarith [h4.lo], by linarith [h4.hi]⟩
    obtain ⟨e, g1, g2, c1, c2⟩ := ih h1.eq h4.eq h1.grid h4.grid (fun Q hQ => gP Q (List.mem_cons_of_mem _ hQ))
      (by linarith) (by linarith)
    obtain ⟨c1, c1'⟩ := abs_le.1 c1
    obtain ⟨c2, c2'⟩ := abs_le.1 c2
    have step : fmaChain rnd H L (P :: Ps)
        = fmaChain rnd (rnd (P + H)) (rnd (L + rnd (P + rnd (H - rnd (P + H))))) Ps := rfl
    rw [step]
    exact ⟨e, g1, g2, abs_le.2 ⟨by linarith [h1.lo], by linarith [h1.hi]⟩,
      abs_le.2 ⟨by linarith [h4.lo], by linarith [h4.hi]⟩⟩

theorem forall₂_map {ι : Type} {l : List ι} {u : ι → Seen} {v : ι → ℚ} (h : ∀ i ∈ l, Gives (u i) (v i)) :
    List.Forall₂ Gives (l.map u) (l.map v) :=
  List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 h))

/-- STATUS: a chain of `n` fused multiply-adds on multiples of `2^f` rounds nothing but multiples of `2^f` up to `2^(53+g)` in
size, if `|H| + ∑ |P| + (n + 1) 2^g` and `|L| + 4 n 2^g` are at most `2^(53+g)`. -/
theorem fmaChain_range (hr : Faithful rnd) (Ps : List ℚ) {H L : ℚ} (gH : Grid f H) (gL : Grid f L)
    (gP : ∀ P ∈ Ps, Grid f P) (h : |H| + (Ps.map (|·|)).sum + (Ps.length + 1) * 2 ^ g ≤ 2 ^ 53 * 2 ^ g)
    (hl : |L| + 4 * Ps.length * 2 ^ g ≤ 2 ^ 53 * 2 ^ g) :
    let r := fmaChain (watch f g rnd) (given H) (given L) (Ps.map given)
    Gives r.1 (fmaChain rnd H L Ps).1 ∧ Gives r.2 (fmaChain rnd H L Ps).2 := by
  have hU := forall₂_map (l := Ps) (u := given) (v := id) fun P _ => ⟨rfl, trivial⟩
  rw [List.map_id] at hU
  exact (chain_gives hr (watch_rounds f g rnd) hU (U := given H) (V := given L) ⟨rfl, trivial⟩ ⟨rfl, trivial⟩
    gH gL gP h hl).1

/-- A chain of at most twelve products of at most `2^101`, whose sum is at most `S` in size. -/
theorem chain_same (hr : Faithful rnd) (hA : Rounds (-1) 52 ρ rnd) {Us : List Seen} {Ps : List ℚ}
    (e : List.Forall₂ Gives Us Ps) {n S : ℚ}
    (hn : Ps.length ≤ n) (h12 : n ≤ 12) (hP : ∀ P ∈ Ps, Grid (-1) P ∧ |P| ≤ 2 ^ 101) (hS : |Ps.sum| ≤ S)
    {H L : Seen} {H' L' a b c d : ℚ} (hH : Same (-1) a b H H') (hL : Same (-1) c d L L') (ha : -2 ^ 102 ≤ a)
    (hb : b ≤ 2 ^ 102) (hc : -2 ^ 102 ≤ c) (hd : d ≤ 2 ^ 102) :
    Same (-1) (a - S - 2 ^ 56) (b + S + 2 ^ 56) (fmaChain ρ H L Us).1 (fmaChain rnd H' L' Ps).1 ∧
      Same (-1) (c - 2 ^ 58) (d + 2 ^ 58) (fmaChain ρ H L Us).2 (fmaChain rnd H' L' Ps).2 := by
  have s : (Ps.map (|·|)).sum ≤ Ps.length * 2 ^ 101 := by
    simpa using List.sum_le_card_nsmul (Ps.map (|·|)) (2 ^ 101) fun x hx => by
      obtain ⟨P, h, rfl⟩ := List.mem_map.1 hx
      exact (hP P h).2
  have bH : |H'| ≤ 2 ^ 102 := abs_le.2 ⟨by linarith [hH.lo], by linarith [hH.hi]⟩
  have bL : |L'| ≤ 2 ^ 102 := abs_le.2 ⟨by linarith [hL.lo], by linarith [hL.hi]⟩
  obtain ⟨e, g1, g2, c1, c2⟩ := chain_gives hr hA e hH.eq hL.eq hH.grid hL.grid (fun P h => (hP P h).1)
    (by rw [zpow_ofNat]; linarith) (by rw [zpow_ofNat]; linarith)
  rw [zpow_ofNat] at c1 c2
  obtain ⟨_, _⟩ := abs_le.1 c1
  obtain ⟨_, _⟩ := abs_le.1 c2
  obtain ⟨_, _⟩ := abs_le.1 hS
  exact ⟨⟨e.1, g1, by linarith [hH.lo], by linarith [hH.hi]⟩, ⟨e.2, g2, by linarith [hL.lo], by linarith [hL.hi]⟩⟩

theorem grid_half (k : ℤ) : Grid (-1) (k : ℚ) := (Grid.int k).mono (by norm_num)

/-! ## The splits and carries

They are stated for every `ρ` with `Rounds`. With `watch_rounds` they say that nothing else is rounded, and with
`machine_rounds` (to nearest even only) that the processor model gives the same and meets zeros and normal numbers only. -/

/-- STATUS: the split at any weight (`split_weight`; so also `split_two_constants`, `split_doubled` and the splits of
`dblMul384_closed`) rounds nothing but multiples of `2^f` up to `2^102 2^f` in size. -/
theorem split_weight_range (hr : Faithful rnd) (hA : Rounds f (f + 49) ρ rnd) {P X C : ℚ} (hP : Grid f P)
    (hX : Grid f X) (hC : Grid f C) (x0 : 0 ≤ X) (x1 : X + C ≤ 2 ^ 101 * 2 ^ f) (lo : 2 ^ 100 * 2 ^ f ≤ P + X)
    (hi : P + X ≤ 2 ^ 101 * 2 ^ f) (c0 : 0 ≤ C) (c1 : C ≤ 2 ^ 53 * 2 ^ f) :
    let h := ρ (given P + given X)
    Gives h (rnd (P + X)) ∧
      Gives (ρ (given P + ρ (ρ (given X + given C) - h))) (rnd (P + rnd (rnd (X + C) - rnd (P + X)))) ∧
      Gives (ρ (given P - ρ (h - ρ (given X + given C)))) (rnd (P - rnd (rnd (P + X) - rnd (X + C)))) := by
  have hu := two_zpow_pos f
  have z : (2 : ℚ) ^ (f + 49) = 2 ^ 49 * 2 ^ f := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have h := ((Same.const hP).add (.const hX)).round hr hA (by rw [z]; linarith) (by rw [z]; linarith)
  have k := ((Same.const hX).add (.const hC)).round hr hA (by rw [z]; linarith) (by rw [z]; linarith)
  have s := (k.sub h).round hr hA (by rw [z]; linarith) (by rw [z]; linarith)
  have t := (h.sub k).round hr hA (by rw [z]; linarith) (by rw [z]; linarith)
  exact ⟨h.eq, (((Same.const hP).add s).round hr hA (by rw [z]; linarith) (by rw [z]; linarith)).eq,
    (((Same.const hP).sub t).round hr hA (by rw [z]; linarith) (by rw [z]; linarith)).eq⟩

/-- STATUS: the split of limbs with an offset (products from 0 to `2^105 - C`, as in `split_offset`, `split_offset_nearest` and
`dblMul384_offset`) and the split toward zero (products up to `2^104`) round nothing but integers up to `2^105` in size. -/
theorem split_offset_range (hr : Faithful rnd) (hA : Rounds 0 52 ρ rnd) {P : ℚ} (hP : Grid 0 P) (lo : 0 ≤ P) :
    (P + 3 * 2 ^ 51 ≤ 2 ^ 105 → Gives (ρ (given P + given (3 * 2 ^ 51))) (rnd (P + 3 * 2 ^ 51)) ∧
      Gives (ρ (-given P + ρ (given P + given (3 * 2 ^ 51)))) (rnd (-P + rnd (P + 3 * 2 ^ 51)))) ∧
    (P ≤ 2 ^ 104 → Gives (ρ (given P + ρ (given (2 ^ 104 + 2 ^ 52) - ρ (given P + given (2 ^ 104)))))
      (rnd (P + rnd (2 ^ 104 + 2 ^ 52 - rnd (P + 2 ^ 104))))) := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have h := ((Same.const hP).add (.const (y := 3 * 2 ^ 51) ⟨3 * 2 ^ 51, by norm_num⟩)).round hr hA
      (by rw [zpow_ofNat]; linarith) (by rw [zpow_ofNat]; linarith)
    exact ⟨h.eq, (((Same.const hP.neg).add h).round hr hA (by rw [zpow_ofNat]; linarith)
      (by rw [zpow_ofNat]; linarith)).eq⟩
  · have h := ((Same.const hP).add (.const (y := 2 ^ 104) ⟨2 ^ 104, by norm_num⟩)).round hr hA
      (by rw [zpow_ofNat]; linarith) (by rw [zpow_ofNat]; linarith)
    have s := ((Same.const (y := 2 ^ 104 + 2 ^ 52) ⟨2 ^ 104 + 2 ^ 52, by norm_num⟩).sub h).round hr hA
      (by rw [zpow_ofNat]; linarith) (by rw [zpow_ofNat]; linarith)
    exact (((Same.const hP).add s).round hr hA (by rw [zpow_ofNat]; linarith) (by rw [zpow_ofNat]; linarith)).eq

/-- STATUS: the carries by a large constant and by a reduction instruction (`magic_carry`, `reduce_carry`) round nothing but
multiples of `2^f` up to `2^(53+g)` in size. -/
theorem carry_range (hr : Faithful rnd) (hA : Rounds f g ρ rnd) (hfg : f ≤ g) {x : ℚ} (hx : Grid f x) :
    let M : ℚ := 3 * 2 ^ 51 * 2 ^ g
    (|x| ≤ 2 ^ 51 * 2 ^ g →
      Gives (ρ (given x - ρ (ρ (given x + given M) - given M))) (rnd (x - rnd (rnd (x + M) - M)))) ∧
    ∀ k : ℤ, |x| ≤ 2 ^ 52 * 2 ^ g → |x - k * 2 ^ g| ≤ 2 ^ g / 2 →
      Gives (ρ (given x - ρ (given x - given (k * 2 ^ g)))) (rnd (x - rnd (x - k * 2 ^ g))) := by
  have hu := two_zpow_pos g
  refine ⟨fun hb => ?_, fun k hb hk => ?_⟩
  · obtain ⟨_, _⟩ := abs_le.1 hb
    have gM : Grid f (3 * 2 ^ 51 * 2 ^ g) := Grid.mono hfg ⟨3 * 2 ^ 51, by norm_num⟩
    have a := ((Same.const hx).add (.const gM)).round hr hA (by linarith) (by linarith)
    have b := (a.sub (.const gM)).round hr hA (by linarith) (by linarith)
    exact (((Same.const hx).sub b).round hr hA (by linarith) (by linarith)).eq
  · obtain ⟨_, _⟩ := abs_le.1 hb
    obtain ⟨_, _⟩ := abs_le.1 (hk.trans (half_le_self hu.le))
    have a := ((Same.const hx).sub (.const (Grid.mono hfg ⟨k, rfl⟩))).round hr hA (by linarith) (by linarith)
    exact (((Same.const hx).sub a).round hr hA (by linarith) (by linarith)).eq

/-! ## Whole multiplications -/

theorem dblTail_gives {ri : ℚ → ℤ} (hr : Faithful rnd) (hA : Rounds (-1) 52 ρ rnd)
    (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2) {N L : ℕ} {K : ℚ} {K' : Seen} (hK : Gives K' K) {col : ℕ → ℚ × ℚ}
    {col' : ℕ → Seen × Seen} {v E e h l : ℕ → ℤ} (H : Columns N L K col v E h l) (hE : ∀ k < L, |e k| ≤ E k)
    (hc : ∀ k < L, Gives (col' k).1 (col k).1 ∧ Gives (col' k).2 (col k).2) {k : ℕ} (hk : k < L) :
    Gives (dblTail ρ (fun x => ri x.val) N L K' e col' k) (dblTail rnd ri N L K e col k) := by
  let c := fun k => l k + h (prevLimb L k) + e k
  have cb : ∀ k < L, |c k| ≤ 2 ^ 53 := fun k hk => ((dblSum_spec hr.keepsInt H hE).1 k hk).2
  have sum : ∀ k < L, Gives (dblSum ρ N L K' e col' k) (c k) := fun k hk => by
    have hj := prevLimb_lt hk
    have := H.room k hk; have := hE k hk; have := abs_nonneg (e k); have := abs_nonneg (l k)
    have := abs_add_le (l k) (h (prevLimb L k))
    have x1 := (((hc _ hj).1.sub hK).eqTo (by rw [H.eq _ hj, add_sub_cancel_left])).keep hr hA (by linarith)
      (H.width _ hj).2
    have x2 := (((hc k hk).2.add (x1.div (.two_pow _))).eqTo (y := (l k + h (prevLimb L k) : ℤ))
      (by rw [H.eq k hk, mul_div_cancel_right₀ _ (by positivity)]; push_cast; rfl)).keepInt hr hA (by linarith)
    exact ((x2.add (.int (e k))).eqTo (by simp only [c]; push_cast; rfl)).keepInt hr hA (cb k hk)
  let q := fun k => ri (c k / 2 ^ mixWidth N L k)
  have key := fun k (hk : k < L) => tail_key hri (H.width k hk) (cb k hk)
  have low : ∀ k < L, Gives (dblLow ρ (fun x => ri x.val) (mixWidth N L k) (dblSum ρ N L K' e col' k))
      (c k - q k * 2 ^ mixWidth N L k : ℤ) := fun k hk => by
    obtain ⟨k1, -, k3, -⟩ := key k hk
    have e1 : ri (dblSum ρ N L K' e col' k / 2 ^ mixWidth N L k).val = q k := by
      rw [((sum k hk).div (.two_pow _)).1]
    unfold dblLow
    beta_reduce
    rw [e1]
    exact (((sum k hk).sub ((Gives.int _).mul (.two_pow _))).eqTo (by push_cast; rfl)).keepInt hr hA (by linarith)
  have hj := prevLimb_lt hk
  obtain ⟨k1, -, k3, -⟩ := key k hk
  obtain ⟨-, j2, -, j4⟩ := key _ hj
  have bd := abs_add_le (c k - q k * 2 ^ mixWidth N L k) (q (prevLimb L k))
  have x1 := (((sum _ hj).sub (low _ hj)).eqTo (y := q (prevLimb L k) * 2 ^ mixWidth N L (prevLimb L k))
    (by push_cast; ring)).keep hr hA (by simp only [q]; omega) (H.width _ hj).2
  rw [((dblTail_eq hr.keepsInt hri H hE).1 k hk).1]
  exact (((low k hk).add (x1.div (.two_pow _))).eqTo (y := (c k - q k * 2 ^ mixWidth N L k + q (prevLimb L k) : ℤ))
    (by rw [mul_div_cancel_right₀ _ (by positivity)]; push_cast; rfl)).keepInt hr hA (by simp only [q] at bd ⊢; linarith)

/-- STATUS: the product kernel for any `N` and `L ≤ 2^50`, under the hypotheses of `dblMul_spec` with `G ≤ 51`, rounds nothing but
multiples of `1/2` up to `2^105` in size. -/
theorem dblMul_range {ri : ℚ → ℤ} {N L g G : ℕ} {κ : ℤ} {S E a b e : ℕ → ℤ} (hr : Nearest rnd)
    (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2) (hf : DblFits N L g G κ S E) (hG : G ≤ 51) (hL : L ≤ 2 ^ 50)
    (hS : ∀ k < L, ∑ i ∈ range L, |mixWrap N L i ((k + L - i) % L) * (a i * b ((k + L - i) % L))| ≤ S k)
    (hE : ∀ k < L, |e k| ≤ E k) {k : ℕ} (hk : k < L) :
    Gives (dblMul (watch (-1) 52 rnd) (fun x => ri x.val) N L (given (κ * 2 ^ g)) a b e k)
      (dblMul rnd ri N L (κ * 2 ^ g) a b e k) := by
  obtain ⟨h, l, C⟩ := dblCol_columns hr hf hS
  refine dblTail_gives hr.faithful (watch_rounds _ _ _) hri ⟨rfl, trivial⟩ C hE (fun k hk => ?_) hk
  obtain ⟨-, -, c1, c2, -⟩ := hf.2.2.2.2 k hk
  have s0 : 0 ≤ S k := (sum_nonneg fun _ _ => abs_nonneg _).trans (hS k hk)
  have l0 : (0 : ℤ) ≤ L * 2 ^ (G - 1) := by positivity
  have p0 : (0 : ℤ) ≤ 2 ^ (52 + g) := by positivity
  have top : (2 : ℤ) ^ (53 + G) ≤ 2 ^ 104 := pow_le_pow_right₀ (by norm_num) (by omega)
  have b1 : |(κ : ℚ) * 2 ^ g| + S k ≤ 2 ^ 104 := by
    have : |κ * 2 ^ g| + S k ≤ 2 ^ 104 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact_mod_cast this
  have sa : ((dblTerms ℚ N L a b k).map (|·|)).sum ≤ S k := by
    rw [dblTerms, List.map_map, list_sum_range]
    simp only [Function.comp_def]; exact_mod_cast hS k hk
  have len : ((dblTerms ℚ N L a b k).length : ℚ) ≤ 2 ^ 50 := by
    simp only [dblTerms, List.length_map, List.length_range]; exact_mod_cast hL
  exact (chain_gives hr.faithful (watch_rounds _ _ _) (Us := dblTerms Seen N L a b k) (Ps := dblTerms ℚ N L a b k)
    (forall₂_map fun _ _ => .int _) (U := given (κ * 2 ^ g)) (V := 0) (H := κ * 2 ^ g) (L := 0) ⟨rfl, trivial⟩ ⟨rfl, trivial⟩
    (by exact_mod_cast grid_half (κ * 2 ^ g)) (Grid.zero _)
    (fun P hP => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hP; exact grid_half _)
    (by rw [zpow_ofNat]; linarith) (by rw [zpow_ofNat, abs_zero]; linarith)).1

theorem forms_small {T a b : ℕ → ℤ} {m B : ℤ} (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ m * (T i * T j))
    {ts : List Form} (h1 : ∀ t ∈ ts.flatten, t.2.1 < 11 ∧ t.2.2 < 11) (h2 : ∀ t ∈ ts, m * t.bound 11 T ≤ B) :
    ∀ t ∈ ts, |((t.eval a b : ℤ) : ℚ)| ≤ B := fun t ht => by
  exact_mod_cast (Form.abs_eval_le (fun u hu => h1 u (List.mem_flatten_of_mem ht hu)) hab).trans (h2 t ht)

section P521
variable {ri : ℚ → ℤ} (hr : Nearest rnd) (hA : Rounds (-1) 52 ρ rnd) (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2)
  {a b e : ℕ → ℤ} (he : ∀ k < 11, |e k| ≤ 6 * (2 ^ 47 + 2 ^ 6))
include hr hA

/-- A chain of forms that passes `ChainFits`. -/
theorem forms_same (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ 3 * (tight11 i * tight11 j)) {s : Form} {ts : List Form}
    {D Λ : ℤ} (hf : ChainFits 11 tight11 3 s ts D Λ) (hn : ts.length ≤ 12) {Us : List Seen}
    (hU : List.Forall₂ Gives Us (ts.map fun t => ((t.eval a b : ℤ) : ℚ))) {H L : Seen} {H' L' x y c d : ℚ}
    (hH : Same (-1) x y H H') (hL : Same (-1) c d L L') (hx : -2 ^ 102 ≤ x) (hy : y ≤ 2 ^ 102)
    (hc : -2 ^ 102 ≤ c) (hd : d ≤ 2 ^ 102) {S : ℤ} (hS : |Form.eval a b ts.flatten| ≤ S) :
    let Ps := ts.map fun t => ((t.eval a b : ℤ) : ℚ)
    Same (-1) (x - S - 2 ^ 56) (y + S + 2 ^ 56) (fmaChain ρ H L Us).1 (fmaChain rnd H' L' Ps).1 ∧
      Same (-1) (c - 2 ^ 58) (d + 2 ^ 58) (fmaChain ρ H L Us).2 (fmaChain rnd H' L' Ps).2 :=
  chain_same hr.faithful hA hU (n := 12) (by simpa using hn) le_rfl
    (fun P hP => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hP
      have := forms_small hab (B := 2 ^ 101) (fun u hu => hf.1 u (List.mem_append_right _ hu))
        (fun t ht => by have := hf.2.1 t ht; linarith) t ht
      exact ⟨grid_half _, by exact_mod_cast this⟩)
    (by rw [Form.sum_eval]; exact_mod_cast hS) hH hL hx hy hc hd

omit hr hA in
theorem first_small (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ 3 * (tight11 i * tight11 j)) {ts : List Form}
    (hf : ChainFits 11 tight11 3 [] ts 0 0) : |Form.eval a b ts.flatten| ≤ 2 ^ 99 := by
  have h1 := Form.abs_eval_le (ms := ts.flatten) (fun t ht => hf.1 t ht) hab
  have h2 := hf.2.2.1 ts.length le_rfl
  rw [List.take_length, List.nil_append] at h2
  have : (0 : ℤ) ≤ ts.length * 2 ^ 47 := by positivity
  linarith

omit hr hA in
theorem start_same : Same (-1) (3 * 2 ^ 99) (3 * 2 ^ 99) (3 * 2 ^ 99) (3 * 2 ^ 99) ∧ Same (-1) 0 0 0 0 :=
  ⟨.pt ⟨rfl, trivial, trivial⟩ ⟨3 * 2 ^ 100, by norm_num⟩, .pt ⟨rfl, trivial⟩ (Grid.zero _)⟩

theorem symCol_range (ha : ∀ i < 11, |a i| ≤ 2 ^ 51) (hb : ∀ i < 11, |b i| ≤ 2 ^ 51)
    (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ 3 * (tight11 i * tight11 j)) {k : ℕ} (hk : k < 11) :
    Gives (symCol ρ a b k).1 (symCol rnd a b k).1 ∧ Gives (symCol ρ a b k).2 (symCol rnd a b k).2 := by
  obtain ⟨F0, F⟩ := sym_fits
  obtain ⟨F1, n1, F2, n2, ip, -⟩ := F k hk
  have dg : ∀ l : List ℕ, l.map (symDiag ℚ a b)
      = (l.map diagForm).map fun t => ((t.eval a b : ℤ) : ℚ) := fun l => by
    rw [List.map_map]; exact List.map_congr_left fun i _ => by simp [symDiag, diagForm, Form.eval]
  have dg' : ∀ l : List ℕ, List.Forall₂ Gives (l.map (symDiag Seen a b))
      ((l.map diagForm).map fun t => ((t.eval a b : ℤ) : ℚ)) := fun l =>
    dg l ▸ forall₂_map (u := symDiag Seen a b) (v := symDiag ℚ a b) fun i _ => (Gives.int (a i)).mul (.int (b i))
  have small : ∀ p ∈ symPairs k, |a p.1 - a p.2| ≤ 2 ^ 53 ∧
      |mixWrap 521 11 p.1 p.2 * b p.1 - mixWrap 521 11 p.1 p.2 * b p.2| ≤ 2 ^ 53 := fun p hp => by
    obtain ⟨p1, p2⟩ := ip p hp
    obtain ⟨_, _⟩ := abs_le.1 (ha _ p1); obtain ⟨_, _⟩ := abs_le.1 (ha _ p2)
    obtain ⟨_, _⟩ := abs_le.1 (hb _ p1); obtain ⟨_, _⟩ := abs_le.1 (hb _ p2)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩,
      by unfold mixWrap; split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩⟩
  have pr : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p ∈ symPairs k) → l.map (symPair rnd a b)
      = (l.map pairForm).map fun t => ((t.eval a b : ℤ) : ℚ) := fun l hl => by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    have x1 := hr.faithful.exact_int (small p (hl p hp)).1
    have x2 := hr.faithful.exact_int (small p (hl p hp)).2
    push_cast at x1 x2
    simp only [symPair, x1, x2, Function.comp, pairForm, Form.eval, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    push_cast; ring
  have pr' : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p ∈ symPairs k) → List.Forall₂ Gives (l.map (symPair ρ a b))
      ((l.map pairForm).map fun t => ((t.eval a b : ℤ) : ℚ)) := fun l hl => by
    rw [List.map_map]
    refine forall₂_map fun p hp => ?_
    have x1 := (((Gives.int (a p.1)).sub (.int (a p.2))).eqTo (Int.cast_sub _ _).symm).keepInt hr.faithful hA
      (small p (hl p hp)).1
    have x2 := ((((Gives.int (mixWrap 521 11 p.1 p.2)).mul (.int (b p.1))).sub
      ((Gives.int (mixWrap 521 11 p.1 p.2)).mul (.int (b p.2)))).eqTo (by push_cast; rfl)).keepInt
      hr.faithful hA (small p (hl p hp)).2
    refine (x1.mul x2).neg.eqTo ?_
    simp only [Function.comp, pairForm, Form.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast; ring
  obtain ⟨K, Z⟩ := start_same
  obtain ⟨W1, W2⟩ := forms_same hr hA hab F0 (by decide) (dg' _) K Z (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (first_small hab F0)
  have U : List.Forall₂ Gives ((symPrefix k).map (symDiag Seen a b) ++ ((symPairs k).take 2).map (symPair ρ a b))
      ((firstForms k).map fun t => ((t.eval a b : ℤ) : ℚ)) := by
    rw [firstForms, List.map_append]
    exact List.rel_append (dg' _) (pr' _ fun p hp => List.mem_of_mem_take hp)
  obtain ⟨r1, r2⟩ := forms_same hr hA hab F1 n1 U K Z (by norm_num) (by norm_num) (by norm_num) (by norm_num) (first_small hab F1)
  have H := (r1.add ((W1.sub K).round hr.faithful hA (by norm_num) (by norm_num))).round hr.faithful hA
    (by norm_num) (by norm_num)
  have L := (r2.add W2).round hr.faithful hA (by norm_num) (by norm_num)
  obtain ⟨s1, s2⟩ := forms_same hr hA hab F2 (by simp [n2]) (pr' _ fun p hp => List.mem_of_mem_drop hp) H L
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  unfold symCol
  simp only [dg, pr _ fun p hp => List.mem_of_mem_take hp, pr _ fun p hp => List.mem_of_mem_drop hp,
    ← List.map_append]
  rw [show (symPrefix k).map diagForm ++ ((symPairs k).take 2).map pairForm = firstForms k from rfl]
  exact ⟨by convert s1.eq using 6, by convert s2.eq using 6⟩

theorem toepCol_range (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ 3 * (tight11 i * tight11 j)) {k : ℕ} (hk : k < 11) :
    Gives (toepCol ρ a b k).1 (toepCol rnd a b k).1 ∧ Gives (toepCol ρ a b k).2 (toepCol rnd a b k).2 := by
  obtain ⟨F1, n1, F2, n2, -⟩ := toep_fits k hk
  obtain ⟨K, Z⟩ := start_same
  have U : ∀ ps : List (Lin × Lin), List.Forall₂ Gives (ps.map fun p => ((p.1.eval a * p.2.eval b : ℤ) : Seen))
      ((ps.map Lin.mul).map fun t => ((t.eval a b : ℤ) : ℚ)) := fun ps => by
    rw [List.map_map]; exact forall₂_map fun p _ => (Gives.int _).eqTo (by simp only [Function.comp, Lin.eval_mul])
  obtain ⟨r1, r2⟩ := forms_same hr hA hab F1 (by simp; omega) (U _) K Z (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (first_small hab F1)
  obtain ⟨s1, s2⟩ := forms_same hr hA hab F2 (by simp; omega) (U _) K Z (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (first_small hab F2)
  simp only [List.map_map, Function.comp_def, Lin.eval_mul] at r1 r2 s1 s2
  exact ⟨((r1.sub s1).round hr.faithful hA (by norm_num) (by norm_num)).eq,
    ((r2.sub s2).round hr.faithful hA (by norm_num) (by norm_num)).eq⟩

theorem lowCol_range (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ 4 * (tight11 i * tight11 j)) {k : ℕ} (hk : k < 11) :
    Gives (lowCol ρ a b k).1 (lowCol rnd a b k).1 ∧ Gives (lowCol ρ a b k).2 (lowCol rnd a b k).2 := by
  obtain ⟨F1, n1, F2, n2, -⟩ := low_fits k hk
  obtain ⟨K, Z⟩ := start_same
  have chain : ∀ ps : List (Lin × Lin), ChainFits' 11 tight11 4 [] (ps.map Lin.mul) 0 0 → ps.length ≤ 6 →
      let Us := ps.map fun p => ((p.1.eval a * p.2.eval b : ℤ) : Seen) / 2
      let Ps := ps.map fun p => ((p.1.eval a * p.2.eval b : ℤ) : ℚ) / 2
      Same (-1) (3 * 2 ^ 99 - 2 ^ 99 - 2 ^ 56) (3 * 2 ^ 99 + 2 ^ 99 + 2 ^ 56) (fmaChain ρ (3 * 2 ^ 99) 0 Us).1
          (fmaChain rnd (3 * 2 ^ 99) 0 Ps).1 ∧
        Same (-1) (0 - 2 ^ 58) (0 + 2 ^ 58) (fmaChain ρ (3 * 2 ^ 99) 0 Us).2 (fmaChain rnd (3 * 2 ^ 99) 0 Ps).2 :=
    fun ps F n => chain_same hr.faithful hA (forall₂_map (u := fun p : Lin × Lin => ((p.1.eval a * p.2.eval b : ℤ) : Seen) / 2)
      (v := fun p => ((p.1.eval a * p.2.eval b : ℤ) : ℚ) / 2) fun _ _ => ⟨rfl, trivial, trivial⟩) (n := 6) (by simpa using n) (by norm_num)
      (fun P hP => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hP
        have := forms_small hab (B := 2 ^ 102) (fun u hu => F.1 u hu) (fun t ht => by have := F.2.1 t ht; linarith)
          _ (List.mem_map_of_mem hp)
        rw [Lin.eval_mul] at this
        exact ⟨⟨_, by rw [zpow_neg_one, div_eq_mul_inv]⟩, by rw [abs_div, abs_two]; push_cast at this ⊢; linarith⟩)
      (by
        have h1 := Form.abs_eval_le (ms := (ps.map Lin.mul).flatten) (fun t ht => F.1 t ht) hab
        have h2 := F.2.2.1 _ le_rfl
        rw [List.take_length, List.nil_append] at h2
        have h3 : (0 : ℤ) ≤ (ps.map Lin.mul).length * 2 ^ 48 := by positivity
        have h4 : |((Form.eval a b (ps.map Lin.mul).flatten : ℤ) : ℚ)| ≤ 2 ^ 100 := by
          exact_mod_cast (by linarith : |Form.eval a b (ps.map Lin.mul).flatten| ≤ 2 ^ 100)
        rw [← Form.sum_eval, List.map_map] at h4
        simp only [Function.comp_def, Lin.eval_mul] at h4
        simp only [div_eq_mul_inv, List.sum_map_mul_right, abs_mul]
        norm_num at h4 ⊢
        linarith)
      K Z (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r1, r2⟩ := chain _ F1 n1
  obtain ⟨s1, s2⟩ := chain _ F2 n2
  have H := (r1.sub s1).round hr.faithful hA (by norm_num) (by norm_num)
  have L := (r2.sub s2).round hr.faithful hA (by norm_num) (by norm_num)
  have times : ∀ {x y v : ℚ} {u : Seen}, Same (-1) x y u v →
      Same (-1) x y (1 * u) (1 * v) ∧ Same (-1) (x + x) (y + y) (2 * u) (2 * v) := fun h =>
    ⟨⟨Gives.mul ⟨rfl, trivial⟩ h.eq, by simpa using h.grid, by simpa using h.lo, by simpa using h.hi⟩,
      ⟨Gives.mul ⟨rfl, trivial⟩ h.eq, by rw [two_mul]; exact h.grid.add h.grid, by linarith [h.lo], by linarith [h.hi]⟩⟩
  unfold lowCol
  split_ifs
  · exact ⟨((times H).1.round hr.faithful hA (by norm_num) (by norm_num)).eq,
      ((times L).1.round hr.faithful hA (by norm_num) (by norm_num)).eq⟩
  · exact ⟨((times H).2.round hr.faithful hA (by norm_num) (by norm_num)).eq,
      ((times L).2.round hr.faithful hA (by norm_num) (by norm_num)).eq⟩

include hri he

theorem products521_gives {k : ℕ} (hk : k < 11) :
    let ri' := fun x : Seen => ri x.val
    (∀ m κ : ℤ, (m = 3 ∧ κ = 24 * 2 ^ 48) ∨ (m = 4 ∧ κ = 26 * 2 ^ 48) ∨ (m = 5 ∧ κ = 28 * 2 ^ 48) →
      (∀ i < 11, ∀ j < 11, |a i * b j| ≤ m * (tight11 i * tight11 j)) →
      Gives (dblMul ρ ri' 521 11 (given (κ * 2 ^ 48)) a b e k) (dblMul rnd ri 521 11 (κ * 2 ^ 48) a b e k)) ∧
    ((∀ i < 11, ∀ j < 11, |a i * b j| ≤ 3 * (tight11 i * tight11 j)) →
      ((∀ i < 11, |a i| ≤ 2 ^ 51) → (∀ i < 11, |b i| ≤ 2 ^ 51) →
        Gives (dblTail ρ ri' 521 11 (given (3 * 2 ^ 99)) e (symCol ρ a b) k)
          (dblTail rnd ri 521 11 (3 * 2 ^ 99) e (symCol rnd a b) k)) ∧
      Gives (dblTail ρ ri' 521 11 (given 0) e (toepCol ρ a b) k) (dblTail rnd ri 521 11 0 e (toepCol rnd a b) k)) ∧
    ((∀ i < 11, ∀ j < 11, |a i * b j| ≤ 4 * (tight11 i * tight11 j)) →
      Gives (dblTail ρ ri' 521 11 (given 0) e (lowCol ρ a b) k) (dblTail rnd ri 521 11 0 e (lowCol rnd a b) k)) := by
  intro ri'
  have cols : ∀ {K : ℚ} {col : ℕ → ℚ × ℚ}, (∀ k < 11, ∃ h l : ℤ, col k = (K + (h : ℚ) * 2 ^ mixWidth 521 11 k, (l : ℚ)) ∧
      h * 2 ^ mixWidth 521 11 k + l = mixMul 521 11 a b k ∧ |l| ≤ 26 * 2 ^ 47 ∧ |h| ≤ 31 * 2 ^ 47) →
      ∃ h l, Columns 521 11 K col (mixMul 521 11 a b) (fun _ => 6 * (2 ^ 47 + 2 ^ 6)) h l := fun H => by
    choose! h l H using H
    exact ⟨h, l, by norm_num, by decide, fun k hk => (H k hk).1, fun k hk => (H k hk).2.1, fun k hk => by
      have := (H k hk).2.2.1; have := (H _ (prevLimb_lt hk)).2.2.2; linarith⟩
  refine ⟨fun m κ hm hab => ?_, fun hab => ⟨fun ha hb => ?_, ?_⟩, fun hab => ?_⟩
  · have ⟨G, hf⟩ : ∃ G, DblFits 521 11 48 G κ (fun k => m * mixMul 521 11 tight11 tight11 k)
        fun _ => 6 * (2 ^ 47 + 2 ^ 6) := by
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨48, by decide +kernel⟩
      · exact ⟨49, by decide +kernel⟩
      · exact ⟨49, by decide +kernel⟩
    obtain ⟨h, l, C⟩ := dblCol_columns hr hf fun k _ => column_le (by norm_num) hab k
    refine dblTail_gives hr.faithful hA hri ⟨rfl, trivial⟩ C he (fun k hk => ?_) hk
    have hκ : (0 : ℚ) ≤ κ ∧ (κ : ℚ) ≤ 28 * 2 ^ 48 := by
      rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    have t : ∀ i < 11, ∀ j < 11, 0 ≤ tight11 i * tight11 j ∧ tight11 i * tight11 j ≤ 2 ^ 95 := by decide +kernel
    have m5 : m ≤ 5 := by omega
    obtain ⟨s1, s2⟩ := chain_same hr.faithful hA (Us := dblTerms Seen 521 11 a b k) (Ps := dblTerms ℚ 521 11 a b k)
      (forall₂_map fun _ _ => .int _) (n := 11) (by simp [dblTerms])
      (by norm_num) (fun P hP => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hP
        refine ⟨grid_half _, ?_⟩
        have hi := List.mem_range.1 hi
        have hj := Nat.mod_lt (k + 11 - i) (show 0 < 11 by norm_num)
        have h1 := hab i hi _ hj
        have h2 := t i hi _ hj
        have h3 := mul_le_mul_of_nonneg_right m5 h2.1
        have : |mixWrap 521 11 i ((k + 11 - i) % 11) * (a i * b ((k + 11 - i) % 11))| ≤ 2 ^ 101 := by
          rw [abs_mul]; unfold mixWrap; split_ifs <;> norm_num at h1 h2 ⊢ <;> linarith
        exact_mod_cast this) le_rfl
      (Same.const (f := -1) (y := κ * 2 ^ (48 : ℕ)) ⟨κ * 2 ^ 49, by push_cast; norm_num; ring⟩)
      start_same.2 (by linarith [hκ.1]) (by linarith [hκ.2]) (by norm_num) (by norm_num)
    exact ⟨s1.eq, s2.eq⟩
  · obtain ⟨h, l, C⟩ := cols fun k hk => symCol_spec hr ha hb hab hk
    exact dblTail_gives hr.faithful hA hri ⟨rfl, trivial⟩ C he (fun k hk => symCol_range hr hA ha hb hab hk) hk
  · obtain ⟨h, l, C⟩ := cols fun k hk => by
      obtain ⟨h, l, h1, h2, h3, h4⟩ := toepCol_spec hr hab hk
      exact ⟨h, l, h1, h2, by linarith, h4⟩
    exact dblTail_gives hr.faithful hA hri ⟨rfl, trivial⟩ C he (fun k hk => toepCol_range hr hA hab hk) hk
  · obtain ⟨h, l, C⟩ := cols fun k hk => by
      obtain ⟨h, l, h1, h2, h3, h4⟩ := lowCol_spec hr hab hk
      exact ⟨h, l, h1, h2, by linarith, h4⟩
    exact dblTail_gives hr.faithful hA hri ⟨rfl, trivial⟩ C he (fun k hk => lowCol_range hr hA hab hk) hk

end P521

/-- The four multiplications for P-521 with the rounding `ρ`: each gives `a b + e` modulo `p` in tight limbs, and all is in order.
(`Limbs` keeps the factors within 53 bits; the four theorems say so.) -/
def Products521 (ρ : Seen → Seen) (ri : ℚ → ℤ) (a b e : ℕ → ℤ) : Prop :=
  let ri' := fun x : Seen => ri x.val
  let Right := fun out : ℕ → Seen => ∃ r : ℕ → ℤ, (∀ k < 11, Gives (out k) (r k) ∧ |r k| ≤ tight11 k) ∧
    mixVal 521 11 r ≡ mixVal 521 11 a * mixVal 521 11 b + mixVal 521 11 e [ZMOD 2 ^ 521 - 1]
  let Units := fun m : ℤ => ∀ i < 11, ∀ j < 11, |a i * b j| ≤ m * (tight11 i * tight11 j)
  let Limbs := fun B : ℤ => (∀ i < 11, |a i| ≤ B) ∧ ∀ i < 11, |b i| ≤ B
  (∀ m κ : ℤ, (m = 3 ∧ κ = 24 * 2 ^ 48) ∨ (m = 4 ∧ κ = 26 * 2 ^ 48) ∨ (m = 5 ∧ κ = 28 * 2 ^ 48) → Units m →
    Right (dblMul ρ ri' 521 11 (given (κ * 2 ^ 48)) a b e)) ∧
  (Units 3 → Limbs (2 ^ 51) → Right (dblTail ρ ri' 521 11 (given (3 * 2 ^ 99)) e (symCol ρ a b))) ∧
  (Units 3 → Limbs (2 ^ 50) → Right (dblTail ρ ri' 521 11 (given 0) e (toepCol ρ a b))) ∧
  (Units 4 → Limbs (2 ^ 49 + 2 ^ 8) → Right (dblTail ρ ri' 521 11 (given 0) e (lowCol ρ a b)))

theorem products521 {ri : ℚ → ℤ} (hr : Nearest rnd) (hA : Rounds (-1) 52 ρ rnd) (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2)
    {a b e : ℕ → ℤ} (he : ∀ k < 11, |e k| ≤ 6 * (2 ^ 47 + 2 ^ 6)) : Products521 ρ ri a b e := by
  have R := fun k (hk : k < 11) => products521_gives hr hA hri (a := a) (b := b) he hk
  refine ⟨fun m κ hm hab => ?_, fun hab hl => ?_, fun hab hl => ?_, fun hab hl => ?_⟩
  · obtain ⟨r, h1, h2⟩ := dblMul521 hr hri hm hab he
    exact ⟨r, fun k hk => ⟨((R k hk).1 m κ hm hab).eqTo (h1 k hk).1, (h1 k hk).2⟩, h2⟩
  · obtain ⟨r, h1, h2⟩ := symMul521 hr hri hl.1 hl.2 hab he
    exact ⟨r, fun k hk => ⟨(((R k hk).2.1 hab).1 hl.1 hl.2).eqTo (h1 k hk).1, (h1 k hk).2⟩, h2⟩
  · obtain ⟨r, h1, h2⟩ := (toepMul521 hr hri hl.1 hl.2 hab he).2.2
    exact ⟨r, fun k hk => ⟨((R k hk).2.1 hab).2.eqTo (h1 k hk).1, (h1 k hk).2⟩, h2⟩
  · obtain ⟨r, h1, h2⟩ := (toepMul521_four hr hri hl.1 hl.2 hab he).2.2
    exact ⟨r, fun k hk => ⟨((R k hk).2.2 hab).eqTo (h1 k hk).1, (h1 k hk).2⟩, h2⟩

/-- STATUS: under the hypotheses of `dblMul521`, `symMul521`, `toepMul521` and `toepMul521_four`, these four multiplications round nothing but
multiples of `1/2` up to `2^105` in size. As in the models, the factors and the sums of Toeplitz blocks are taken as exact. -/
theorem products521_range {ri : ℚ → ℤ} (hr : Nearest rnd) (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2) {a b e : ℕ → ℤ}
    (he : ∀ k < 11, |e k| ≤ 6 * (2 ^ 47 + 2 ^ 6)) : Products521 (watch (-1) 52 rnd) ri a b e :=
  products521 hr (watch_rounds _ _ _) hri he

/-- STATUS: the same with the rounding of the processor model, at scales from `2^-1021` to `2^917` that may depend on the value: the
results are right, and every rounding returns a normal number, or zero for zero. As in the models, the factors are taken as exact, and
`ri` is the exact rounding to an integer inside the reduction instruction (of which `reduce_eq` speaks). -/
theorem products521_binary64 (σ : ℚ → ℤ) (hσ : ∀ x, -1021 ≤ σ x ∧ σ x ≤ 917) {ri : ℚ → ℤ}
    (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2) {a b e : ℕ → ℤ} (he : ∀ k < 11, |e k| ≤ 6 * (2 ^ 47 + 2 ^ 6)) :
    Products521 (machine σ) ri a b e :=
  products521 rne_nearest (machine_rounds fun x => by have := hσ x; omega) hri he

/-- The record sees a rounding whose effect cancels. -/
example : ¬ (watch 0 0 rne (given (1 / 3)) - watch 0 0 rne (given (1 / 3))).ok := by
  rintro ⟨⟨-, ⟨k, hk⟩, -⟩, -⟩
  have : (1 : ℚ) = 3 * k := by simp only [given, zpow_zero] at hk; linarith
  have : (1 : ℤ) = 3 * k := by exact_mod_cast this
  omega

/-- The range matters: a link of a chain is exact at the scale `2^-96`, and at `2^-1100` and `2^930` it is not. -/
example :
    let ok := fun σ : ℤ => fmaLink (binary64 σ) (3 * 2 ^ 99, 0) ((2 ^ 48 - 1) * (2 ^ 48 - 3))
      = (3 * 2 ^ 99 + 2 ^ 96 - 2 ^ 50, 3)
    ok (-96) ∧ ¬ ok (-1100) ∧ ¬ ok 930 := by decide +kernel

end NistP.Limbs
