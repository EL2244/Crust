import Refine.GlazeNamed.Statement.Programs
import Refine.GlazeNamed.Proof.Game.Twist
import Refine.Glaze.Proof.Fixed
/-! # The programs of the code are the printed ones -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical MeasureTheory
open Common (Bytes Fq q Pad Pair Dig)
open Common.KeyOnly (Public)
open Fips204 (R Rq)
open Mldsa (read intProduct)
open _root_.JointTest (Chal)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Finset Rotation
open _root_.JointTest (polyMul conjugate)

/-- The routine at one row. -/
def rowRoutine (ρ : Row) (t : Shape) : RowRoutine ρ .spec :=
  { programs ρ (series t) with fix z e := (Sample.direction (List.ofFn fun j => (series t).normal (z j)))[e.val]! }
theorem routine_row {ρ : Row} (Δ : Dealer ρ) (t r) : (routine Δ t).row r = rowRoutine (Δ.row r) (t r) := rfl
/-- The key holds the rest x, on the scale and with the variances of the row. -/
def Holding (ρ : Row) (t : Nonce.Rest) (x : Pair) : Prop :=
  Flat t.x x ∧ t.scale = ρ.D ∧ t.v₁ = Spec.variance ρ 0 ∧ t.v₂ = Spec.variance ρ 2 ∧ t.v₀ = Spec.variance ρ 1
/-- A centred row has a third variance of its own. -/
def Split (ρ : Row) : Prop := ρ.dev₀ ≠ 0 → Spec.variance ρ 1 ≠ Spec.variance ρ 2
theorem split_rows : ∀ ρ ∈ rows, Split ρ := by unfold Split; decide +kernel
theorem Holding.plain {ρ t x} (h : Holding ρ t x) (sp : Split ρ) : t.v₀ = t.v₂ ↔ ρ.dev₀ = 0 := by
  rw [h.2.2.2.1, h.2.2.2.2]
  exact ⟨fun e => by_contra fun c => sp c e, fun e => by simp [Spec.variance, e]⟩
def latentOf (g : ℤ × (Fin 257 → ℤ)) (s : ℕ) : Latent := ⟨s, g.1, List.ofFn g.2⟩

theorem get_ofFn {n : ℕ} (z : Fin n → ℤ) (e : Fin n) : (List.ofFn z)[e.val]! = z e := by
  rw [getElem!_pos _ _ (by simp)]; simp
theorem sq_ofFn {n : ℕ} (z : Fin n → ℤ) : Glaze.sq (List.ofFn z) = ∑ j, z j ^ 2 := by
  rw [Glaze.sq, List.map_ofFn, List.sum_ofFn]; rfl
theorem sqrt_shift (a : ℤ) (s : ℕ) : (a * 2 ^ s).sqrt = ((Nat.sqrt (a.toNat * 2 ^ s) : ℕ) : ℤ) := by
  rw [Int.sqrt]; congr 2
  rcases le_total 0 a with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact_mod_cast Int.toNat_natCast (n * 2 ^ s)
  · rw [Int.toNat_eq_zero.2 h, Int.toNat_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg h (by positivity)), zero_mul]

theorem same_direction (z : Fin 257 → ℤ) (h1 : (2 ^ 74) ^ 2 ≤ ∑ j, z j ^ 2) (h2 : ∑ j, z j ^ 2 < (2 ^ 96) ^ 2) (e : Fin 257) :
    (Sample.direction (List.ofFn z))[e.val]! = Spec.direction z e := by
  unfold Sample.direction Spec.direction
  simp only [List.map_ofFn]
  rw [get_ofFn, sq_ofFn, sqrt_shift]
  generalize ∑ j, z j ^ 2 = S at h1 h2
  have lo : 2 ^ 106 ≤ Nat.sqrt (S.toNat * 2 ^ 64) := Nat.le_sqrt.2 (by omega)
  have hi : Nat.sqrt (S.toNat * 2 ^ 64) < 2 ^ 128 := Nat.sqrt_lt.2 (by omega)
  generalize Nat.sqrt (S.toNat * 2 ^ 64) = d at lo hi
  have q : (2 ^ 104 * 2 ^ 128 + 0) / d ≤ 2 ^ 126 := Nat.div_le_of_le_mul (by omega)
  have c : (((2 ^ 104 * 2 ^ 128 + 0) / d : ℕ) : ℤ) = 2 ^ 232 / (d : ℤ) := by push_cast; norm_num
  rw [longDiv_eq (by omega) hi (by norm_num), ← c]
  generalize (2 ^ 104 * 2 ^ 128 + 0) / d = v at q
  rw [Function.comp, Int.bmod_eq_of_le (by omega) (by omega)]
  rfl

theorem same_turn {r ω} (h : Turns r ω) (y : Fin 257 → ℤ) : Rotation.apply r (List.ofFn y) = List.ofFn (Spec.turned ω y) := by
  have key (L : List (Fin 257)) : ∀ n : Fin 257, L.foldr (fun t z i => z i - Spec.nearestUp
      ((2 * (∑ l, Spec.mirror ω t l * z l) * 2 ^ 40).tdiv (∑ l, Spec.mirror ω t l ^ 2) * Spec.mirror ω t i) 40)
      (fun i => -Spec.sign ω i * y i) n = (L.map Fin.val).foldr (fun t => reflect 40 r.vectors[t]! t)
        (fun i => (List.ofFn y)[i]! * -r.signs[i]!) n := by
    induction L with
    | nil => intro n; rw [List.foldr_nil, List.map_nil, List.foldr_nil, get_ofFn, (h n).1, mul_comm]
    | cons t L ih =>
      intro n
      have ht := t.isLt
      have l' : t.val + r.vectors[t.val]!.length = 257 := by rw [(h t).2.1]; omega
      have m (n : Fin 257) : Spec.mirror ω t n = pad t r.vectors[t.val]! n := (h t).2.2 n
      rw [List.foldr_cons, List.map_cons, List.foldr_cons]
      generalize List.foldr _ _ L = Z at ih ⊢
      generalize List.foldr _ _ (L.map Fin.val) = Z' at ih ⊢
      unfold reflect
      simp only [m, ih]
      rw [Fin.sum_univ_eq_sum_range (fun n => pad t _ n * Z' n), sum_pad _ _ _ l', Fin.sum_univ_eq_sum_range (fun n => pad t _ n ^ 2),
        show ∑ n ∈ range 257, pad t r.vectors[t.val]! n ^ 2 = _ from sq257_pad _ _ l']
      unfold pad
      split
      · rfl
      · rw [mul_zero]; exact sub_zero _
  rw [Rotation.apply, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map]
  exact congrArg _ (funext fun n => (key _ n).symm)

theorem product_fn (a b : R) (i : Fin 256) : (intProduct a b)[i] = polyMul (a[·]) (b[·]) i := by
  rw [intProduct, Fin.getElem_fin, Vector.getElem_ofFn]; rfl
theorem fn_ofFn (a : Fin 256 → ℤ) : (fun e : Fin 256 => (Vector.ofFn a)[e]) = a := funext fun e => by simp
theorem flat_poly {y w} (h : Flat y w) (p : Fin 11) : Spec.poly (Spec.flat w) p = fun k => (y[p.val]!)[k] := funext fun k => by
  have hk := k.isLt
  have hp := p.isLt
  have v : (finProdFinEquiv (p, k)).val = k.val + 256 * p.val := rfl
  rw [Fin.getElem_fin, ← getElem!_pos (y[p.val]!) k.val hk]
  unfold Spec.poly Spec.flat
  split
  · rw [h.1]; dsimp only; rw [v]; congr 2 <;> omega
  · rename_i c
    rw [h.2]; dsimp only; rw [v] at c ⊢
    rw [show 5 + (k.val + 256 * p.val - 5 * 256) / 256 = p.val by omega, show (k.val + 256 * p.val - 5 * 256) % 256 = k.val by omega]
theorem part_eq {t : Nonce.Rest} {x n w} (hx : Flat t.x x) (hn : Flat n w) (a b : ℕ) (S : Finset (Fin 11))
    (hS : Finset.Ico a b = S.map Fin.valEmbedding) (i : Fin 256) : Nonce.part t n a b i =
      ∑ p ∈ S, polyMul (conjugate (Spec.poly (Spec.flat x) p)) (Spec.poly (Spec.flat w) p) i := by
  rw [Nonce.part, hS, sum_map]
  refine sum_congr rfl fun p _ => ?_
  rw [product_fn, flat_poly hx, flat_poly hn, Nonce.adjoint, fn_ofFn]
  rfl
theorem wide_fn (a b : R) (i : Fin 256) : (Nonce.wide a b)[i] = Spec.wide (a[·]) (b[·]) i := by
  rw [Nonce.wide, Fin.getElem_fin, Vector.getElem_ofFn]; rfl

theorem same_centre {ρ t x} (g : Fin 257 → ℤ) {n : List R} {w} (sp : Split ρ) (h : Holding ρ t x) (hn : Flat n w) (i : Fin (11 * 256)) :
    ((Nonce.centres 5 6 t ((List.ofFn g).take 256) n)[i.val / 256]!)[i.val % 256]! =
      Spec.centre ρ x (t.inverse[·]) (t.phi[·]) g (Spec.flat w) i := by
  have pl := h.plain sp
  obtain ⟨hx, hs, h1, h2, h0⟩ := h
  have hi := i.isLt
  have e1 : (fun e : Fin 256 => ((List.ofFn g).take 256)[e.val]! * (2 : ℤ) ^ 16) = fun e => g e.castSucc * 2 ^ 16 := funext fun e => by
    have := e.isLt
    rw [getElem!_pos _ _ (by rw [List.length_take, List.length_ofFn]; omega), List.getElem_take, List.getElem_ofFn]; rfl
  have e2 : (fun e : Fin 256 => (Nonce.weighed 5 6 t n)[e]) = Spec.weighed ρ x (Spec.flat w) ρ.D := by
    rw [Nonce.weighed, fn_ofFn]
    funext e
    rw [Spec.weighed, Fin.sum_univ_three, add_assoc]
    simp only [Nonce.cut]
    by_cases c : ρ.dev₀ = 0
    · rw [if_pos (pl.2 c), part_eq hx hn 0 5 (univ.filter (Spec.part ρ · = 0)) (by simp only [Spec.part, c]; decide),
        part_eq hx hn 5 (5 + 6) (univ.filter (Spec.part ρ · = 2)) (by simp only [Spec.part, c]; decide),
        show univ.filter (Spec.part ρ · = 1) = ∅ by simp only [Spec.part, c]; decide, sum_empty, zero_mul, Int.zero_tdiv, zero_add, hs, h1, h2]
    · have c' : (ρ.dev₀ ≠ 0) = True := eq_true c
      rw [if_neg (mt pl.1 c), part_eq hx hn 0 5 (univ.filter (Spec.part ρ · = 0)) (by simp only [Spec.part, c']; decide),
        part_eq hx hn 5 (5 + 1) (univ.filter (Spec.part ρ · = 1)) (by simp only [Spec.part, c']; decide),
        part_eq hx hn (5 + 1) (5 + 6) (univ.filter (Spec.part ρ · = 2)) (by simp only [Spec.part, c']; decide), hs, h1, h2, h0]
  have e3 : Spec.flat w i = (n[i.val / 256]!)[i.modNat] := by
    have := congrFun (flat_poly hn i.divNat) i.modNat
    rwa [Spec.poly, show (i.divNat, i.modNat) = finProdFinEquiv.symm i from rfl, Equiv.apply_symm_apply] at this
  rw [Nonce.centres, getElem!_pos (List.map _ _) _ (by rw [List.length_map, List.length_range]; omega), List.getElem_map,
    List.getElem_range, getElem!_pos (Vector.ofFn _) (i.val % 256) (Nat.mod_lt _ (by norm_num)), Vector.getElem_ofFn]
  unfold Spec.centre Nonce.shift
  dsimp only
  rw [e3, product_fn, flat_poly hx, fn_ofFn]
  simp only [wide_fn, fn_ofFn, e1, e2]
  rfl

theorem same_padded (ρ : Row) (κ g s c) : Score.padded (inverseScale ρ) ρ.b (intProduct (.ofFn (selfAdjoint κ)) (chal c)) (latentOf g s) =
    Spec.padded ρ κ g.2 c := by
  have k : intProduct (.ofFn (selfAdjoint κ)) (chal c) = .ofFn (polyMul (selfAdjoint κ) c) := by
    rw [intProduct, chal]; simp only [Fin.getElem_fin, Vector.getElem_ofFn]; rfl
  have a (e : Fin 256) : (List.ofFn g.2)[e.val]! = g.2 e.castSucc := get_ofFn g.2 e.castSucc
  have b : (List.ofFn g.2)[256]! = g.2 (Fin.last 256) := get_ofFn g.2 (Fin.last 256)
  unfold Score.padded Spec.padded latentOf
  simp only [k, a, b, Vector.toList_ofFn, sq_ofFn, sqrt_shift, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl

end Refine.Glaze.Play
