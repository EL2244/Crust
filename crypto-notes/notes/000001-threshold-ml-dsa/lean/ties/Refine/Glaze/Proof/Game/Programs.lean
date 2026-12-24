import Refine.Glaze.Statement.GamePrograms
import Refine.Glaze.Proof.Game.Twist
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series
open Finset Rotation
open _root_.JointTest (polyMul conjugate)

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

theorem same_centre {ρ t x} (g : Fin 257 → ℤ) {n : List R} {w} (h : Holding ρ t x) (hn : Flat n w) (i : Fin (11 * 256)) :
    ((Nonce.centres 5 6 t ((List.ofFn g).take 256) n)[i.val / 256]!)[i.val % 256]! =
      Spec.centre ρ x (t.inverse[·]) (t.phi[·]) g (Spec.flat w) i := by
  obtain ⟨hx, hs, h1, h2, h0⟩ := h
  have hi := i.isLt
  have e1 : (fun e : Fin 256 => ((List.ofFn g).take 256)[e.val]! * (2 : ℤ) ^ 16) = fun e => g e.castSucc * 2 ^ 16 := funext fun e => by
    have := e.isLt
    rw [getElem!_pos _ _ (by rw [List.length_take, List.length_ofFn]; omega), List.getElem_take, List.getElem_ofFn]; rfl
  have e2 : (fun e : Fin 256 => (Nonce.weighed 5 6 t n)[e]) = fun e => ∑ b : Bool,
      ((∑ p ∈ univ.filter fun p : Fin 11 => decide (5 ≤ p.val) = b, polyMul (conjugate (Spec.poly (Spec.flat x) p))
        (Spec.poly (Spec.flat w) p) e) * ((Spec.variance ρ b).2 * 2 ^ 96)).tdiv ((Spec.variance ρ b).1 * ρ.D) := by
    rw [Nonce.weighed, fn_ofFn]
    funext e
    rw [if_pos h0, Nonce.cut, Nonce.cut, Fintype.sum_bool, add_comm, part_eq hx hn 0 5 (univ.filter fun p : Fin 11 => decide (5 ≤ p.val) = false) (by decide),
      part_eq hx hn 5 (5 + 6) (univ.filter fun p : Fin 11 => decide (5 ≤ p.val) = true) (by decide), hs, h1, h2]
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

theorem samePrograms : SamePrograms :=
  ⟨same_direction, fun _ _ _ _ _ h => mirrors_of h, fun _ _ y h => same_turn h y, fun _ _ _ g _ _ h hn => same_centre g h hn,
    same_padded, fun _ _ => rfl⟩

end Refine.Glaze.Play
