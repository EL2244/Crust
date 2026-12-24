import Rime.Counted.Proof.Steering.Loop
import Rime.Model.Functions
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace Rime.Counted.Steering.In
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig scale modq high sampleInBall w1Encode modpm ringMul)
open Common.Negacyclic (divNat_pair modNat_pair pair_div_mod)
open Cost.Data (code)
open scoped Rime.Counted.Steering.In.Quick
variable {α β : Type} {c c' : _root_.Cost.Code} {a b k m m' n N : ℕ}

abbrev Grid := Fin 6 → Fin 256 → ℕ
def phaseN (x : Fq) : ℕ := (x.val * 2 ^ 16 + 4190208) / q
theorem phaseN_le (x : Fq) : phaseN x ≤ 65536 := by
  have := ZMod.val_lt x; unfold phaseN; simp only [q] at *; omega
def ext (M : ℕ) (P : Fin 256 → ℕ) (j : ℕ) : ℕ := if j / 2 ^ 8 % 2 ^ 1 = 1 then M - P (.ofNat _ (j % 2 ^ 8)) else P (.ofNat _ (j % 2 ^ 8))
theorem ext_cast {S : Type} [CommRing S] {M : ℕ} {P : Fin 256 → ℕ} {B : S} {u : Fin 256 → S} (h : ∀ k, P k ≤ M ∧ (P k : S) = B + u k)
    (hM : (M : S) = 2 * B) {e : ℕ} (he : e < 512) (k : Fin 256) :
    (ext M P (512 - e + k) : S) = B + if (k.val < e % 256) != (256 ≤ e) then -u (k - .ofNat 256 e) else u (k - .ofNat 256 e) := by
  have e1 : Fin.ofNat 256 ((512 - e + k) % 2 ^ 8) = k - .ofNat 256 e := Fin.ext (by
    have := k.isLt; rw [Fin.val_sub, Fin.val_ofNat, Fin.val_ofNat]; omega)
  have e2 : (512 - e + k) / 2 ^ 8 % 2 ^ 1 = 1 ↔ ((k.val < e % 256) != (256 ≤ e)) = true := by
    have := k.isLt; by_cases g : k.val < e % 256 <;> by_cases g' : 256 ≤ e <;> simp [g, g'] <;> omega
  simp only [ext, e1, e2]
  split_ifs
  · rw [Nat.cast_sub (h _).1, (h _).2, hM]; ring
  · exact (h _).2
theorem ext_le {M : ℕ} {P : Fin 256 → ℕ} (h : ∀ k, P k ≤ M) (j : ℕ) : ext M P j ≤ M := by
  unfold ext; split_ifs; exacts [Nat.sub_le .., h _]
def Shows (G : Grid) (P : Phase) : Prop := ∀ i k, G i k ≤ 65536 ∧ (G i k : ZMod (2 ^ 16)) = P (finProdFinEquiv (i, k))
theorem Shows.turn {G : Grid} {P : Phase} (h : Shows G P) {e : ℕ} (he : e < 512) (i : Fin 6) (k : Fin 256) :
    Rime.turn P e (finProdFinEquiv (i, k)) = (ext 65536 (G i) (512 - e + k) : ℕ) := by
  rw [ext_cast (B := 0) (u := fun k => P (finProdFinEquiv (i, k))) (fun k => ⟨(h i k).1, by rw [(h i k).2, zero_add]⟩) (by decide) he]
  simp only [Rime.turn, divNat_pair, modNat_pair, zero_add]
theorem co_cast (x : ℕ) : co (x : ZMod (2 ^ 16)) = (x + 8) / 2 ^ 4 % 2 ^ 8 := by
  rw [co, show (x + 8 : ZMod (2 ^ 16)) = (x + 8 : ℕ) by push_cast; rfl, ZMod.val_natCast]; omega
theorem xor_128 : ∀ x < 256, x ^^^ 128 = (x + 128) % 256 := by decide +kernel
def radius (hid : ℕ) : ℕ := ((hid ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 4096 + q / 2) / q
theorem radius_le {hid : ℕ} (h : hid < 2 ^ 15) : radius hid ≤ 43 := by
  have : (hid ^ 2 + 49 * 2 ^ 26 / 12).sqrt < 36713 := Nat.sqrt_lt.2 (by have := Nat.pow_lt_pow_left h two_ne_zero; norm_num at *; omega)
  unfold radius; simp only [q]; omega
def scoreAt (r : ℕ) (g : Fin 256) : ℕ := (r - min g.val (256 - g.val)) ^ 2
def rowOf (S : Fin 256 → ℕ) (x y : Fin 256) : ℕ := S (.ofNat _ ((x.val + y.val) % 2 ^ 8))
def rowsAt (R : Fin 256 → Fin 256 → ℕ) (W A : Grid) (h : Fin 8) (k : ℕ) : Six (Fin 256 → ℕ) :=
  six fun i => R (.ofNat _ ((W i (.ofNat _ (k % 2 ^ 8)) + ext 65536 (A i) (512 - h + k) + 2056) / 2 ^ 4 % 2 ^ 8))
def keysAt (A : Grid) (j : ℕ) : Six (Fin 256) := six fun i => .ofNat _ ((ext 65536 (A i) j + 8) / 2 ^ 4 % 2 ^ 8)
def scoreOf (X : Fin 8 → ℕ → Six (Fin 256 → ℕ)) (Y : Fin 513 → ℕ → Six (Fin 256)) (κ : Fin 4096) : ℕ :=
  ∑ k ∈ range 256, hit (X (.ofNat _ (κ / 2 ^ 9)) k) (Y (.ofNat _ (512 - κ % 2 ^ 9)) k)
theorem least_eq (l : List α) {f : α → ℤ} (g : α → ℕ) (h : ∀ a ∈ l, f a = g a) : least l f = l.argmin g := by
  unfold least List.argmin
  suffices ∀ b : Option α, (∀ x ∈ b, f x = g x) → l.foldl (fun b a => some (b.elim a fun b => if f a < f b then a else b)) b =
      l.foldl (List.argAux fun b c => g b < g c) b from this none (by simp)
  induction l with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    intro b hb
    have ha := h a (by simp)
    have : some (b.elim a fun b => if f a < f b then a else b) = List.argAux (fun b c => g b < g c) b a := by
      cases b with
      | none => rfl
      | some b => simp only [Option.elim, List.argAux, ha, hb b rfl, Nat.cast_lt]; split_ifs <;> rfl
    rw [List.foldl_cons, List.foldl_cons, ← this]
    refine ih (fun x e => h x (by simp [e])) _ fun x e => ?_
    cases e; cases b with
    | none => exact ha
    | some b => simp only [Option.elim]; split_ifs; exacts [ha, hb b rfl]
theorem sum_places {M : Type} [AddCommMonoid M] (f : Fin (n * 256) → M) : ∑ p, f p = ∑ k : Fin 256, ∑ i, f (finProdFinEquiv (i, k)) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, sum_comm]
theorem best_eq {P : Phases} {W A₀ A₁ : Grid} (hW : Shows W (P.w[·])) (h₀ : Shows A₀ (P.a0[·])) (h₁ : Shows A₁ (P.a1[·])) (hid : ℕ) :
    P.best hid = ((List.finRange 4096).argmin
      (scoreOf (rowsAt (rowOf (scoreAt (radius hid))) W A₁) fun j k => keysAt A₀ (j + k))).getD 0 := by
  simp only [Phases.best]
  rw [least_eq _ (scoreOf (rowsAt (rowOf (scoreAt (radius hid))) W A₁) fun j k => keysAt A₀ (j + k)) fun κ _ => ?_]
  have := κ.isLt
  rw [Fin.getElem_fin, Vector.getElem_ofFn, sum_places, scoreOf, sum_range, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [rowsAt, keysAt, hit_six, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have e1 : Fin.ofNat 256 (k.val % 2 ^ 8) = k := Fin.ext (by have := k.isLt; rw [Fin.val_ofNat]; omega)
  have e2 : (Fin.ofNat 8 (κ / 2 ^ 9)).val = κ / 512 := by rw [Fin.val_ofNat]; omega
  have e3 : (Fin.ofNat 513 (512 - κ % 2 ^ 9)).val = 512 - κ % 512 := by rw [Fin.val_ofNat]; omega
  simp only [Phases.a, Phases.b, h₀.turn (show κ.val % 512 < 512 by omega), h₁.turn (show κ.val / 512 < 512 by omega), e1, e2, e3,
    ← (hW i k).2, ← Nat.cast_add, co_cast, rowOf, scoreAt, Fin.val_ofNat]
  rw [xor_128 _ (by omega)]
  generalize W i k + ext 65536 (A₁ i) (512 - κ / 512 + k) = x
  generalize ext 65536 (A₀ i) (512 - κ % 512 + k) = y
  have e4 : (x + 2056) / 2 ^ 4 % 2 ^ 8 % 256 = ((x + 8) / 2 ^ 4 % 2 ^ 8 + 128) % 256 := by omega
  rw [e4, show (y + 8) / 2 ^ 4 % 2 ^ 8 % 256 = (y + 8) / 2 ^ 4 % 2 ^ 8 by omega]
  generalize ((x + 8) / 2 ^ 4 % 2 ^ 8 + 128) % 256 + (y + 8) / 2 ^ 4 % 2 ^ 8 = g
  rw [show g % 2 ^ 8 % 256 = g % 256 by omega]
  have : g % 256 < 256 := by omega
  generalize g % 256 = g at *
  change max ((radius hid : ℤ) - _) 0 ^ 2 = _
  rw [Nat.cast_pow]; congr 1
  split_ifs
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg (by omega)]; omega
end Rime.Counted.Steering.In
