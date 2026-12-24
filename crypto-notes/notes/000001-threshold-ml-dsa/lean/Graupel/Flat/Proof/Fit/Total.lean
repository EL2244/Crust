import Graupel.Flat.Proof.Plan.Smudge
import Graupel.Flat.Proof.Fit.Bounds
/-! # Flat Graupel: the honest values and the known amount add up to the value on the whole phase -/
noncomputable section
namespace Graupel.Flat.Shift
open Classical Finset Function Common
open Graupel.Proof
variable {C S : Finset Party} {d : Dealt}

/-- All 128 parties, with a threshold just above the number of corrupt ones. -/
def roster (C : Finset Party) : Offsets.Setting ZQ Unit 128 :=
  ⟨fun i => (i.val + 1 : ℕ), fun _ => max 128 (#C + 1), fun _ => #C + 1, fun _ => C, .pure ()⟩
theorem roster_fits : (roster C).Fits := Offsets.meets _ _ (fun _ => rfl) (fun _ => le_max_right ..) fun _ => Nat.lt_succ_self _
theorem away_eq (j) : away C j = (roster C).ell 0 j := (Offsets.Setting.ell_eq (G := roster C) 0 j).symm
theorem weights (few : #C < #S) : ∑ j ∈ S \ C, lagrange S j * away C j = 1 := by
  have all : ∑ j ∈ S, lagrange S j * away C j = 1 := by
    simp only [away_eq]
    exact roster_fits.sum_lam (r := 0) (S := S) ⟨fun j _ => j.2.trans_le (le_max_left ..), few⟩
  rw [← all]
  refine sum_subset sdiff_subset fun j hj h => ?_
  rw [away_eq, roster_fits.ell_corrupt (r := 0) (by by_contra n; exact h (mem_sdiff.2 ⟨hj, n⟩)), mul_zero]
theorem sum_least {M : Type} [AddCommMonoid M] (h : S.Nonempty) (c : M) :
    ∑ j ∈ S, (if IsLeast (S : Set Party) j then c else 0) = c :=
  (sum_eq_single_of_mem _ (min'_mem S h) fun _ _ hk => if_neg fun e => hk (e.unique (isLeast_min' S h))).trans
    (if_pos (isLeast_min' S h))

/-- A value for the phase of each ciphertext, and one for the constant Q / P ^ 4. -/
abbrev Whole := (Ciphertext → RQ) × ZQ
def piece (S : Finset Party) (j : Party) (x : RQ) : Whole :=
  (part S j x, if IsLeast (S : Set Party) j then roundedQuotient P4 else 0)
def whole (κ : Keys) : Whole := (phase κ.ok, roundedQuotient P4)
theorem pieces (few : #C < #S) : ∑ j ∈ S \ C, piece S j (d.share C j) + (∑ j ∈ S, piece S j 0 - ∑ j ∈ S \ C, piece S j (d.z j)) =
    whole d.κ := by
  have ne : S.Nonempty := card_pos.1 (by omega)
  refine Prod.ext (funext fun ct => ?_) ?_
  · have a (j) : lagrange S j • d.share C j = (lagrange S j * away C j) • ringElement d.κ.ok + lagrange S j • d.z j := by
      simp only [Dealt.share, Algebra.smul_def, map_mul]; ring
    have z (j) : lagrange S j • (0 : RQ) = 0 := by rw [Algebra.smul_def, mul_zero]
    have w : ∑ j ∈ S \ C, (lagrange S j * away C j) • ringElement d.κ.ok = ringElement d.κ.ok := by
      simp only [Algebra.smul_def]; rw [← sum_mul, ← map_sum, weights few, map_one, one_mul]
    simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_sum, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, piece, part, a, z,
      sum_add_distrib, sum_const_zero, sum_least ne, ← mul_sum, w, whole, phase]
    ring
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_sum, piece, sum_least ne, whole]
    ring

/-- The values y are the plaintext r, within the cap of the message. -/
def Near (m : Masked) (y : Fin m.size → ZQ) (r : Fin m.size → ℝ) : Prop :=
  ∃ e : Fin m.size → ℝ, ∑ i, (m.modulus * e i) ^ 2 ≤ m.cap ∧ ∀ i, EqModOne (y i) (r i + e i)
variable {m : Masked} {r : Fin m.size → ℝ}
theorem fit_of (few : #C < #S) (f : Whole → Fin m.size → ZQ) (add : ∀ y y', f (y + y') = f y + f y')
    (h : Near m (f (whole d.κ)) r) : Fit C d S m (fun j x => f (piece S j x)) r := by
  obtain ⟨e, he, a⟩ := h
  refine ⟨e, he, fun i => ?_⟩
  have := congrFun (congrArg (AddMonoidHom.mk' f add) (pieces (d := d) few)) i
  simp only [map_add, map_sub, map_sum, AddMonoidHom.mk'_apply] at this
  rw [← Finset.sum_apply]
  exact (show _ + missing C d S m (fun j x => f (piece S j x)) i = _ from this) ▸ a i
theorem near_norm {y : Fin m.size → ZQ} {c b : ℝ} (h : Within y r c) (c0 : 0 ≤ c) (l : m.modulus * c ≤ b) (cap : b ^ 2 ≤ m.cap) :
    Near m y r := by
  obtain ⟨e, he, a⟩ := h
  refine ⟨e, ?_, a⟩
  simp only [mul_pow, ← mul_sum]
  exact ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (mul_pow ..).symm).trans
    ((pow_le_pow_left₀ (by positivity) l 2).trans cap)
theorem near_each {y : Fin m.size → ZQ} {c b : ℝ} (h : ∀ i, Close (y i) (r i) c) (l : m.modulus * c ≤ b)
    (cap : m.size * b ^ 2 ≤ m.cap) : Near m y r := by
  choose e he a using h
  refine ⟨e, (sum_le_card_nsmul _ _ (b ^ 2) fun i _ => ?_).trans (by rwa [card_univ, Fintype.card_fin, nsmul_eq_mul]), a⟩
  have : |m.modulus * e i| ≤ b := by
    rw [abs_mul, Nat.abs_cast]; exact (mul_le_mul_of_nonneg_left (he i) (Nat.cast_nonneg _)).trans l
  exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2

/-! ## The maps of a party, on any values for the phases -/
variable (E : Evaluator) (T : Table) (b : E.Block) (k : Fin 7) (y y' : Whole)
def keyOf (n : Fin 42) : ZQ := P ^ 3 * coefficients (y.1 (E.ctGate b k ⟨n / 14, by omega⟩)) ⟨16 * (n % 14), by omega⟩
def nonceOf : Fin (5 * 256 + 6 * 256) → ZQ := readNonce k (fun g => y.1 (E.ctNonce b g)) +
  Fin.append 0 fun i => ∑ n, ((T.wMatrix i n).valMinAbs : ZQ) * keyOf E b k y n
def valueOf (ct : Ciphertext) (_ : Fin 1) : ZQ := coefficients (y.1 ct) 0
def unlockOf : Fin (11 * 256) → ZQ := E.readKey k fun g => y.1 (E.ctUnlock b g)
def responseOf (c : Challenge) : Vec 5 ZQ := fun i => coefficients (y.1 (T.ctResponse c)) (i.castLE (by decide)) +
  ∑ m, ringMul (fun e => ((T.zMatrix i.divNat m e).valMinAbs : ZQ)) (unlockOf E b k y) m i.modNat
def lastOf (X : LastStream) (π : Fin 1408) (n : Fin 43) (v : Vec 4 ZQ) : ZQ :=
  lockDot (fun c i => ((X ⟨π / 256, by omega⟩ n c i).valMinAbs : ZQ)) v ⟨π % 256, by omega⟩
def signOf (n : ℕ) : ZQ := if h : n < 11 * 256 then unlockOf E b k y ⟨n, h⟩ else y.2
def lockOf (size : ℕ) (B : Fin 4 → LockMatrix) (X : LastStream) (ct : Fin 8 → Ciphertext) (π : Fin 1408) : ZQ :=
  ∑ m : Fin 4, P ^ m.val * lockProduct (B m) (lockColumns (coefficients (y.1 (ct (m.castLE (by decide)))))) (π.castLE (by decide)) +
    lastOf X π 0 (lockColumns (coefficients (y.1 (ct 4)))) +
    ∑ c : Fin 3, ∑ l, lastOf X π (entryOf c l).succ (windowColumns l (coefficients (y.1 (ct (c.natAdd 5))))) +
    ∑ m ∈ range (lockBits size), signWeight size m * signOf E b k y (lockBits size * π + m)

theorem keyOf_add : keyOf E b k (y + y') = keyOf E b k y + keyOf E b k y' := funext fun n => by
  simp only [keyOf, Prod.fst_add, Pi.add_apply, map_add, mul_add]
theorem append_add {n n' : ℕ} (u v : Fin n' → ZQ) :
    Fin.append (0 : Fin n → ZQ) (u + v) = Fin.append 0 u + Fin.append 0 v := funext fun i => by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
theorem nonceOf_add : nonceOf E T b k (y + y') = nonceOf E T b k y + nonceOf E T b k y' := by
  unfold nonceOf
  generalize readNonce k = L
  rw [add_add_add_comm, ← map_add, ← append_add]
  exact congrArg₂ HAdd.hAdd rfl
    (congrArg _ (funext fun i => by simp only [Pi.add_apply, keyOf_add, mul_add, sum_add_distrib]))
theorem valueOf_add (ct) : valueOf (y + y') ct = valueOf y ct + valueOf y' ct := funext fun n => by
  simp only [valueOf, Prod.fst_add, Pi.add_apply, map_add]
theorem unlockOf_add : unlockOf E b k (y + y') = unlockOf E b k y + unlockOf E b k y' := by
  unfold unlockOf; rw [← map_add]; rfl
theorem responseOf_add (c) : responseOf E T b k (y + y') c = responseOf E T b k y c + responseOf E T b k y' c := funext fun n => by
  simp only [responseOf, Prod.fst_add, Pi.add_apply, map_add, unlockOf_add, ringMul, mul_add, sum_add_distrib]
  ring
theorem window_add (l) (v w : Vec 60 ZQ) : windowColumns l (v + w) = windowColumns l v + windowColumns l w :=
  Two.Up.columns_add ..
theorem lastOf_add (X π n v w) : lastOf X π n (v + w) = lastOf X π n v + lastOf X π n w := by
  simp only [lastOf, lockDot, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem product_add (B v w π) : lockProduct B (v + w) π = lockProduct B v π + lockProduct B w π := by
  simp only [lockProduct, lockDot, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem signOf_add (n) : signOf E b k (y + y') n = signOf E b k y n + signOf E b k y' n := by
  unfold signOf; split_ifs
  · rw [unlockOf_add, Pi.add_apply]
  · rfl
theorem lockOf_add (size B X ct) : lockOf E b k (y + y') size B X ct = lockOf E b k y size B X ct + lockOf E b k y' size B X ct :=
  funext fun n => by
    simp only [lockOf, Prod.fst_add, Pi.add_apply, map_add, Two.Up.columns_add, window_add, lastOf_add, product_add, signOf_add,
      mul_add, sum_add_distrib]
    ring
end Graupel.Flat.Shift
