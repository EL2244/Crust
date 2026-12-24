/- An instance at the scheme's parameters: the key, address and randomness of a test vector are good, and Addr and Enc give its bytes. -/
import IntegerNoise
import VectorData
set_option linter.deprecated false
namespace DiversifiedKem
open Finset

/-! Polynomials packed into numbers, so that the kernel multiplies them as integers. -/
def ev (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ev B f n + f n * B ^ n
def dig (B n i : ℕ) : ℕ := n / B ^ i % B
/-- f n, with n evaluated first -/
def force (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun k _ => f (k + 1)) n
theorem force_eq (n : ℕ) (f : ℕ → ℕ) : force n f = f n := by cases n <;> rfl

theorem ev_sum (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ev B f n = ∑ i ∈ range n, f i * B ^ i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ev, ih, sum_range_succ]
theorem dig_ev (B : ℕ) (n : ℕ) : ∀ (f : ℕ → ℕ) (_ : ∀ i, f i < B) (m : ℕ), m < n → dig B (ev B f n) m = f m := by
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro f hf m hm
    have hB : 0 < B := by have := hf 0; omega
    have e : ev B f (n + 1) = f 0 + B * ev B (fun i => f (i + 1)) n := by
      rw [ev_sum, ev_sum, sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
      congr 1; exact sum_congr rfl fun i _ => by ring
    rw [e]
    cases m with
    | zero => simp [dig, Nat.mod_eq_of_lt (hf 0)]
    | succ m =>
      have := ih (fun i => f (i + 1)) (fun i => hf _) m (by omega)
      rw [← this, dig, dig, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hf 0), zero_add]

def lim (n i : ℕ) : ℕ := dig (2 ^ 32) n i
theorem lim_lt (n i : ℕ) : lim n i < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
def pol (n : ℕ) : P := fun i => lim n i
noncomputable def el (n : ℕ) : Rq := ofZ coq (pol n)
def packN (f : ℕ → ℕ) : ℕ := ev (2 ^ 32) (fun i => f i % 2 ^ 32) 256
theorem lim_packN (f : ℕ → ℕ) (i : Fin 256) : lim (packN f) i = f i % 2 ^ 32 :=
  dig_ev _ _ _ (fun _ => Nat.mod_lt _ (by norm_num)) i i.2
theorem toZ_el (n : ℕ) : toZ coq (el n) = pol n := by
  funext i
  have := lim_lt n i
  simp only [toZ, el, co_ofZ, pol, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt this]
theorem el_packN (p : P) (f : ℕ → ℕ) (h : ∀ i : Fin 256, (p i - f i) % 2 ^ 32 = 0) : ofZ coq p = el (packN f) := by
  apply coq.injective; funext i
  rw [el, co_ofZ, co_ofZ, cast_eq, pol, lim_packN]
  have := h i
  push_cast; omega

def addN (a b : ℕ) : ℕ := force a fun a => force b fun b => packN fun i => lim a i + lim b i
def subN (a b : ℕ) : ℕ := force a fun a => force b fun b => packN fun i => lim a i + 2 ^ 32 - lim b i
def epsN (B y t : ℕ) : ℕ := force y fun y => packN fun i => 2 ^ 32 + 2 ^ (31 - B) - (lim y i + lim t i) % 2 ^ (32 - B)
def wideN (a : ℕ) : ℕ := force a fun a => ev (2 ^ 96) (lim a) 256
def mulN (a b : ℕ) : ℕ := force (wideN a * wideN b) fun c =>
  packN fun i => dig (2 ^ 96) c i + 2 ^ 96 - dig (2 ^ 96) c (i + 256)
def dotN (a b : Fin 4 → ℕ) : ℕ := addN (addN (addN (mulN (a 0) (b 0)) (mulN (a 1) (b 1))) (mulN (a 2) (b 2))) (mulN (a 3) (b 3))

theorem el_add (a b : ℕ) : el a + el b = el (addN a b) := by
  rw [el, el, ← ofZ_add, addN, force_eq, force_eq]
  exact el_packN _ _ fun i => by simp [pol]
theorem el_sub (a b : ℕ) : el a - el b = el (subN a b) := by
  rw [el, el, ← ofZ_sub, subN, force_eq, force_eq]
  refine el_packN _ _ fun i => ?_
  have := lim_lt b i
  simp only [pol, Pi.sub_apply]; omega
theorem el_eps (B : ℕ) (hB : B = 5 ∨ B = 11 ∨ B = 12) (y t : ℕ) : eps coq B (el y) (pol t) = el (epsN B y t) := by
  rw [eps, toZ_el, epsN, force_eq]
  refine el_packN _ _ fun i => ?_
  simp only [pol]
  rcases hB with rfl | rfl | rfl <;> norm_num only <;> omega

def conv (a b : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range 256, ∑ j ∈ range 256, if i + j = k then a i * b j else 0
theorem ev_mul (B : ℕ) (a b : ℕ → ℕ) : ev B a 256 * ev B b 256 = ev B (conv a b) 512 := by
  simp only [ev_sum, conv, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_range.mpr (by omega)), pow_add]; ring
theorem conv_lt (a b k : ℕ) : conv (lim a) (lim b) k < 2 ^ 96 := by
  have h : ∀ i ∈ range 256, (∑ j ∈ range 256, if i + j = k then lim a i * lim b j else 0) ≤ 256 * 2 ^ 64 := fun i _ => by
    refine (sum_le_card_nsmul _ _ (2 ^ 64) fun j _ => ?_).trans (by simp)
    split_ifs
    · exact (Nat.mul_le_mul (lim_lt a i).le (lim_lt b j).le).trans (by norm_num)
    · exact Nat.zero_le _
  exact (sum_le_card_nsmul _ _ _ h).trans_lt (by simp)
theorem nc_conv (a b : ℕ) (k : Fin 256) :
    nc (pol a) (pol b) k = (conv (lim a) (lim b) k : ℤ) - conv (lim a) (lim b) (k + 256) := by
  simp only [nc, conv, sum_range, pol, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold sgn
  split_ifs <;> first | omega | simp
theorem el_mul (a b : ℕ) : el a * el b = el (mulN a b) := by
  rw [el, el, ← ofZ_nc, mulN, force_eq, wideN, wideN, force_eq, force_eq, ev_mul]
  refine el_packN _ _ fun i => ?_
  have hi := i.2
  rw [nc_conv, dig_ev _ _ _ (conv_lt a b) i (by omega), dig_ev _ _ _ (conv_lt a b) (i + 256) (by omega)]
  have := conv_lt a b (i + 256)
  omega
theorem el_dot (a b : Fin 4 → ℕ) : ∑ k, el (a k) * el (b k) = el (dotN a b) := by
  simp only [Fin.sum_univ_four, el_mul, el_add, dotN]

namespace Vector
/-- the oracles return the vector's values at this key, index and point -/
structure Returns (O : Ora Rq) (dk : W) (d : Ix) (G : (Fin 4 → Rq) × (Fin 4 → Rq) × Rq) : Prop where
  hTu : O.Tu = fun k => pol (Tu k)
  hTv : O.Tv = pol Tv
  hS : O.S dk = fun k => el (s k)
  hX : O.X d (O.F dk d) = (fun j k => el (A j k), fun j => pol (t j))
  hE : O.E dk d (O.F dk d) = fun j => el (e j)
  hG : G = (fun j => el (r j), fun k => el (e1 k), el e2)

def yb (j : Fin 4) : ℕ := addN (dotN (A j) s) (e j)
def yu (k : Fin 4) : ℕ := addN (dotN r fun j => A j k) (e1 k)
def yv : ℕ := addN (dotN r fun j => addN (yb j) (epsN 12 (yb j) (t j))) e2
def noise : ℕ := addN (addN (subN (dotN r fun j => addN (e j) (epsN 12 (yb j) (t j)))
  (dotN (fun k => addN (e1 k) (epsN 11 (yu k) (Tu k))) s)) e2) (epsN 5 yv Tv)
def seed : Seed := fun j => mu.testBit j

theorem noise_small : force noise (fun n => (range 256).sup fun i => (cen (lim n i)).natAbs) ≤ 2 ^ 29 := by
  decide +kernel
theorem b_bytes : ∀ j : Fin 4, force (yb j) (fun y => packN fun i => (Rd 12 (lim y i) (lim (t j) i)).toNat)
    = packN fun i => dig (2 ^ 12) b (4 * i + j) := by decide +kernel
theorem u_bytes : ∀ k : Fin 4, force (yu k) (fun y => packN fun i => (Rd 11 (lim y i) (lim (Tu k) i)).toNat)
    = packN fun i => dig (2 ^ 11) u (4 * i + k) := by decide +kernel
theorem v_bytes : force yv (fun y => packN fun i => ((Rd 5 (lim y i) (lim Tv i) + 16 * bit (C seed 6 i)) % 32).toNat)
    = packN fun i => dig (2 ^ 5) v i := by decide +kernel
/-- the secrets have the squared norms of typical narrow draws (1024 * 16 = 16384 on average) -/
theorem norms : ∑ k, ∑ i ∈ range 256, cen (lim (s k) i) ^ 2 = 17817 ∧ ∑ k, ∑ i ∈ range 256, cen (lim (r k) i) ^ 2 = 17160 := by
  decide +kernel

variable {O : Ora Rq} {dk : W} {d : Ix} {G : (Fin 4 → Rq) × (Fin 4 → Rq) × Rq} (h : Returns O dk d G)
include h
theorem lift_b (j : Fin 4) : LfR coq 12 ((Addr coq O dk d).b j) (pol (t j)) = el (addN (yb j) (epsN 12 (yb j) (t j))) := by
  simp only [Addr, h.hX, h.hS, h.hE, lf_rd coq 12 (Or.inr rfl), el_dot, el_add, el_eps 12 (by simp), yb]
theorem xi_eq : xi coq O dk d G = el noise := by
  simp only [xi, h.hX, h.hS, h.hE, h.hG, h.hTu, h.hTv, lift_b h, el_dot, el_add, el_sub,
    el_eps 5 (by simp), el_eps 11 (by simp), el_eps 12 (by simp), noise, yb, yu, yv]
omit h

/-- the hypotheses of good_accepts hold -/
theorem good (h : Returns O dk d G) : ∃ N : ℕ → ℤ, (∀ i : Fin 256, (N i : Zq) = coq (xi coq O dk d G) i) ∧
    Small4 256 (2 ^ 32 - 2 ^ 12) N := by
  refine ⟨fun i => cen (lim noise i), fun i => ?_, ?_⟩
  · rw [xi_eq h, el, co_ofZ, cast_eq]; exact (cen_spec _).2.2
  · have hs := noise_small
    rw [force_eq] at hs
    have v : ∀ i, i < 256 → |cen (lim noise i)| ≤ 2 ^ 29 := fun i hi => by
      have := (le_sup (f := fun i => (cen (lim noise i)).natAbs) (mem_range.mpr hi)).trans hs
      rw [← Int.natCast_natAbs]; exact_mod_cast this
    intro i j k l hi hj hk hl _ _ _ _ _ _
    linarith [v i hi, v j hj, v k hk, v l hl]

/-- every seed and label whose randomness is the vector's is accepted, with the right index, seed and key -/
theorem accepts (m : Seed) (hm : ∀ j, 247 ≤ j → m j = false) (ad : W) (cx : Ix → Option W)
    (h : Returns O dk d (coins coq O dk d m ad)) :
    Dec coq O dk (Enc coq O (Addr coq O dk d) m ad (cx d)).1 ad cx
      = some (d, m, (Enc coq O (Addr coq O dk d) m ad (cx d)).2) := by
  obtain ⟨N, h1, h2⟩ := good h
  exact good_accepts_Rq O dk d m ad cx hm N h1 h2

/-- such oracles exist, for all keys, indices, seeds and labels at once -/
theorem returns_holds : ∃ O : Ora Rq, ∀ dk d m ad, Returns O dk d (coins coq O dk d m ad) :=
  ⟨⟨fun k => pol (Tu k), pol Tv, fun _ k => el (s k), fun _ _ => 0, fun _ _ => (fun j k => el (A j k), fun j => pol (t j)),
    fun _ _ _ j => el (e j), fun _ => 0, fun _ _ _ _ _ => (fun j => el (r j), fun k => el (e1 k), el e2), fun _ _ => 0,
    fun _ _ _ _ _ _ => 0⟩, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem field (B : ℕ) (hB : B ≤ 32) (p : ℕ → ℤ) (n : ℕ) (w : ℕ → ℕ) (hp : ∀ i, 0 ≤ p i ∧ p i < 2 ^ 32)
    (e : packN (fun i => (p i).toNat) = packN fun i => dig (2 ^ B) n (w i)) (i : Fin 256) : p i = dig (2 ^ B) n (w i) := by
  have a := lim_packN (fun i => (p i).toNat) i
  rw [e, lim_packN] at a
  have c : dig (2 ^ B) n (w i) < 2 ^ 32 :=
    (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) hB)
  have := hp i
  omega

/-- Addr and Enc give the bytes that the reference program gives -/
theorem bytes (ad : W) (cx : Option W) (h : Returns O dk d (coins coq O dk d seed ad)) :
    (∀ j i, (Addr coq O dk d).b j i = dig (2 ^ 12) b (4 * i + j)) ∧
    (∀ k i, (Enc coq O (Addr coq O dk d) seed ad cx).1.u k i = dig (2 ^ 11) u (4 * i + k)) ∧
    ∀ i, (Enc coq O (Addr coq O dk d) seed ad cx).1.v i = dig (2 ^ 5) v i := by
  have hG : O.Gc seed ad (Addr coq O dk d).d (Addr coq O dk d).g (O.H (Addr coq O dk d).b) = _ := h.hG
  have hX : O.X (Addr coq O dk d).d (Addr coq O dk d).g = _ := h.hX
  refine ⟨fun j i => ?_, fun k i => ?_, fun i => ?_⟩
  · have e := b_bytes j
    rw [force_eq] at e
    simp only [Addr, h.hX, h.hS, h.hE, el_dot, el_add, RdR, toZ_el, pol]
    exact field 12 (by norm_num) (fun i => Rd 12 (lim (yb j) i) (lim (t j) i)) b (fun i => 4 * i + j)
      (fun i => by unfold Rd; norm_num only; omega) e i
  · have e := u_bytes k
    rw [force_eq] at e
    simp only [Enc, hG, hX, h.hTu, el_dot, el_add, RdR, toZ_el, pol]
    exact field 11 (by norm_num) (fun i => Rd 11 (lim (yu k) i) (lim (Tu k) i)) u (fun i => 4 * i + k)
      (fun i => by unfold Rd; norm_num only; omega) e i
  · have e := v_bytes
    rw [force_eq] at e
    simp only [Enc, hG, hX, h.hTv, lift_b h, el_dot, el_add, RdR, toZ_el]
    exact field 5 (by norm_num) (fun i => (Rd 5 (lim yv i) (lim Tv i) + 16 * bit (C seed 6 i)) % 32) v (fun i => i)
      (fun i => by omega) e i

#print axioms norms
#print axioms good
#print axioms accepts
#print axioms returns_holds
#print axioms bytes
end Vector
end DiversifiedKem
