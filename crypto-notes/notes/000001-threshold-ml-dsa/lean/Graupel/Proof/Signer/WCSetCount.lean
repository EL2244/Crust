import Common.Laws
import Graupel.Proof.Gauss.Lemmas.MoulinTrackedInstDl
import Shared.Gauss.Lemmas.GadgetFreshGraupel
import Moulin.Statement.Field
open Common Moulin
noncomputable section
namespace Graupel.Proof.Signer.W.Chain.Cell
open Classical Finset

def ph (x : Fq) : ZMod (2 ^ 14) := ((2 ^ 15 * x.val + q) / (2 * q) : ℕ)
def spot (x : Fq) : ℕ := (2 ^ 15 * x.val + q) % (2 * q) / 2 ^ 15
theorem spot_lt (x : Fq) : spot x < 512 := by
  have := Nat.mod_lt (2 ^ 15 * x.val + q) (by norm_num : 2 * Common.q > 0)
  unfold spot; generalize (2 ^ 15 * x.val + q) % (2 * q) = r at *
  norm_num at *; omega
theorem spot_arith (t t' : ℕ) (ht : t < 8380417) (ht' : t' < 8380417)
    (h : (32768 * t + 8380417) / 16760834 % 16384 = (32768 * t' + 8380417) / 16760834 % 16384)
    (h2 : (32768 * t + 8380417) % 16760834 / 32768 = (32768 * t' + 8380417) % 16760834 / 32768) : t = t' := by
  have k := Nat.div_add_mod (32768 * t + 8380417) 16760834
  have k' := Nat.div_add_mod (32768 * t' + 8380417) 16760834
  have l := Nat.mod_lt (32768 * t + 8380417) (by norm_num : 16760834 > 0)
  have l' := Nat.mod_lt (32768 * t' + 8380417) (by norm_num : 16760834 > 0)
  generalize (32768 * t + 8380417) / 16760834 = n at *
  generalize (32768 * t' + 8380417) / 16760834 = n' at *
  generalize (32768 * t + 8380417) % 16760834 = r at *
  generalize (32768 * t' + 8380417) % 16760834 = r' at *
  have j := Nat.div_add_mod r 32768
  have j' := Nat.div_add_mod r' 32768
  have m := Nat.mod_lt r (by norm_num : 32768 > 0)
  have m' := Nat.mod_lt r' (by norm_num : 32768 > 0)
  generalize r / 32768 = a at *
  generalize r' / 32768 = a' at *
  generalize r % 32768 = b at *
  generalize r' % 32768 = b' at *
  subst h2
  have hn : n ≤ 16384 := by omega
  have hn' : n' ≤ 16384 := by omega
  have : n = n' ∨ (n = 0 ∧ n' = 16384) ∨ (n = 16384 ∧ n' = 0) := by omega
  rcases this with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
theorem eq_of_ph {x x' : Fq} (h : ph x = ph x') (h2 : spot x = spot x') : x = x' :=
  ZMod.val_injective _ (spot_arith _ _ (ZMod.val_lt x) (ZMod.val_lt x') ((ZMod.natCast_eq_natCast_iff' ..).1 h) h2)

def pairOf (a : Fp) (x y : ZMod (2 ^ 14)) : ZMod (2 ^ 14) × ZMod (2 ^ 14) :=
  let W : Fp := (x.val + 2 ^ 21 * y.val : ℕ) + a
  ((W.val : ℕ), (W.val / 2 ^ 21 : ℕ))
def wraps (a : Fp) (x y : ZMod (2 ^ 14)) : Bool := decide (x.val + 2 ^ 21 * y.val + a.val < Moulin.P)
theorem pair_arith (x y x' y' a : ℕ) (hx : x < 16384) (hy : y < 16384) (hx' : x' < 16384) (hy' : y' < 16384)
    (ha : a < 16476570255361)
    (hc : x + 2097152 * y + a < 16476570255361 ↔ x' + 2097152 * y' + a < 16476570255361)
    (h1 : (x + 2097152 * y + a) % 16476570255361 % 16384 = (x' + 2097152 * y' + a) % 16476570255361 % 16384)
    (h2 : (x + 2097152 * y + a) % 16476570255361 / 2097152 % 16384 =
      (x' + 2097152 * y' + a) % 16476570255361 / 2097152 % 16384) : x = x' ∧ y = y' := by
  have e : ∃ c, (x + 2097152 * y + a) % 16476570255361 + c = x + 2097152 * y + a ∧
      (x' + 2097152 * y' + a) % 16476570255361 + c = x' + 2097152 * y' + a := by
    by_cases u : x + 2097152 * y + a < 16476570255361
    · exact ⟨0, by rw [Nat.mod_eq_of_lt u]; rfl, by rw [Nat.mod_eq_of_lt (hc.1 u)]; rfl⟩
    · have u' : ¬ x' + 2097152 * y' + a < 16476570255361 := fun v => u (hc.2 v)
      refine ⟨16476570255361, ?_, ?_⟩
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨c, e1, e2⟩ := e
  generalize (x + 2097152 * y + a) % 16476570255361 = W at *
  generalize (x' + 2097152 * y' + a) % 16476570255361 = W' at *
  have hxx : x = x' := by omega
  subst hxx
  refine ⟨rfl, ?_⟩
  have j := Nat.div_add_mod W 2097152
  have j' := Nat.div_add_mod W' 2097152
  have m := Nat.mod_lt W (by norm_num : 2097152 > 0)
  have m' := Nat.mod_lt W' (by norm_num : 2097152 > 0)
  generalize W / 2097152 = z at *
  generalize W' / 2097152 = z' at *
  generalize W % 2097152 = b at *
  generalize W' % 2097152 = b' at *
  have : b = b' := by omega
  subst this
  omega
theorem val_sum (a : Fp) (n : ℕ) : ((n : Fp) + a).val = (n + a.val) % Moulin.P := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
theorem eq_of_pair {a : Fp} {x y x' y' : ZMod (2 ^ 14)} (h : pairOf a x y = pairOf a x' y')
    (hc : wraps a x y = wraps a x' y') : x = x' ∧ y = y' := by
  have h1 := (ZMod.natCast_eq_natCast_iff' ..).1 (congrArg Prod.fst h)
  have h2 := (ZMod.natCast_eq_natCast_iff' ..).1 (congrArg Prod.snd h)
  simp only [val_sum] at h1 h2
  have := pair_arith _ _ _ _ _ (ZMod.val_lt x) (ZMod.val_lt y) (ZMod.val_lt x') (ZMod.val_lt y') (ZMod.val_lt a)
    (decide_eq_decide.1 hc) h1 h2
  exact ⟨ZMod.val_injective _ this.1, ZMod.val_injective _ this.2⟩
def pre {α β : Type} [Fintype α] (F : α → β) (G : Finset β) : Finset α := {u | F u ∈ G}
theorem mem_pre {α β : Type} [Fintype α] {F : α → β} {G : Finset β} {u : α} : u ∈ pre F G ↔ F u ∈ G := by simp [pre]
theorem card_pre {α β γ : Type} [Fintype α] (F : α → β) (t : Finset γ) (c : α → γ) (hc : ∀ u, c u ∈ t)
    (inj : ∀ u v, F u = F v → c u = c v → u = v) (G : Finset β) : #(pre F G) ≤ #G * #t := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun u => (F u, c u)) (fun u hu => ?_) fun u _ v _ e => ?_
  · have := mem_pre.1 (mem_coe.1 hu)
    exact mem_coe.2 (mem_product.2 ⟨this, hc u⟩)
  · exact inj u v (congrArg Prod.fst e) (congrArg Prod.snd e)
def pairAt (a : Fp) (u : Fq × Fq) : ZMod (2 ^ 14) × ZMod (2 ^ 14) := pairOf a (ph u.1) (ph u.2)
theorem card_pairs (a : Fp) (G : Finset (ZMod (2 ^ 14) × ZMod (2 ^ 14))) : #(pre (pairAt a) G) ≤ #G * (2 * (512 * 512)) := by
  have marks (n : ℕ) (hn : ∀ x, spot x < n) : #(pre (pairAt a) G) ≤ #G * (2 * (n * n)) := by
    refine (card_pre (pairAt a) ((univ : Finset Bool) ×ˢ range n ×ˢ range n)
      (fun u => (wraps a (ph u.1) (ph u.2), spot u.1, spot u.2)) (fun u => ?_) (fun u v h e => ?_) G).trans_eq ?_
    · exact mem_product.2 ⟨mem_univ _, mem_product.2 ⟨mem_range.2 (hn _), mem_range.2 (hn _)⟩⟩
    · obtain ⟨i, j⟩ := eq_of_pair h (congrArg Prod.fst e)
      exact Prod.ext (eq_of_ph i (congrArg (·.2.1) e)) (eq_of_ph j (congrArg (·.2.2) e))
    · rw [card_product, card_product, card_range, card_univ, Fintype.card_bool]
  exact marks 512 spot_lt

def window (c : ZMod (2 ^ 14)) (b : ZMod 16) : Finset (ZMod (2 ^ 14)) := pre (fun z => (z + c + 512).val / 1024) {b.val}
theorem card_window (c : ZMod (2 ^ 14)) (b : ZMod 16) : #(window c b) ≤ 1024 := by
  refine (card_pre _ (range 1024) (fun z => (z + c + 512).val % 1024) (fun z => mem_range.2 (Nat.mod_lt _ (by norm_num)))
    (fun z z' e e' => ?_) _).trans_eq (by rw [card_singleton, card_range])
  have : z + c + 512 = z' + c + 512 := ZMod.val_injective _ (by
    rw [← Nat.div_add_mod (z + c + 512).val 1024, ← Nat.div_add_mod (z' + c + 512).val 1024, e, e'])
  exact add_right_cancel (add_right_cancel this)
theorem mem_window {z c : ZMod (2 ^ 14)} {b : ZMod 16} (h : (((z + c + 512).val / 1024 : ℕ) : ZMod 16) = b) :
    z ∈ window c b := by
  have l : (z + c + 512).val < 2 ^ 14 := ZMod.val_lt _
  refine mem_pre.2 (mem_singleton.2 ?_)
  rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem sum_lt {B : ℕ} {v : ℕ → ℕ} (hv : ∀ i, v i < B) (m : ℕ) : ∑ i ∈ range m, B ^ i * v i < B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    calc _ < B ^ m * (v m + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ B ^ m * B := Nat.mul_le_mul_left _ (hv m)
theorem digit_sum {B : ℕ} {v : ℕ → ℕ} (hv : ∀ i, v i < B) {m j : ℕ} (hj : j < m) :
    (∑ i ∈ range m, B ^ i * v i) / B ^ j % B = v j := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hv 0)
  have split (v : ℕ → ℕ) (m : ℕ) : ∑ i ∈ range (m + 1), B ^ i * v i = v 0 + B * ∑ i ∈ range m, B ^ i * v (i + 1) := by
    rw [sum_range_succ', mul_sum, add_comm]
    simp [pow_succ, mul_comm, mul_assoc]
  induction j generalizing v m with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [split, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hv 0)]
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [split, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hv 0), zero_add]
    exact ih (fun i => hv (i + 1)) (by omega)
theorem eq_of_digits {B m S S' : ℕ} (h : S < B ^ m) (h' : S' < B ^ m)
    (hd : ∀ j < m, S / B ^ j % B = S' / B ^ j % B) : S = S' := by
  induction m generalizing S S' with
  | zero => simp at h h'; omega
  | succ m ih =>
    rw [pow_succ'] at h h'
    have h0 := hd 0 (by omega)
    rw [pow_zero, Nat.div_one, Nat.div_one] at h0
    have h1 : S / B = S' / B := ih (Nat.div_lt_of_lt_mul h) (Nat.div_lt_of_lt_mul h') fun j hj => by
      have := hd (j + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod S B, ← Nat.div_add_mod S' B, h0, h1]
def nth {n : ℕ} (v : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then v ⟨i, h⟩ else 0
theorem bitPack_inj {n b : ℕ} (hn : n * b / 8 * 8 = n * b) {v v' : Fin n → ℕ} (hv : ∀ i, v i < 2 ^ b)
    (hv' : ∀ i, v' i < 2 ^ b) (h : bitPack b v = bitPack b v') : v = v' := by
  have hB : 0 < 2 ^ b := by positivity
  have lt {v : Fin n → ℕ} (hv : ∀ i, v i < 2 ^ b) (i : ℕ) : nth v i < 2 ^ b := by
    unfold nth; split_ifs; exacts [hv _, hB]
  have val (v : Fin n → ℕ) (i : Fin n) : nth v i = v i := dif_pos i.2
  have sum (v : Fin n → ℕ) : ∑ i, v i * 2 ^ (b * i) = ∑ i ∈ range n, (2 ^ b) ^ i * nth v i := by
    rw [sum_range]
    exact sum_congr rfl fun i _ => by rw [val, pow_mul, mul_comm]
  have hp : (2 ^ b) ^ n = 256 ^ (n * b / 8) := by
    rw [← pow_mul, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, mul_comm 8, hn, mul_comm]
  have hs : ∑ i ∈ range n, (2 ^ b) ^ i * nth v i = ∑ i ∈ range n, (2 ^ b) ^ i * nth v' i := by
    refine eq_of_digits (B := 256) (hp ▸ sum_lt (lt hv) n) (hp ▸ sum_lt (lt hv') n) fun j hj => ?_
    have := congrFun (List.ofFn_injective h) ⟨j, hj⟩
    rw [← sum, ← sum]
    exact congrArg Fin.val this
  funext i
  rw [← val v, ← val v', ← digit_sum (lt hv) i.2, ← digit_sum (lt hv') i.2, hs]
theorem w1Encode_injective : Function.Injective w1Encode := fun w w' h =>
  funext fun i => ZMod.val_injective _ (congrFun (bitPack_inj (b := 4) (by norm_num)
    (fun i => ZMod.val_lt (w i)) (fun i => ZMod.val_lt (w' i)) ((w1Encode_form _).symm.trans (h.trans (w1Encode_form _)))) i)
end Graupel.Proof.Signer.W.Chain.Cell
