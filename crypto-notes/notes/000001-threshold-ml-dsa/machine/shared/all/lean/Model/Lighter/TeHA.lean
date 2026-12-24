import Model.Lighter.TeHChk
import Model.Sign.Avg
import Model.Sign.Accept
/-! Distribution functions of sums of uniform numbers, in closed form. -/
namespace Lighter.TeH
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Num
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec avg_eq avg_congr avg_le avg_add avg_mul_left avg_mul_right avg_const avg_comm)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

def f0 (_ : Int) : Int := 1
def f1 (k : Int) : Int := k + 1
def f2 (k : Int) : Int := (k + 1) * (k + 2)
def f3 (k : Int) : Int := (k + 1) * (k + 2) * (k + 3)
def f4 (k : Int) : Int := (k + 1) * (k + 2) * (k + 3) * (k + 4)
noncomputable def cr (f : Int → Int) (k : Int) : ℝ := ((if 0 ≤ k then f k else 0 : Int) : ℝ)
/-- F is an antidifference of m f. -/
def Anti (m : ℝ) (F f : Int → ℝ) : Prop := ∀ k, F k - F (k - 1) = m * f k

theorem anti_cr {F f : Int → Int} (m : Nat) (h0 : F (-1) = 0) (h : ∀ k, F k - F (k - 1) = m * f k) : Anti m (cr F) (cr f) := by
  intro k
  have e : (if 0 ≤ k then F k else 0) - (if 0 ≤ k - 1 then F (k - 1) else 0) = (m : Int) * (if 0 ≤ k then f k else 0) := by
    have := h k
    by_cases a : 0 ≤ k
    · by_cases b : 0 ≤ k - 1
      · rw [if_pos a, if_pos b, if_pos a]; exact this
      · have c : k - 1 = -1 := by omega
        rw [if_pos a, if_neg b, if_pos a, ← this, c, h0]
    · rw [if_neg a, if_neg (by omega), if_neg a]; simp
  unfold cr
  rw [← Ring.intCast_sub, e, Ring.intCast_mul, Ring.intCast_natCast]
theorem a1 : Anti (1 : Nat) (cr f1) (cr f0) := anti_cr 1 rfl fun k => by unfold f1 f0; omega
theorem a2 : Anti (2 : Nat) (cr f2) (cr f1) := anti_cr 2 rfl fun k => by unfold f2 f1; grind
theorem a3 : Anti (3 : Nat) (cr f3) (cr f2) := anti_cr 3 rfl fun k => by unfold f3 f2; grind
theorem a4 : Anti (4 : Nat) (cr f4) (cr f3) := anti_cr 4 rfl fun k => by unfold f4 f3; grind

theorem tele_up {m : ℝ} {F f : Int → ℝ} (h : Anti m F f) (k : Int) (n : Nat) :
    m * sumTo n (fun u => f (k + u)) = F (k + n - 1) - F (k - 1) := by
  induction n with
  | zero => rw [sumTo_zero, show k + ((0 : Nat) : Int) - 1 = k - 1 by omega]; grind
  | succ n ih =>
    have e := h (k + n)
    rw [sumTo_succ, show k + ((n + 1 : Nat) : Int) - 1 = k + n by omega]
    grind
theorem tele_dn {m : ℝ} {F f : Int → ℝ} (h : Anti m F f) (k : Int) (n : Nat) :
    m * sumTo n (fun u => f (k - u)) = F k - F (k - n) := by
  induction n with
  | zero => rw [sumTo_zero, show k - ((0 : Nat) : Int) = k by omega]; grind
  | succ n ih =>
    have e := h (k - n)
    rw [sumTo_succ, show k - ((n + 1 : Nat) : Int) = k - n - 1 by omega]
    grind
noncomputable def Dn (n : Nat) (f : Int → ℝ) (k : Int) : ℝ := f (k + n - 1) - f (k - 1)
theorem Anti.dn {m : ℝ} {F f : Int → ℝ} (h : Anti m F f) (n : Nat) : Anti m (Dn n F) (Dn n f) := by
  intro k
  have a := h (k + n - 1)
  have b := h (k - 1)
  unfold Dn
  rw [show k - 1 + n - 1 = k + n - 1 - 1 by omega]
  grind
theorem avg_anti {m : ℝ} {F f : Int → ℝ} (h : Anti m F f) (n : Nat) (k : Int) :
    m * avg n (fun u => f (k + u)) = Dn n F k * (n : ℝ)⁻¹ := by
  have := tele_up h k n
  rw [avg_eq]; unfold Dn; rw [← this]; grind
noncomputable def D3r (n : Nat) (f : Int → Int) : Int → ℝ := Dn n (Dn n (Dn n (cr f)))

theorem three (n : Nat) (k : Int) : 6 * avg n (fun a => avg n fun b => avg n fun c => cr f0 (k + (a + b + c : Nat)))
    = D3r n f3 k * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
  have c1 : ((1 : Nat) : ℝ) = 1 := Noise.cast_one
  have c2 : ((2 : Nat) : ℝ) = 2 := Noise.cast_lit 2
  have c3 : ((3 : Nat) : ℝ) = 3 := Noise.cast_lit 3
  have s1 : ∀ a b : Nat, avg n (fun c => cr f0 (k + (a + b + c : Nat))) = Dn n (cr f1) (k + a + b) * (n : ℝ)⁻¹ := fun a b => by
    have := avg_anti a1 n (k + a + b)
    rw [c1, Semiring.one_mul] at this
    rw [← this]; exact avg_congr fun c _ => by rw [show k + ((a + b + c : Nat) : Int) = k + a + b + c by omega]
  have s2 : ∀ a : Nat, avg n (fun b => avg n fun c => cr f0 (k + (a + b + c : Nat)))
      = Dn n (Dn n (cr f2)) (k + a) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹ / 2) := fun a => by
    have := avg_anti (a2.dn n) n (k + a)
    rw [c2] at this
    rw [avg_congr fun b _ => s1 a b, avg_mul_right]
    grind
  have := avg_anti ((a3.dn n).dn n) n k
  rw [c3] at this
  rw [avg_congr fun a _ => s2 a, avg_mul_right]
  unfold D3r
  grind
theorem anti43 (n : Nat) : Anti 4 (D3r n f4) (D3r n f3) := by
  have := ((a4.dn n).dn n).dn n
  rw [Noise.cast_lit 4] at this
  exact this
theorem D3r_eq (n : Nat) (f : Int → Int) (k : Int) :
    D3r n f k = cr f (k + 3 * n - 3) + 3 * cr f (k + n - 3) - (3 * cr f (k + 2 * n - 3) + cr f (k - 3)) := by
  unfold D3r Dn
  rw [show k + n - 1 + n - 1 + n - 1 = k + 3 * n - 3 by omega, show k + n - 1 + n - 1 - 1 = k + 2 * n - 3 by omega,
    show k + n - 1 - 1 + n - 1 = k + 2 * n - 3 by omega, show k + n - 1 - 1 - 1 = k + n - 3 by omega,
    show k - 1 + n - 1 + n - 1 = k + 2 * n - 3 by omega, show k - 1 + n - 1 - 1 = k + n - 3 by omega,
    show k - 1 - 1 + n - 1 = k + n - 3 by omega, show k - 1 - 1 - 1 = k - 3 by omega]
  grind

theorem cN_eq {r : Nat → Nat} {f : Int → Int} (h : ∀ k : Nat, ((r k : Nat) : Int) = f k) (a b : Nat) (k : Int) (hk : k = (a : Int) - b) :
    ((cN r a b : Nat) : ℝ) = cr f k := by
  unfold cN cr
  by_cases c : b ≤ a
  · rw [Nat.ble_eq_true_of_le c, cond_true, force_eq, if_pos (by omega), show k = ((a - b : Nat) : Int) by omega, ← h, Ring.intCast_natCast]
  · have : Nat.ble b a = false := by
      cases e : Nat.ble b a
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) c
    rw [this, cond_false, if_neg (by omega), Noise.cast_zero, Ring.intCast_zero]
theorem pn_eq {r : Nat → Nat} {f : Int → Int} (h : ∀ k : Nat, ((r k : Nat) : Int) = f k) (b : Nat) (k : Int) (hk : k = 260046848 - b) :
    D3r 𝐒 f k = ((pos r b : Nat) : ℝ) - ((neg r b : Nat) : ℝ) := by
  unfold pos neg
  rw [D3r_eq, Noise.cast_add, Noise.cast_add, Noise.cast_mul, Noise.cast_mul, Noise.cast_lit 3,
    cN_eq h 285212669 b (k + 3 * ((𝐒 : Nat) : Int) - 3) (by omega), cN_eq h 268435453 b (k + ((𝐒 : Nat) : Int) - 3) (by omega),
    cN_eq h 276824061 b (k + 2 * ((𝐒 : Nat) : Int) - 3) (by omega), cN_eq h 260046845 b (k - 3) (by omega)]
theorem sub_le_cast (a b : Nat) : (a : ℝ) - (b : ℝ) ≤ ((a - b : Nat) : ℝ) := by
  have := Noise.cast_le (K := ℝ) (show a ≤ a - b + b by omega)
  rw [Noise.cast_add] at this; grind
theorem r3_eq (k : Nat) : ((r3 k : Nat) : Int) = f3 k := by unfold r3 f3; simp
theorem r4_eq (k : Nat) : ((r4 k : Nat) : Int) = f4 k := by unfold r4 f4; simp
theorem Q3_ge (b : Nat) : D3r 𝐒 f3 (260046848 - b) ≤ ((Q3 b : Nat) : ℝ) := by
  unfold Q3; rw [force_eq, pn_eq r3_eq b _ rfl]; exact sub_le_cast _ _
noncomputable def Q4r (k : Int) : ℝ := 121 * (D3r 𝐒 f4 k - D3r 𝐒 f4 (k - (𝐠 : Nat))) + (D3r 𝐒 f4 k - D3r 𝐒 f4 (k - (51185561 : Nat)))
theorem Q4_ge (b : Nat) : Q4r (260046848 - b) ≤ ((Q4 b : Nat) : ℝ) := by
  unfold Q4 Q4r
  rw [force_eq, force_eq, force_eq, pn_eq r4_eq b _ rfl, pn_eq r4_eq (b + 134217728) _ (by omega), pn_eq r4_eq (b + 51185561) _ (by omega)]
  refine Std.le_trans ?_ (sub_le_cast _ _)
  simp only [Noise.cast_add, Noise.cast_mul]
  rw [Noise.cast_lit 122, Noise.cast_lit 121]
  grind

/-- The law of the offset. -/
theorem blocks (a M w : Nat) (hw : w ≤ M) (G : Nat → ℝ) : sumTo (a * M + w) (fun y => G (y % M)) = (a : ℝ) * sumTo M G + sumTo w G := by
  rw [sumTo_split, sumTo_mul_index, sumTo_congr (g := fun _ => sumTo M G) (fun i _ => sumTo_congr (fun j hj => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj])), sumTo_const]
  congr 1
  exact sumTo_congr fun j hj => by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
theorem off_gen (p M a w : Nat) (hp : p = a * M + w) (hw : w ≤ M) (c : Int) (G : Nat → ℝ) :
    sumTo p (fun v => G (((v : Int) + 1 - c) % (p : Int) % (M : Int)).toNat) = (a : ℝ) * sumTo M G + sumTo w G := by
  have e := Accept.shift_uniform (R := ℝ) p (1 - c) fun s => G (s % (M : Int)).toNat
  rw [← blocks a M w hw G, ← hp]
  refine Eq.trans (sumTo_congr fun v _ => ?_) (e.trans (sumTo_congr fun s _ => ?_))
  · rw [show (v : Int) + 1 - c = 1 - c + v by omega]
  · rw [← Int.natCast_emod, Int.toNat_natCast]

noncomputable def mixR (F : Nat → ℝ) : List Nat → Nat → ℝ
  | [], p => ((𝐔 - p : Nat) : ℝ) * F 0
  | c :: l, p => ((c - p : Nat) : ℝ) * F (l.length + 1) + mixR F l c
theorem above_all {l : List Nat} {u : Nat} (h : ∀ c ∈ l, u < c) : above l u = l.length := by
  unfold above; rw [List.filter_eq_self.2 (fun c hc => by simpa using h c hc)]
theorem mix_sum (U : Nat) (hU : U = 𝐔) (F : Nat → ℝ) : ∀ (l : List Nat) (p : Nat), l.Pairwise (· < ·) → (∀ c ∈ l, p ≤ c ∧ c ≤ U) →
    sumTo (U - p) (fun t => F (above l (p + t))) = mixR F l p
  | [], p, _, _ => by
    rw [mixR, ← hU, ← sumTo_const]; exact sumTo_congr fun _ _ => rfl
  | c :: l, p, h, hb => by
    have hc := hb c (List.mem_cons_self ..)
    have h' := List.pairwise_cons.1 h
    have ih := mix_sum U hU F l c h'.2 fun d hd => ⟨Nat.le_of_lt (h'.1 d hd), (hb d (List.mem_cons_of_mem _ hd)).2⟩
    rw [mixR, show U - p = (c - p) + (U - c) by omega, sumTo_split, ← ih, ← sumTo_const]
    congr 1
    · refine sumTo_congr fun t ht => ?_
      rw [above_all (l := c :: l) fun d hd => ?_, List.length_cons]
      rcases List.mem_cons.1 hd with e | e
      · omega
      · have := h'.1 d e; omega
    · refine sumTo_congr fun t _ => ?_
      have e : p + (c - p + t) = c + t := by omega
      rw [e]; unfold above
      rw [List.filter_cons_of_neg (by simp)]
end Lighter.TeH
