import OnProgram.FastForth
import OnProgram.FastBack
/-! Products of polynomials. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

/-- a holds the transforms of the polynomials p 0, …, p (k - 1), not reduced. -/
def Lazy (a : Vec) (k : Nat) (p : Nat → Rq) : Prop :=
  ∀ n, n < 256 * k → rd a n < 142467089 ∧ rd a n % 8380417 = Pm.hat (p (n / 256)) (n % 256)
theorem Lazy.at {a : Vec} {k : Nat} {p : Nat → Rq} (h : Lazy a k p) {i j : Nat} (hi : i < k) (hj : j < 256) :
    rd a (256 * i + j) < 142467089 ∧ rd a (256 * i + j) % 8380417 = Pm.hat (p i) j % 8380417 := by
  have := h (256 * i + j) (by omega)
  rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at this
  exact ⟨this.1, by rw [this.2, Nat.mod_eq_of_lt (Pm.hat_lt ..)]⟩
theorem Lazy.step {a a0 b : Vec} {i k : Nat} {p : Nat → Rq} (h : Lazy a i p ∧ ∀ n, 256 * i ≤ n → rd a n = rd a0 n)
    (hs : a.size = 256 * k) (hi : i < k) (sb : b.size = 256)
    (hb : Bnd b (17 * 8380417) ∧ ∀ j, j < 256 → rd b j % 8380417 = Pm.hat (p i) j) :
    Lazy (splice a (256 * i) b) (i + 1) p ∧ ∀ n, 256 * (i + 1) ≤ n → rd (splice a (256 * i) b) n = rd a0 n :=
  ⟨fun n hn => by
    by_cases e : n < 256 * i
    · rw [rd_splice_out (Or.inl e)]; exact h.1 n e
    · rw [rd_splice_in (by omega) (by omega) (by omega), show n / 256 = i by omega, show n % 256 = n - 256 * i by omega]
      exact ⟨hb.1 _, hb.2 _ (by omega)⟩,
    fun n hn => by rw [rd_splice_out (by omega)]; exact h.2 n (by omega)⟩
theorem lazy_row {a y : Vec} {i : Nat} {p : Nat → Rq} (hy : Coefs y 7 p) (sa : a.size = 1792) (hi : i < 7)
    (h : ∀ n, 256 * i ≤ n → rd a n = rd y n) : Coefs (slice a (256 * i) 256) 1 fun _ => p i := by
  rw [slice_congr (b := y) (sa.trans hy.size.symm) fun j _ => h _ (by omega)]; exact coefs_row hy hi
theorem prod_le {a y : Nat} (ha : a < 8380417) (hy : y < 142467089) : a * y ≤ 8380416 * 142467088 :=
  Nat.mul_le_mul (by omega) (by omega)
theorem row_a {A : Vec} {M : Mat} (hA : IsA A M) {r : Nat} (hr : r < 8) : Hats (slice A (1792 * r) 1792) 7 (M r) := by
  have := (Hats.slice hA (o := 7 * r) (m := 7) (by omega)).congr (p' := M r) fun i hi => by
    rw [show (7 * r + i) / 7 = r by omega, show (7 * r + i) % 7 = i by omega]
  rwa [show 256 * (7 * r) = 1792 * r by omega] at this
/-- The row from place 256 r on is ready for the inverse transform. -/
theorem row_ready {w : Vec} {r : Nat} {g : Rq}
    (h : ∀ n, n < 256 → rd w (256 * r + n) < 16760834 ∧ rd w (256 * r + n) * 4294967296 % 8380417 = Pm.hat g n) :
    Bnd (slice w (256 * r) 256) 16760834 ∧ ∀ k, k < 256 → rd (slice w (256 * r) 256) k * 4294967296 % 8380417 = Pm.hat g k :=
  ⟨fun j => by rw [rd_slice]; split; exact (h j ‹_›).1; decide, fun k hk => by rw [rd_slice_lt hk]; exact (h k hk).2⟩
theorem row_done {w b : Vec} {r k : Nat} {p : Nat → Rq} (h : ∀ n, n < 256 * r → rd w n = (coef (p (n / 256)) (n % 256)).toNat)
    (sw : w.size = 256 * k) (hr : r < k) (hb : Coefs b 1 fun _ => p r) :
    ∀ n, n < 256 * (r + 1) → rd (splice w (256 * r) b) n = (coef (p (n / 256)) (n % 256)).toNat := fun n hn => by
  have sb := hb.size
  by_cases e : n < 256 * r
  · rw [rd_splice_out (Or.inl e), h n e]
  · rw [rd_splice_in (by omega) (by omega) (by omega), hb.2 _ (by omega)]
    simp only [show n / 256 = r by omega, show (n - 256 * r) % 256 = n % 256 by omega]

theorem frow.spec (w A y : Vec) (M : Mat) (u : Nat → Rq) (r : Nat) (hw : w.size = 256) (hA : Hats A 7 (M r)) (sy : y.size = 1792)
    (hy : Lazy y 7 u) : frow.Does O [] [w, A, y] fun _ out =>
      ∀ k, k < 256 → rd (out 0) k < 16760834 ∧ rd (out 0) k * 4294967296 % 8380417 = Pm.hat (matVec M u r) k := by
  have sA := hA.size; have bA := hA.bnd
  vc_start
  vc_for ∀ k, k < j → rd w k < 16760834 ∧ rd w k * 4294967296 % 8380417 = Pm.hat (matVec M u r) k
  · intro k hk; omega
  · have e := fun l (hl : l < 7) => And.intro (prod_le (bA (256 * l + j)) (hy.at hl hi_j).1)
      (mul_congr (congrArg (· % 8380417) (hats_at hA hl hi_j)) (hy.at hl hi_j).2)
    have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
    have e3 := e 3 (by decide); have e4 := e 4 (by decide); have e5 := e 5 (by decide); have e6 := e 6 (by decide)
    simp only [Nat.reduceMul, Nat.zero_add] at e0 e1 e2 e3 e4 e5 e6
    have m : ∀ {a b c d : Nat}, a % 8380417 = b % 8380417 → c % 8380417 = d % 8380417 → (a + c) % 8380417 = (b + d) % 8380417 :=
      fun x y => by rw [Nat.add_mod, x, y, ← Nat.add_mod]
    have s : True → _ := fun _ => m (m (m (m (m (m e0.2 e1.2) e2.2) e3.2) e4.2) e5.2) e6.2
    replace e0 := e0.1; replace e1 := e1.1; replace e2 := e2.1; replace e3 := e3.1
    replace e4 := e4.1; replace e5 := e5.1; replace e6 := e6.1
    clear e m
    have bY : Bnd y 142467089 := Bnd.of_lt (by decide) fun n hn => (hy n (by omega)).1
    vc
    intro k hk
    by_cases c : k = j
    · rw [c, rd_wr_same (by omega), h_mont.2, Pm.hat_matVec]
      exact ⟨h_mont.1, s trivial⟩
    · rw [rd_wr_ne c]; exact inv k (by omega)
  · vc
    exact inv

theorem famul.spec (w A y : Vec) (M : Mat) (p : Nat → Rq) (hw : w.size = 2048) (hA : IsA A M) (hy : Coefs y 7 p) :
    famul.Does O [] [w, A, y] fun _ out => Coefs (out 0) 8 (matVec M p) := by
  have sA : A.size = 14336 := Hats.size hA
  have sy : y.size = 1792 := hy.size
  vc_start
  vc
  vc_for Lazy t i p ∧ ∀ n, 256 * i ≤ n → rd t n = rd y n
  · exact ⟨fun n hn => by omega, fun _ _ => by first | rfl | rw [h_vcopy]⟩
  · vc_call forth.spec O _ _ (lazy_row hy sz_t hi_i inv.2)
    vc
    exact Lazy.step (k := 7) inv sz_t hi_i (by assumption) h_forth
  have ht := inv.1
  vc_for ∀ n, n < 256 * r → rd w n = (coef (matVec M p (n / 256)) (n % 256)).toNat
  · intro n hn; omega
  · vc_call frow.spec O _ _ _ M p r (size_slice (by omega)) (row_a hA hi_r) sz_t ht
    have k := row_ready (w := splice w (256 * r) w') (r := r) (g := matVec M p r) fun n hn => by
      rw [rd_splice_add (by omega) (by omega)]; exact h_frow n hn
    have k' : Bnd w' 16760834 := Bnd.of_lt (by decide) fun n hn => (h_frow n (by omega)).1
    first
      | vc_call backward.spec O _ (matVec M p r) (size_slice (by rw [size_splice]; omega)) k.1 k.2
      | vc_call backward.spec O _ (matVec M p r) sz_w' k' fun n hn => (h_frow n hn).2
    vc
    rw [splice_splice_same (by omega)]
    exact row_done (k := 8) inv sz_w hi_r h_backward
  · vc
    exact ⟨by omega, inv⟩
theorem fabar.spec (w A y : Vec) (M : Mat) (p : Nat → Rq) (hw : w.size = 2048) (hA : IsA A M) (hy : Coefs y 15 p) :
    fabar.Does O [] [w, A, y] fun _ out => Coefs (out 0) 8 (Problems.abar M p) := by
  have sy : y.size = 3840 := hy.size
  have sA : A.size = 14336 := Hats.size hA
  have h1 : Coefs (slice y 0 1792) 7 p := (hy.slice (o := 0) (m := 7) (by omega)).congr fun i _ => by rw [Nat.zero_add]
  have h2 : Coefs (slice y 1792 2048) 8 fun i => p (7 + i) := hy.slice (o := 7) (m := 8) (by omega)
  have b2 := h2.bnd; have s2 := h2.size
  vc_start
  vc_step 1
  have b1 := h_famul.bnd
  vc
  exact coefs_add h_famul h2 h_fadd (by omega)
theorem fcmul.spec (v s c : Vec) (k : Nat) (p : Nat → Rq) (C : Sig.NP Int) (hs : Hats s k p) (hc : IsC c C) (hv : v.size = 256 * k)
    (hk : k ≤ 15) : fcmul.Does O [] [v, s, c] fun _ out => Coefs (out 0) k fun i => toq C * p i := by
  have ss := hs.size; have bs := hs.bnd
  have sc : c.size = 256 := Hats.size hc
  have bc : Bnd c 8380417 := Hats.bnd hc
  vc_start
  vc_for ∀ n, n < 256 * i → rd v n = (coef (toq C * p (n / 256)) (n % 256)).toNat
  · intro n hn; omega
  · vc_for (∀ n, n < 256 * i → rd v n = rd v₀ n) ∧ ∀ n, n < j → rd v (256 * i + n) < 16760834 ∧
      rd v (256 * i + n) * 4294967296 % 8380417 = Pm.hat (toq C * p i) n
    · exact ⟨fun _ _ => rfl, fun n hn => by omega⟩
    · have pl := prod_lt (bc j) (Nat.lt_trans (bs (256 * i + j)) (by decide))
      vc
      refine ⟨fun n hn => by rw [rd_wr_ne (by omega), inv.1 n hn], fun n hn => ?_⟩
      by_cases e : n = j
      · have hcj := hats_at hc (i := 0) (by decide) hi_j
        rw [Nat.mul_zero, Nat.zero_add] at hcj
        rw [e, rd_wr_same (by omega), h_mont.2, Pm.hat_mul, hcj, hats_at hs (by omega) hi_j]
        exact ⟨h_mont.1, rfl⟩
      · rw [rd_wr_ne (by omega)]; exact inv.2 n (by omega)
    · have r := row_ready inv.2
      vc_call backward.spec O _ (toq C * p i) (size_slice (by omega)) r.1 r.2
      vc
      exact row_done (k := k) (p := fun i => toq C * p i) (fun n hn => (inv.1 n hn).trans (inv_0 n hn)) (by omega) (by omega) h_backward
  · vc
    exact ⟨by omega, fun n hn => inv n (by omega)⟩
theorem back_sum {X Y Z H P c : Nat} (b : X + Y = Z + 8380417 * c) (hw : Z % 8380417 = H) (hm : Y % 8380417 = P) :
    X % 8380417 = (H + 8380417 - P) % 8380417 := by omega
theorem back_by {w m x R : Nat} (hm : m < 16760834) (hx : x = w + 16760834 - m) : x * R + m * R = w * R + 8380417 * (2 * R) := by
  rw [← Nat.add_mul, show x + m = w + 8380417 * 2 by omega, Nat.add_mul, Nat.mul_assoc]
theorem back_val {w m x y H P : Nat} (hw : w * 4294967296 % 8380417 = H) (hm : m < 16760834 ∧ m * 4294967296 % 8380417 = P)
    (hx : x = w + 16760834 - m) (hy : y = 4193792 * x % 8380417) : y = (H + 8380417 - P) % 8380417 :=
  hy.trans ((congrArg (· % 8380417) (Nat.mul_comm 4193792 x)).trans ((word_mod x).symm.trans (back_sum (back_by hm.1 hx) hw hm.2)))
theorem fback.spec (w A z c t : Vec) (M : Mat) (p u : Nat → Rq) (C : Sig.NP Int) (hw : w.size = 2048) (hA : IsA A M)
    (hz : Coefs z 7 p) (hc : IsC c C) (ht : Coefs t 8 u) :
    fback.Does O [] [w, A, z, c, t] fun _ out => Coefs (out 0) 8 fun i => matVec M p i - toq C * u i := by
  have sA : A.size = 14336 := Hats.size hA
  have sz : z.size = 1792 := hz.size
  have st : t.size = 2048 := ht.size
  have sc : c.size = 256 := Hats.size hc
  have bc : Bnd c 8380417 := Hats.bnd hc
  generalize hg : (fun i => matVec M p i - toq C * u i) = g
  have eg : ∀ i, g i = matVec M p i - toq C * u i := fun i => by rw [← hg]
  generalize u = p' at *
  vc_start
  vc
  vc_for Lazy y i p ∧ ∀ n, 256 * i ≤ n → rd y n = rd z n
  · exact ⟨fun n hn => by omega, fun _ _ => by first | rfl | rw [h_vcopy]⟩
  · vc_call forth.spec O _ _ (lazy_row hz sz_y hi_i inv.2)
    vc
    exact Lazy.step (k := 7) inv sz_y hi_i (by assumption) h_forth
  have hy := inv.1
  vc_for ∀ n, n < 256 * r → rd w n = (coef (g (n / 256)) (n % 256)).toNat
  · intro n hn; omega
  · have ur := coefs_row ht hi_r
    vc_step 1
    first | vc_call forth.spec O _ _ ur | vc_call forth.spec O _ _ (h_vcopy ▸ ur)
    vc_call frow.spec O _ _ _ M p r (size_slice (by omega)) (row_a hA hi_r) sz_y hy
    have k0 : ∀ n, n < 256 → rd (splice w (256 * r) w') (256 * r + n) < 16760834 ∧
        rd (splice w (256 * r) w') (256 * r + n) * 4294967296 % 8380417 = Pm.hat (matVec M p r) n := fun n hn => by
      rw [rd_splice_add (by omega) (by omega)]; exact h_frow n hn
    have k1 : ∀ n, n < 256 * r → rd (splice w (256 * r) w') n = (coef (g (n / 256)) (n % 256)).toNat := fun n hn => by
      rw [rd_splice_out (Or.inl hn)]; exact inv n hn
    vc_for (∀ n, n < 256 * r → rd w n = (coef (g (n / 256)) (n % 256)).toNat) ∧ ∀ n, n < 256 → rd w (256 * r + n) < 16760834 ∧
      rd w (256 * r + n) * 4294967296 % 8380417 = if n < j then Pm.hat (g r) n else Pm.hat (matVec M p r) n
    · exact ⟨k1, fun n hn => by rw [if_neg (by omega)]; exact k0 n hn⟩
    · have pl := prod_lt (bc j) (Nat.lt_trans (h_forth.1 j) (by decide))
      have old := inv.2 j hi_j
      rw [if_neg (by omega)] at old
      vc_step 1
      have m1 := h_mont
      vc
      refine ⟨fun n hn => by rw [rd_wr_ne (by omega), inv.1 n hn], fun n hn => ?_⟩
      by_cases e : n = j
      · have hcj := hats_at hc (i := 0) (by decide) hi_j
        rw [Nat.mul_zero, Nat.zero_add] at hcj
        rw [e, rd_wr_same (by omega), if_pos (by omega), eg, Pm.hat_sub, Pm.hat_mul]
        refine ⟨h_mont.1, back_val old.2 ⟨m1.1, m1.2.trans (mul_congr (by rw [hcj]) ?_)⟩ (by omega) h_mont.2⟩
        rw [h_forth.2 j hi_j, Nat.mod_eq_of_lt (Pm.hat_lt ..)]
      · rw [rd_wr_ne (by omega)]
        have := inv.2 n hn
        by_cases c : n < j
        · rw [if_pos c] at this; rw [if_pos (by omega)]; exact this
        · rw [if_neg c] at this; rw [if_neg (by omega)]; exact this
    · have k := row_ready (g := g r) fun n hn => by have := inv.2 n hn; rwa [if_pos hn] at this
      vc_call backward.spec O _ (g r) (size_slice (by omega)) k.1 k.2
      vc
      exact row_done (k := 8) inv.1 sz_w hi_r h_backward
  · vc
    exact ⟨by omega, inv⟩
end MlDsa.PCode
