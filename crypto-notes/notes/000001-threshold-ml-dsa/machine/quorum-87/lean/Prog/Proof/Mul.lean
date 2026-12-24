import Prog.Proof.Ntt
/-! Contracts of the products. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
variable (O : Oracle)

/-- One more row of 256 places is filled. -/
theorem fill_row {a a0 b : Vec} {G : Nat → Nat → Nat} {i : Nat} (h : Fill a a0 (fun n => G (n / 256) (n % 256)) (256 * i))
    (hs : 256 * i + 256 ≤ a.size) (hb : Is b (256 * 1) fun n => G i (n % 256)) :
    Fill (splice a (256 * i) b) a0 (fun n => G (n / 256) (n % 256)) (256 * (i + 1)) :=
  h.row hb.1 hs fun j hj => by
    rw [hb.2 j hj, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j % 256 by omega]
theorem coefs_row {a : Vec} {k i : Nat} {p : Nat → Rq} (h : Coefs a k p) (hi : i < k) :
    Coefs (slice a (256 * i) 256) 1 fun _ => p i := (h.slice (m := 1) (by omega)).congr fun j hj => by rw [show j = 0 by omega]; rfl
theorem hats_row {a : Vec} {k i : Nat} {p : Nat → Rq} (h : Hats a k p) (hi : i < k) :
    Hats (slice a (256 * i) 256) 1 fun _ => p i := (h.slice (m := 1) (by omega)).congr fun j hj => by rw [show j = 0 by omega]; rfl
theorem hats_at {a : Vec} {k : Nat} {p : Nat → Rq} (h : Hats a k p) {i j : Nat} (hi : i < k) (hj : j < 256) :
    rd a (256 * i + j) = Pm.hat (p i) j := by
  rw [h.2 _ (by omega)]
  simp only [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]

theorem ntts.spec (a : Vec) (k : Nat) (p : Nat → Rq) (h : Coefs a k p) (hk : k ≤ 15) :
    ntts.Does O [] [a] fun _ out => Hats (out 0) k p := by
  have sz := h.size
  vc_start
  vc_for Fill a a₀ (fun n => Pm.hat (p (n / 256)) (n % 256)) (256 * i)
  · exact Fill.start
  · have hr : Coefs (slice a (256 * i) 256) 1 fun _ => p i := by
      rw [inv.slice (by omega) (Nat.le_refl _)]; exact coefs_row h (by omega)
    vc
    exact fill_row (G := fun r c => Pm.hat (p r) c) inv (by omega) h_ntt
  · vc
    exact (inv.cast (by omega)).is (by omega)

theorem arow.spec (w A y : Vec) (M : Mat) (u : Nat → Rq) (r : Nat) (hw : w.size = 256) (hA : Hats A 7 (M r)) (hy : Hats y 7 u) :
    arow.Does O [] [w, A, y] fun _ out => Hats (out 0) 1 fun _ => matVec M u r := by
  have sA := hA.size; have sy := hy.size; have bA := hA.bnd; have bY := hy.bnd
  vc_start
  vc_for Fill w w₀ (fun n => Pm.hat (matVec M u r) (n % 256)) j
  · exact Fill.start
  · vc
    refine inv.wr (by omega) ?_
    show _ = Pm.hat (matVec M u r) (j % 256)
    have e := fun l (hl : l < 7) => And.intro (hats_at hA hl hi_j) (hats_at hy hl hi_j)
    have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
    have e3 := e 3 (by decide); have e4 := e 4 (by decide); have e5 := e 5 (by decide); have e6 := e 6 (by decide)
    simp only [Nat.reduceMul, Nat.zero_add] at e0 e1 e2 e3 e4 e5 e6
    rw [Nat.mod_eq_of_lt hi_j, Pm.hat_matVec, ← e0.1, ← e0.2, ← e1.1, ← e1.2, ← e2.1, ← e2.2, ← e3.1, ← e3.2, ← e4.1, ← e4.2, ← e5.1, ← e5.2, ← e6.1, ← e6.2]
    rw [h_redq, hp]
  · vc
    exact Fill.is (n := 256) inv (by omega)

theorem amul.spec (w A y : Vec) (M : Mat) (p : Nat → Rq) (hw : w.size = 2048) (hA : IsA A M) (hy : Coefs y 7 p) :
    amul.Does O [] [w, A, y] fun _ out => Coefs (out 0) 8 (matVec M p) := by
  have sA : A.size = 14336 := Hats.size hA
  have sy := hy.size
  vc_start
  vc
  vc_for Fill w w₀ (fun n => (coef (matVec M p (n / 256)) (n % 256)).toNat) (256 * r)
  · exact Fill.start
  · have hr : Hats (slice A (1792 * r) 1792) 7 (M r) := by
      have := (Hats.slice hA (o := 7 * r) (m := 7) (by omega)).congr (p' := M r) fun i hi => by
        rw [show (7 * r + i) / 7 = r by omega, show (7 * r + i) % 7 = i by omega]
      rwa [show 256 * (7 * r) = 1792 * r by omega] at this
    vc_call arow.spec O _ _ _ M p r
    have e : slice (splice w (256 * r) w') (256 * r) 256 = w' := slice_splice_same sz_w' (by omega)
    have hi : Hats (slice (splice w (256 * r) w') (256 * r) 256) 1 fun _ => matVec M p r := by rw [e]; exact h_arow
    vc
    rw [splice_splice_same (by omega)]
    exact fill_row (G := fun r c => (coef (matVec M p r) c).toNat) inv (by omega) h_intt
  · vc
    exact inv.is (by omega)

theorem cmul.spec (v s c : Vec) (k : Nat) (p : Nat → Rq) (C : Sig.NP Int) (hs : Hats s k p) (hc : IsC c C) (hv : v.size = 256 * k)
    (hk : k ≤ 15) : Code.cmul.Does O [] [v, s, c] fun _ out => Coefs (out 0) k fun i => toq C * p i := by
  have ss := hs.size; have bs := hs.bnd
  have sc : c.size = 256 := Hats.size hc
  have bc : Bnd c 8380417 := Hats.bnd hc
  vc_start
  vc_for ∀ n, n < 256 * i → rd v n = (coef (toq C * p (n / 256)) (n % 256)).toNat
  · intro n hn; omega
  · vc_for (∀ n, n < 256 * i → rd v n = rd v₀ n) ∧ ∀ n, n < j → rd v (256 * i + n) = Pm.hat (toq C * p i) n
    · exact ⟨fun _ _ => rfl, fun n hn => by omega⟩
    · vc
      refine ⟨fun n hn => by rw [rd_wr_ne (by omega), inv.1 n hn], fun n hn => ?_⟩
      by_cases e : n = j
      · have hcj := hats_at hc (i := 0) (by decide) hi_j
        rw [Nat.mul_zero, Nat.zero_add] at hcj
        rw [e, rd_wr_same (by omega), h_mulq, Pm.hat_mul, hcj, hats_at hs (by omega) hi_j]
      · rw [rd_wr_ne (by omega), inv.2 n (by omega)]
    · have hi : Hats (slice v (256 * i) 256) 1 fun _ => toq C * p i :=
        ⟨size_slice (by omega), fun n hn => by
          rw [rd_slice_lt hn, inv.2 n hn]; simp only [show n % 256 = n by omega]⟩
      vc
      intro n hn
      by_cases e : n < 256 * i
      · rw [rd_splice_out (Or.inl e), inv.1 n e, inv_0 n e]
      · rw [rd_splice_in (by omega) (by omega) (by omega), h_intt.2 _ (by omega)]
        simp only [show n / 256 = i by omega, show (n - 256 * i) % 256 = n % 256 by omega]
  · vc
    exact ⟨by omega, fun n hn => inv n (by omega)⟩

theorem back.spec (w A z c t : Vec) (M : Mat) (p u : Nat → Rq) (C : Sig.NP Int) (hw : w.size = 2048) (hA : IsA A M)
    (hz : Coefs z 7 p) (hc : IsC c C) (ht : Coefs t 8 u) :
    back.Does O [] [w, A, z, c, t] fun _ out => Coefs (out 0) 8 fun i => matVec M p i - toq C * u i := by
  have sA : A.size = 14336 := Hats.size hA
  have sz := hz.size; have st := ht.size
  have sc : c.size = 256 := Hats.size hc
  vc_start
  vc_step 4
  have b1 := h_amul.bnd; have b2 := h_cmul.bnd
  vc
  exact coefs_sub h_amul h_cmul h_vsub (by omega)

end Threshold.Code
