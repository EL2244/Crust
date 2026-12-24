import Model.LF.Cut
import Model.LF.Enc
import Model.Lighter.Offs
import Model.Lighter.Rows
import Model.Lighter.Ana
import Model.PF.Prod
/-! Matrices, vectors and encodings of the protocol against those of the analysis. -/
namespace E2E.LF
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PF2 Lighter
open Sig (sumTo sumTo_congr NP)
open Sig.Assemble (Rq coef ofInts toq matVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] draws unifNat sumTo

theorem lv_ok : level87.Ok := by unfold Level.Ok; decide
theorem mat_cut (G : Mat → Rat) : matLaw.E (fun A => G (cutA A)) = level87.matLaw.E G := by
  unfold matLaw Level.matLaw
  rw [E_map, E_map]
  rfl
theorem cut_in (A : Mat) {r c : Nat} (hr : r < 8) (hc : c < 7) : cutA A r c = A r c := if_pos ⟨hr, hc⟩
theorem mul_cut (A : Mat) (v : Vq) {i : Nat} (hi : i < 8) : level87.mul (cutA A) v i = matVec A v i :=
  sumTo_congr fun c hc => by rw [cut_in A hi hc]
theorem abar_cut (A : Mat) (y : Nat → Int) : level87.abar (cutA A) y = fun i => if i < 8 then abar A (polysQ y) i else 0 := by
  funext i
  show (if i < 8 then _ else _) = _
  split
  · rename_i h; rw [mul_cut A _ h]; rfl
  · rfl
theorem polyQ_coeff (v : Nat → Fq) (i : Nat) {j : Nat} (hj : j < 256) : (polyQ v 0 i).coeff j = v (256 * i + j) := by
  unfold polyQ; rw [NP.coeff_ofCoeffs _ hj, Nat.zero_add]
theorem vq_congr {v v' : Nat → Fq} (h : ∀ m, m < 2048 → v m = v' m) : vq v = vq v' := by
  funext i
  unfold vq
  split
  · exact NP.ext_coeff fun j hj => by rw [polyQ_coeff _ _ hj, polyQ_coeff _ _ hj, h _ (by omega)]
  · rfl
theorem vq_flat (w : Vq) : vq (fun m => (w (m / 256)).coeff (m % 256)) = fun i => if i < 8 then w i else 0 := by
  funext i
  unfold vq
  split
  · exact NP.ext_coeff fun j hj => by
      rw [polyQ_coeff _ _ hj, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
  · rfl
theorem abar_vq (A : Mat) (y : Nat → Int) :
    level87.abar (cutA A) y = vq fun m => (abar A (polysQ y) (m / 256)).coeff (m % 256) := (abar_cut A y).trans (vq_flat _).symm
theorem tab_getD {α : Type} {n i : Nat} (g : Nat → α) (z : α) (h : i < n) : (tab n g).getD i z = g i := by
  simp [tab, List.getD_eq_getElem?_getD, h]
theorem vq_tOf (A : Mat) (s : Nat → Int) : vq ((tOf A s).getD · 0) = level87.abar (cutA A) s := by
  rw [abar_vq]; exact vq_congr fun m hm => tab_getD _ _ hm
theorem vq_add (v v' : Nat → Fq) (i : Nat) : vq v i + vq v' i = vq (fun m => v m + v' m) i := by
  unfold vq
  split
  · exact NP.ext_coeff fun j hj => by
      rw [polyQ_coeff _ _ hj, ← polyQ_coeff v _ hj, ← polyQ_coeff v' _ hj]; rfl
  · exact Semiring.add_zero _
theorem polysQ_mod {y y' : Nat → Int} (h : ∀ m, m < 3840 → y m % 8380417 = y' m % 8380417) {i : Nat} (hi : i < 15) :
    polysQ y i = polysQ y' i := Sig.Assemble.ofInts_congr fun j hj => h _ (by omega)
theorem abar_mod (A : Mat) {y y' : Nat → Int} (h : ∀ m, m < 3840 → y m % 8380417 = y' m % 8380417) {i : Nat} (hi : i < 8) :
    abar A (polysQ y) i = abar A (polysQ y') i := by
  unfold abar matVec
  rw [polysQ_mod h (show 7 + i < 15 by omega), sumTo_congr fun l hl => by rw [polysQ_mod h (show l < 15 by omega)]]

theorem m65 : level87.m = 16 := by decide
/-- w1Encode. -/
theorem enc_eq (w : Nat → Nat) (h : ∀ n, n < 2048 → w n < 16) (W : Nat → Nat → Int)
    (e : ∀ n, n < 2048 → (W (n / 256) (n % 256)).toNat = w n) : level87.enc w = Sig.Encode.w1Encode W := by
  rw [w1Encode_digits w h W e]
  have b : Sig.bitlength (level87.m - 1) = 4 := by rw [m65]; decide
  unfold Level.enc
  simp only [b]
  rfl
theorem rd_eq (x : Int) (h : 0 ≤ x) : (level87.rd x.toNat : Int) = Sig.Pack.rd x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  have e : (2 ^ 15 * (n : Int) + 8380417) / (2 * 8380417) = (((2 * 1024 * 16 * n + 8380417) / (2 * 8380417) : Nat) : Int) := by
    have : (2 ^ 15 * (n : Int) + 8380417) = ((2 * 1024 * 16 * n + 8380417 : Nat) : Int) := by omega
    rw [this]; exact (Int.natCast_ediv _ (2 * 8380417)).symm
  unfold Level.rd Sig.Pack.rd Sig.Pack.rd'
  rw [m65, Int.toNat_natCast, e]
  generalize (2 * 1024 * 16 * n + 8380417) / (2 * 8380417) = z
  omega
/-- The candidate ν. -/
theorem cand_raw (u a b : Int) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((((2 * 1024 * 16 * u.toNat + 8380417) / (2 * 8380417) + (level87.rd a.toNat + level87.rd b.toNat) % (1024 * 16) + 512) % (1024 * 16) / 1024 : Nat) : Int)
      = Sig.Pack.high ((Sig.Pack.rd u + Sig.Pack.rd a + Sig.Pack.rd b) % 2 ^ 14) := by
  rw [← rd_eq a ha, ← rd_eq b hb]
  generalize level87.rd a.toNat = x
  generalize level87.rd b.toNat = y
  unfold Sig.Pack.high Sig.Pack.rd Sig.Pack.rd'
  omega

/-- Laws that agree on a common part, and tests that compare on it. -/
theorem couple {α β γ : Type} {P : Dist α} {Q : Dist β} (φ : α → γ) (ψ : β → γ) (h : ∀ G : γ → Rat, P.E (fun a => G (φ a)) = Q.E fun b => G (ψ b))
    {f : α → Rat} {g : β → Rat} (g0 : ∀ b, 0 ≤ g b) (c : ∀ a b, φ a = ψ b → f a ≤ g b) : P.E f ≤ Q.E g := by
  let top : List (α × Rat) → γ → Rat := fun l z => l.foldr (fun a r => if φ a.1 = z then (if f a.1 ≤ r then r else f a.1) else r) 0
  have up : ∀ l z, ∀ a ∈ l, φ a.1 = z → f a.1 ≤ top l z := fun l z => by
    induction l with
    | nil => exact fun _ h => nomatch h
    | cons x l ih =>
      intro a ha e
      show _ ≤ if φ x.1 = z then (if f x.1 ≤ top l z then top l z else f x.1) else top l z
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [if_pos e]; split
        · assumption
        · exact Rat.le_refl
      · have := ih a ha e
        split
        · split
          · exact this
          · rename_i c; exact Rat.le_trans this (Rat.le_of_lt (Rat.not_le.1 c))
        · exact this
  have dn : ∀ l b, top l (ψ b) ≤ g b := fun l b => by
    induction l with
    | nil => exact g0 b
    | cons x l ih =>
      show (if φ x.1 = ψ b then (if f x.1 ≤ top l (ψ b) then top l (ψ b) else f x.1) else top l (ψ b)) ≤ _
      split
      · rename_i e; split
        · exact ih
        · exact c _ _ e
      · exact ih
  refine Rat.le_trans (E_mono_supp (g := fun a => top P.atoms (φ a)) fun a ⟨w, hw, _⟩ => up _ _ (a, w) hw rfl) ?_
  rw [h (top P.atoms)]
  exact E_mono _ fun b => dn _ b
end E2E.LF
