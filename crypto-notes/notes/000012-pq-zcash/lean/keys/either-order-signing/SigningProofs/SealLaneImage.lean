import SigningProofs.FieldInstances
/-! The seal's lane: the final coin, and the one-message image word by word. -/
namespace EitherOrderSigning.SignatureRows
open DecisionTreeGames Round RoundByRound RingIntegerLemmas RoundingExtraction Polynomial Finset Function
/-- a false lane claim survives the draw (a, mu), whatever the rows add -/
theorem s3 {K A : Type} [CommRing K] [IsDomain K] [Fintype A] [Nonempty A] {φ : Wo → K} (h : Hit φ 1 (1 / 2 ^ 128)) {δ : K} (ne : δ ≠ 0) (ρ : A → K) :
    Coin 5 fun c : A × Wo => φ c.2 * δ + ρ c.1 ≠ 0 := by
  rw [Coin, Pr, avg_prod]
  exact Round.avg_le fun a => (Pr_mono fun c e => by linear_combination not_not.1 e).trans ((line h (a := ρ a) (b := δ + ρ a) (a' := 0) (b' := 0)
    fun e => ne (by simpa [(Prod.mk.inj e).1] using (Prod.mk.inj e).2)).trans (by norm_num))
namespace OneImage
open OneMessageSigner hiding N lin
inductive Ce | z (p : Fin 7 × N) | u (p : Fin 8 × N) | w (p : Fin 8 × N) | t (p : Fin 8 × N) | c (d : N) deriving DecidableEq, Fintype
structure Par where
  a : Fin 8 → Fin 7 → N → ℤ
  (Z U l1 : ℤ)
  (n lt LN LH : ℕ)
  ok : n ≤ 2 ^ LN ∧ lt + 1 ≤ 2 ^ lt ∧ lt + LN = 6 + LH ∧ LH ≤ 9
  load : (2 ^ 18 ≤ Z ∧ Z < 2 ^ 19) ∧ (2 ^ 18 < U ∧ U < 2 * 261888) ∧ (∀ k, ∑ j, ∑ i, |a k j i| ≤ l1) ∧ Z * l1 + 2 ^ 32 < 2 ^ 51
variable (p : Par)
def ws : Ce → List ℤ
  | .z _ => bin 19 ++ [2 * p.Z - 2 ^ 19 + 1] | .u _ => bin 19 ++ [2 * p.U - 2 ^ 19] | .w _ => bin 4 | .t _ => bin 10 | .c _ => bin 1 ++ [-1]
def off : Ce → ℤ | .z _ => p.Z | .u _ => p.U - 1 | _ => 0
def pos (s : ℕ) (c : Ce) (q : ℕ) : ℕ := 64 * 1656 * s + match c with
  | .z y => let i := 256 * y.1 + y.2.val; if q < 16 then 16 * i + q else 64 * 448 + 4 * i + (q - 16)
  | .u y => let i := 256 * y.1 + y.2.val; if q < 16 then 64 * 560 + 16 * i + q else 64 * 1072 + 4 * i + (q - 16)
  | .w y => 64 * 1200 + 4 * (256 * y.1 + y.2.val) + q
  | .t y => 64 * 1328 + 8 * (256 * q + y.2.val) + y.1
  | .c d => 64 * 1648 + 2 * d.val + q
def lin (v : Ce → ℤ) (k : Fin 8) (i : N) : ℤ := ∑ j, nmul (p.a k j) (fun m => v (.z (j, m))) i - 523776 * v (.w (k, i)) - v (.u (k, i))
def img : Img Ce := { p with
  T := p.lt + 1, LW := 11 + p.lt, wt := lay (ws p) pos, off := off p, Del := 8192, B2 := 0, M0 := 0, Xm := 0, Nm := 0
  M k i := mat (lin p · k i)
  Tm k m := mat (· (.t (k, m))), Cm d := mat (· (.c d)) }
variable (b : ℕ → ℕ → Bool)
def EE (r : ℕ) : Vec 8 ℤ := let v := (img p).val b r; Ez p.a (v ∘ .z) (v ∘ .c) (v ∘ .t) (v ∘ .w) (v ∘ .u)
/-- R's ranges, for ALL bits -/
theorem rng (r) : let v := (img p).val b r
    Le (v ∘ .z) p.Z ∧ In (-p.U + 1) p.U (v ∘ .u) ∧ In 0 15 (v ∘ .w) ∧ In 0 1023 (v ∘ .t) ∧ ∀ d, |v (.c d)| ≤ 1 := by
  have h : ∀ c {lo hi}, Reach (ws p c) lo hi → lo - off p c ≤ (img p).val b r c ∧ (img p).val b r c ≤ hi - off p c := fun c _ _ h => by
    rw [val_lay _ rfl]; exact ((h _).1 ⟨_, rfl⟩).imp (sub_le_sub_right · _) (sub_le_sub_right · _)
  obtain ⟨x, y, z⟩ := weightsM p.load.1 p.load.2.1
  exact ⟨fun q => by have := h (.z q) x; simp only [off, Function.comp, abs_le] at *; omega, fun q => by have := h (.u q) y; simp only [off, Function.comp] at *; omega,
    fun q => h (.w q) (bin_reach 4), fun q => h (.t q) (bin_reach 10), fun d => abs_le.2 (h (.c d) z)⟩
/-- on the image's words (q | EE is R's ring row: E_R) -/
theorem lane_one_words {k} (hk : Next (img p) b (fld _ _) k) (bad : ∃ r y, (img p).live r ∧ ¬ 8380417 ∣ EE p b r y) :
    head (img p) fun e rho rn rm v => fRead (img p) rho rn rm [] 0 e v (tail (img p) (fld _ _) k) := by
  have e : ∀ r j i, (img p).E b r j i = EE p b r (j, i) := fun r j i => by
    have e : ∀ c, (img p).ap b (mat (· c)) r = (img p).val b r c := fun c => ap_mat _ b r fun _ _ => rfl
    have : EE p b r (j, i) = lin p ((img p).val b r) j i - 8192 * nmul (fun d => (img p).val b r (.c d)) (fun m => (img p).val b r (.t (j, m))) i := by
      simp only [EE, Ez, lin, Function.comp_def]; ring
    rw [this, ← ap_mat _ b r (f := (lin p · j i)) fun u v => by simp only [lin, Pi.add_apply, nmul_add, sum_add_distrib]; ring]
    simp only [← e]; simp only [Img.E, img, Pi.zero_apply, add_zero]
  refine lane_one_sound _ _ b _ _ _ k hk (fun r j i => ?_) (let ⟨r, y, l, n⟩ := bad; ⟨r, y.1, y.2, l, e .. ▸ n⟩)
  obtain ⟨z, u, w, t, c⟩ := rng p b r
  exact e .. ▸ E_bound z p.load.2.2.1 c t w (fun q => by have := u q; have := p.load.2.1; rw [abs_le]; omega) p.load.2.2.2 _
end OneImage
end EitherOrderSigning.SignatureRows
#print axioms EitherOrderSigning.SignatureRows.s3
#print axioms EitherOrderSigning.SignatureRows.OneImage.rng
#print axioms EitherOrderSigning.SignatureRows.OneImage.lane_one_words
