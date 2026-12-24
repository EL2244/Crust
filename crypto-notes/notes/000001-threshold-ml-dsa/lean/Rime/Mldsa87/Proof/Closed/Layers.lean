import Rime.Mldsa87.Proof.Closed.Real
open Rime.Mldsa87.MaskedForm.Constants Rime.Mldsa87.MaskedForm.Numbers
noncomputable section
set_option exponentiation.threshold 2700
namespace Rime.Mldsa87.MaskedForm.Model.Closed
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen

variable {v : Gains} {f : ℕ → ℕ → ℕ} {Q : ℕ}
structure Size (Q : ℕ) : Prop where (lo : 2 ^ 35 ≤ Q) (hi : Q ≤ 2 ^ 256)
theorem Size.eps (S : Size Q) : 1 / 2 ^ 221 ≤ Closed.eps Q ∧ Closed.eps Q ≤ 1 := by
  have a : (2 : ℝ) ^ 35 ≤ Q := by exact_mod_cast S.lo
  have b : (Q : ℝ) ≤ 2 ^ 256 := by exact_mod_cast S.hi
  unfold Closed.eps; constructor <;> linarith
theorem cnt {m : ℕ} (h : m ≤ Q) {a : ℝ} (s : ℕ) (ha : 0 ≤ a) : 0 ≤ (m : ℝ) * (a / 2 ^ (256 + s)) ∧ (m : ℝ) * (a / 2 ^ (256 + s)) ≤ a / 2 ^ s * eps Q := by
  have : (m : ℝ) ≤ Q := by exact_mod_cast h
  refine ⟨by positivity, (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)⟩
  unfold eps; rw [pow_add]; field_simp
theorem pair (S : Size Q) {m : ℕ} (h : m ≤ Q) : 0 ≤ (m : ℝ) * (m - 1) / 2 / 2 ^ 512 ∧ (m : ℝ) * (m - 1) / 2 / 2 ^ 512 ≤ eps Q / 2 := by
  have a : (m : ℝ) ≤ Q := by exact_mod_cast h
  have b : (Q : ℝ) ≤ 2 ^ 256 := by exact_mod_cast S.hi
  have z : 0 ≤ (m : ℝ) * (m - 1) := by
    rcases Nat.eq_zero_or_pos m with e | e
    · simp [e]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast e
      exact mul_nonneg (by linarith) (by linarith)
  have c : (m : ℝ) * (m - 1) ≤ Q * 2 ^ 256 := (mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) - 1 ≤ 2 ^ 256) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right a (by positivity))
  refine ⟨by positivity, ?_⟩
  unfold eps; linarith
theorem pair' (S : Size Q) {m : ℕ} (h : m ≤ Q) : 0 ≤ (m : ℝ) * (m - 1) / 2 / ((2 ^ 512 : ℕ) : ℝ) ∧
    (m : ℝ) * (m - 1) / 2 / ((2 ^ 512 : ℕ) : ℝ) ≤ eps Q / 2 := by rw [Nat.cast_pow, Nat.cast_ofNat]; exact pair S h
theorem tiny : 0 ≤ ec * Constants.cell ∧ ec * Constants.cell ≤ 1 / 2 ^ 700 := by
  have e : ec ≤ 2 := by unfold ec Constants.eps; norm_num
  have c : Constants.cell ≤ 1 / 2 ^ 701 := (zpow_le_zpow_right₀ one_le_two (show (-2600 : ℤ) ≤ -701 by norm_num)).trans (by norm_num)
  have c0 : 0 ≤ Constants.cell := zpow_nonneg zero_le_two _
  have e0 : 0 ≤ ec := by unfold ec Constants.eps; norm_num
  exact ⟨mul_nonneg e0 c0, (mul_le_mul e c c0 zero_le_two).trans (by norm_num)⟩
theorem fresh (S : Size Q) {a m : ℕ} (ha : a ≤ Q) (hm : m ≤ 2 ^ 82) :
    0 ≤ (a : ℝ) * m * (ec * Constants.cell) ∧ (a : ℝ) * m * (ec * Constants.cell) ≤ 1 / 2 ^ 302 := by
  have a' : (a : ℝ) ≤ 2 ^ 256 := by exact_mod_cast ha.trans S.hi
  have m' : (m : ℝ) ≤ 2 ^ 82 := by exact_mod_cast hm
  exact ⟨mul_nonneg (by positivity) tiny.1, (mul_le_mul (mul_le_mul a' m' (by positivity) (by positivity)) tiny.2 tiny.1
    (by positivity)).trans (by norm_num)⟩
theorem end_nonneg (S : Size Q) (L : Lin v f) {F : Core.Frame} {D} (h : f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) ≤ Q) :
    0 ≤ Core.endAdv F v D := by
  refine le_min ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg ?_)
  rw [(L.under _ _).factor]; exact (pair' S h).1
theorem unset_le (S : Size Q) (L : Lin v f) {F : Core.Frame} {φ : Core.Figures} (hn : F.na ≤ 2 ^ 72) (ht : F.tries = 480)
    (he : φ.e = ec) (hc : φ.cell = Constants.cell) {D} (h₁ : f 1 (8 * (F.na * (F.tries + 1)) + 8) ≤ Q) (h₂ : f 1 8 ≤ Q)
    (e0 : 0 ≤ Core.endAdv F v D) : 0 ≤ Core.unsetBound F φ v D ∧ Core.unsetBound F φ v D ≤ Core.endAdv F v D + 1 / 2 ^ 300 := by
  have hm : F.na * (F.tries + 1) ≤ 2 ^ 81 := by rw [ht]; omega
  obtain ⟨a0, a1⟩ := fresh S h₁ (m := F.na * (F.tries + 1)) (by omega)
  obtain ⟨b0, b1⟩ := fresh S h₂ (m := 2 * (F.na * (F.tries + 1))) (by omega)
  simp only [Core.unsetBound, he, hc, L.hideX, L.hideE, L.freshX, L.freshE, abs_zero]
  have e : (f 1 8 : ℝ) * (2 * ((F.na * (F.tries + 1) : ℕ) : ℝ) * ec * Constants.cell) =
      f 1 8 * ((2 * (F.na * (F.tries + 1)) : ℕ) : ℝ) * (ec * Constants.cell) := by push_cast; ring
  rw [e, abs_of_nonneg b0, add_zero, sq_sqrt (add_nonneg e0 a0)]
  constructor <;> linarith
variable {ρ : Row} {W : World ρ.n}
def ch (ρ : Row) : Choice := ⟨order ρ, 2 ^ 18, 480⟩
def Plain (ρ : Row) (W : World ρ.n) (k Λ flip : ℕ) : Prop := let F := Core.Many.frame ρ W 480; let φ := figMasked ρ (order ρ)
  ∀ (C' : PieceSet (Masked.setting ρ W)) v B weak, Num.Fresh v F.na → let D := (Core.Many.toIdeal C').run B
  Core.Many.bound C' φ (ec - 1) (fR (ofRow ρ) (order ρ) (ofRow ρ).bmax) 480 v B weak ≤
    Num.plain (Core.passRate (Masked.setting ρ W)) k Λ (order ρ) ((1 + 1 / 2 ^ 34) * Num.ending flip
      (mlweAt ρ.dist.exact ((Core.toKey F (.claim weak)).run D)) (Core.unsetBound F φ v D) weak) v F.na
structure Caps (ρ : Row) (W : World ρ.n) : Prop where
  (n : ρ.n ≤ 8) (K : ρ.K ≤ 240) (Ni : W.qRun ≤ 2 ^ 64) (No : W.qOff ≤ 2 ^ 94) (Qt : W.qC ≤ 2 ^ 68) (Qs : W.qS ≤ 2 ^ 64)
  (P : 1 ≤ 1 / Core.passRate (Masked.setting ρ W))
structure Nums (ρ : Row) (k Λ flip : ℕ) (E : ℝ) : Prop where
  (top : exp (1792 * (ρ.K * ρ.n : ℕ) / 2 ^ 30 + k / 94000 + Λ / 100 / order ρ) ≤ E) (four : E ≤ 4) (lo : 1000 ≤ flip) (hi : flip ≤ 7000)
theorem masked_le (S : Size Q) (L : Lin v f) (c : Caps ρ W) {k Λ flip E} (u : Nums ρ k Λ flip E) (H : Plain ρ W k Λ flip)
    (C' : PieceSet (Masked.setting ρ W)) (weak : Bool) (B) (N : ℕ) (hf : ∀ j ≤ 2, ∀ n ≤ 2 ^ 22 * W.qS + 64 + 2 * Share.mine ρ N, f j n ≤ Q)
    (ho : 2 ^ 22 * (W.qOff / 2 ^ 30) ≤ Q) :
    let F := Core.Many.frame ρ W 480; let D := (Core.Many.toIdeal C').run ((Share.toSums C').run B)
    masked C' (ch ρ) weak B v N ≤ 2 * eps Q + 1 / Core.passRate (Masked.setting ρ W) * (E * (1 + 1 / 2 ^ 17) *
      (mlweAt ρ.dist.exact ((Core.toKey F (.claim weak)).run D) ^ expo ρ + (if weak then 1 else (flip : ℝ) / 1000) *
        Core.endAdv F (v.under (max · 2) (Share.mine ρ N)) D ^ expo ρ) + eps Q) := by
  intro F D
  have na : W.qS * ρ.K ≤ 240 * 2 ^ 64 := (Nat.mul_le_mul c.Qs c.K).trans (by norm_num)
  have na' : W.qS * ρ.K ≤ W.qS * 240 := Nat.mul_le_mul_left _ c.K
  have L' := L.under (max · 2) (Share.mine ρ N)
  have fa : F.na = W.qS * ρ.K := rfl
  have ft : F.tries = 480 := rfl
  have e0 : 0 ≤ Core.endAdv F _ D := end_nonneg S L' (hf _ (by norm_num) _ (by rw [fa, ft]; omega))
  obtain ⟨u0, u1⟩ := unset_le S L' (F := F) (φ := figMasked ρ (order ρ)) (D := D) (by rw [fa]; omega) rfl rfl rfl
    (hf _ (by norm_num) _ (by rw [fa, ft]; omega)) (hf _ (by norm_num) _ (by omega)) e0
  obtain ⟨p0, p1, p2⟩ := expo_mem ρ
  have up := (rpow_le_rpow u0 u1 p0).trans ((sub e0 (by positivity) p0 p1).trans (add_le_add le_rfl
    (rpow_two_le 300 297 (by positivity) le_rfl p0 (by push_cast; linarith only [p2]))))
  have x0 : 0 ≤ mlweAt ρ.dist.exact ((Core.toKey F (.claim weak)).run D) := abs_nonneg _
  have hX := ending_pow p0 p1 p2 u.lo u.hi x0 u0 (rpow_nonneg e0 _) up weak
  have hy := H C' (v.under (max · 2) (Share.mine ρ N)) ((Share.toSums C').run B) weak (le_of_eq (L'.freshX ..).symm)
  simp only [Num.plain, L'.freshX, L'.freshE] at hy
  obtain ⟨fr0, fr1⟩ := fresh S (a := f (max 1 2) (8 * F.na + 8 + 1 * Share.mine ρ N)) (m := F.na)
    (hf _ (by norm_num) _ (by rw [fa]; omega)) (by rw [fa]; omega)
  have d : (Share.drawn ρ W : ℝ) ≤ 2 ^ 68 * (ρ.K * ρ.n : ℕ) := by
    exact_mod_cast (mul_assoc W.qC ρ.K ρ.n).le.trans (Nat.mul_le_mul_right _ c.Qt)
  have g0 : 0 ≤ (if weak then 1 else (flip : ℝ) / 1000) := by split_ifs <;> positivity
  have E0 : 0 ≤ Num.ending flip (mlweAt ρ.dist.exact ((Core.toKey F (.claim weak)).run D)) (Core.unsetBound F (figMasked ρ (order ρ))
      (v.under (max · 2) (Share.mine ρ N)) D) weak := by unfold Num.ending; split_ifs <;> positivity
  have y0 : 0 ≤ Core.Many.bound C' (figMasked ρ (order ρ)) (ec - 1) (fR (ofRow ρ) (order ρ) (ofRow ρ).bmax) 480
      (v.under (max · 2) (Share.mine ρ N)) ((Share.toSums C').run B) weak :=
    mul_nonneg (zero_le_one.trans c.P) (add_nonneg (add_nonneg (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _))
      (mul_nonneg (exp_pos _).le (rpow_nonneg (sq_nonneg _) _)))
  have b := box_real (mk := 1792 * Share.drawn ρ W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) (γ := 1 - 1 / ((2 ^ 18 : ℕ) : ℝ)) c.P y0
    (mul_nonneg (by norm_num) E0) fr0 (fr1.trans (by norm_num))
    (by positivity) (by positivity) ((exp_le_exp.2 (by rw [Nat.cast_pow, Nat.cast_ofNat]; linarith only [d])).trans u.top) u.four
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold expo; norm_num) hX hy
  obtain ⟨ε0, ε1⟩ := S.eps
  have m := hf 1 (by norm_num) (Share.mine ρ N) (by omega)
  obtain ⟨a0, a1⟩ := pair S m
  obtain ⟨-, a2⟩ := pair' S m
  have h1 : (f 1 (Share.mine ρ N) : ℝ) * (W.qC / 2 ^ 384) ≤ _ := (cnt m (a := W.qC) 128 (Nat.cast_nonneg _)).2
  have qt : (W.qC : ℝ) ≤ 2 ^ 68 := by exact_mod_cast c.Qt
  have no : (W.qOff : ℝ) ≤ 2 ^ 94 := by exact_mod_cast c.No
  have s₁ : (W.qOff : ℝ) ^ 2 ≤ 2 ^ 94 * (2 ^ 264 * eps Q + 2 ^ 30) := by
    have a : (W.qOff : ℝ) ≤ 2 ^ 8 * Q + 2 ^ 30 := by exact_mod_cast (by omega : W.qOff ≤ 2 ^ 8 * Q + 2 ^ 30)
    rw [sq]; exact mul_le_mul no (by unfold Closed.eps; linarith only [a]) (Nat.cast_nonneg _) (by norm_num)
  have s₂ : (W.qC : ℝ) ^ 2 ≤ (2 ^ 68) ^ 2 := by gcongr
  have s₃ : (W.qC : ℝ) / 2 ^ 128 * eps Q ≤ 2 ^ 68 / 2 ^ 128 * eps Q := by gcongr
  have b' := b.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (show (1 : ℝ) / 2 ^ 240 ≤ eps Q by linarith only [ε0]))
    (zero_le_one.trans c.P))
  have r0 := (mul_nonneg (exp_pos _).le (rpow_nonneg y0 _)).trans b'
  simp only [masked, ch, L.collide, L.factor, L.hideE, L.hideX]
  generalize 1 / Core.passRate (Masked.setting ρ W) * _ = R at b' r0 ⊢
  generalize exp _ * _ ^ (1 - 1 / ((2 ^ 18 : ℕ) : ℝ)) = Y at b' ⊢
  refine (add_le_add le_rfl (flat (y := R + 11 / 10 * eps Q) ?_ (by linarith only [r0, ε0]))).trans ?_
  · linarith only [b', a1, a2, h1, s₃, ε0]
  · linarith only [a1, s₁, s₂, ε0]

section Key
variable {G : Setting} {T : Signer G} {c : Win} {C' : PieceSet G} {ld : Party G} {A : Attacker T}
theorem sq_le {a : ℕ} (h : 2 ^ 22 * a ≤ Q) : (a : ℝ) ^ 2 ≤ 2 ^ 234 * (a * eps Q) := by
  have a' : (a : ℝ) ≤ 2 ^ 234 * eps Q := by
    have : (2 : ℝ) ^ 22 * a ≤ Q := by exact_mod_cast h
    unfold eps; linarith
  rw [sq, mul_left_comm]; exact mul_le_mul_of_nonneg_left a' (Nat.cast_nonneg _)
theorem mul_le {a M : ℕ} (h : 2 ^ 17 * M ≤ Q) : ((a * M : ℕ) : ℝ) ≤ 2 ^ 239 * (a * eps Q) := by
  have a' : (M : ℝ) ≤ 2 ^ 239 * eps Q := by
    have : (2 : ℝ) ^ 17 * M ≤ Q := by exact_mod_cast h
    unfold eps; linarith
  rw [Nat.cast_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left a' (Nat.cast_nonneg _)
theorem run_le (S : Size Q) (L : Lin v f) (hn : G.n ≤ 8) (hC : #G.W.C + 1 ≤ G.n) (hi : 2 ^ 22 * G.W.qRun ≤ Q) {M n r : ℕ}
    (hM : 2 ^ 17 * M ≤ Q) (h₁ : f 1 n ≤ Q) (h₂ : f (width G) n ≤ Q) {x X : ℝ} (hx : x ≤ X) (X0 : 0 ≤ X) :
    solvers.run T c C' ld A v M n r x ≤ X +
      ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A))) +
      ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) + (1001 / 1000 * G.W.qRun + (3 * G.n + 1) / 2) * eps Q := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have i0 : 0 ≤ (G.W.qRun : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have a₁ := sq_le hi
  have a₂ := mul_le (a := G.W.qRun) hM
  have e₁ : (f 1 n : ℝ) * (G.W.qRun / 2 ^ 512) ≤ G.W.qRun / 2 ^ 256 * eps Q := (cnt h₁ 256 (Nat.cast_nonneg _)).2
  have e₂ : (f 1 n : ℝ) * (G.n / 2 ^ 256) ≤ G.n / 2 ^ 0 * eps Q := (cnt h₁ 0 (Nat.cast_nonneg _)).2
  have e₃ : (f 1 n : ℝ) * ((G.n ^ 2 : ℕ) / 2 ^ 512) ≤ (G.n ^ 2 : ℕ) / 2 ^ 256 * eps Q := (cnt h₁ 256 (Nat.cast_nonneg _)).2
  have e₄ : (f 1 n : ℝ) * (G.W.qRun / 2 ^ 256) ≤ G.W.qRun / 2 ^ 0 * eps Q := (cnt h₁ 0 (Nat.cast_nonneg _)).2
  have e₅ : (f 1 n : ℝ) * ((1 : ℕ) / 2 ^ 384) ≤ (1 : ℕ) / 2 ^ 128 * eps Q := (cnt h₁ 128 (Nat.cast_nonneg _)).2
  have n2 : G.n ^ 2 ≤ 64 := Nat.pow_le_pow_left hn 2
  have b₂ : 0 ≤ (G.n : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have b₃ : ((G.n ^ 2 : ℕ) : ℝ) * eps Q ≤ 64 * eps Q := mul_le_mul_of_nonneg_right (by exact_mod_cast n2) ε
  have d₂ : ((G.n ^ 2 + G.n + 1 : ℕ) : ℝ) ^ 2 ≤ 73 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega)) 2
  have d₃ : ((G.n ^ 2 : ℕ) : ℝ) ^ 2 ≤ 64 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast n2) 2
  have g : (#G.W.C + 1 : ℝ) * ((f (width G) n : ℝ) * (f (width G) n - 1) / 2 / ((2 ^ 512 : ℕ) : ℝ)) ≤ G.n * (eps Q / 2) :=
    mul_le_mul (by exact_mod_cast hC) (pair' S h₂).2 (pair' S h₂).1 (Nat.cast_nonneg _)
  have k0 : 0 ≤ ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have p0 : 0 ≤ ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) :=
    sum_nonneg fun _ _ => abs_nonneg _
  have o : ((G.W.qRun * M + 1 : ℕ) : ℝ) = ((G.W.qRun * M : ℕ) : ℝ) + 1 := Nat.cast_succ _
  have one : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  simp only [Solvers.run, solvers, hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, L.hideX, L.hideE, L.factor, add_zero]
  refine le_trans (le_of_eq (by rw [add_zero])) (flat ?_ (by linarith only [X0, k0, p0, i0, ε, b₂]))
  rw [o]; rw [one] at e₅ ⊢
  linarith only [hx, a₁, a₂, e₁, e₂, e₃, e₄, e₅, b₂, b₃, d₂, d₃, g, ε0, i0]
theorem terms_le (S : Size Q) (L : Lin v f) (hn : G.n ≤ 8) (hi : 2 ^ 22 * G.W.qRun ≤ Q) {w N : ℕ} (hM : 2 ^ 17 * calls G w N ≤ Q)
    (h₁ : f 1 (calls G w N) ≤ Q) (h₂ : f 1 (calls G w (calls G w N) + 1 * calls G w N) ≤ Q) {x Y : ℕ → ℝ} (Y0 : ∀ r, 0 ≤ Y r)
    (hY : ∀ r, solvers.run T c C' ld A (v.under id (calls G w N)) (calls G w N) (calls G w (calls G w N)) r (x r) ≤ Y r) :
    solvers.terms T c C' ld w A v N x ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) +
      ∑ r ∈ range G.W.qG, Y r + (7 / 10 + G.n + G.W.qRun / 2 ^ 15) * eps Q := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have i0 : 0 ≤ (G.W.qRun : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have a₁ := sq_le hi
  have a₂ := mul_le (a := G.W.qRun) hM
  have e₁ : (f 1 (calls G w (calls G w N) + 1 * calls G w N) : ℝ) * (G.W.qRun / 2 ^ 512) ≤ G.W.qRun / 2 ^ 256 * eps Q :=
    (cnt h₂ 256 (Nat.cast_nonneg _)).2
  have e₂ : (f 1 (calls G w N) : ℝ) * (G.n / 2 ^ 256) ≤ G.n / 2 ^ 0 * eps Q := (cnt h₁ 0 (Nat.cast_nonneg _)).2
  have b₂ : 0 ≤ (G.n : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have d : (G.n : ℝ) ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) 2
  have s := sum_le_sum (s := range G.W.qG) fun r _ => hY r
  have s0 : 0 ≤ ∑ r ∈ range G.W.qG, Y r := sum_nonneg fun r _ => Y0 r
  have u0 : 0 ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have t := flat (x := ((G.W.qRun * calls G w N : ℕ) : ℝ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 +
    (f 1 (calls G w (calls G w N) + 1 * calls G w N) : ℝ) * (G.W.qRun / 2 ^ 512) + G.W.qRun ^ 2 / (2 * 2 ^ 512))
    (y := G.W.qRun / 2 ^ 15 * eps Q) (by linarith only [a₁, a₂, e₁, i0]) (by linarith only [i0])
  have p := (pair S h₁).2
  simp only [Solvers.terms, (L.under _ _).hideX, (L.under _ _).hideE, L.hideX, L.hideE, L.collide, id]
  refine flat ?_ (by linarith only [u0, s0, i0, ε, b₂])
  simp only [solvers] at s ⊢
  linarith only [s, t, p, e₂, b₂, d, ε0]
theorem heading_le (S : Size Q) (L : Lin v f) (hn : G.n ≤ 8) {n : ℕ} (h : f 1 n ≤ Q) :
    Whole.heading A v n ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run A))) + (727 / 10 + G.n) * eps Q := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have e₁ {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 72) : max 0 ((f 1 n : ℝ) * (a / 2 ^ 512)) ≤ 72 / 2 ^ 256 * eps Q :=
    max_le (by positivity) ((cnt h 256 a0).2.trans (by gcongr))
  have e₃ {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 72) : max 0 ((f 1 n : ℝ) * (a / 2 ^ 256)) ≤ 72 / 2 ^ 0 * eps Q :=
    max_le (by positivity) ((cnt h 0 a0).2.trans (by gcongr))
  have e₂ : (f 1 n : ℝ) * (G.n / 2 ^ 256) ≤ G.n / 2 ^ 0 * eps Q := (cnt h 0 (Nat.cast_nonneg _)).2
  have b₂ : 0 ≤ (G.n : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have d : (G.n : ℝ) ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) 2
  have p := (pair S h).2
  have u0 : 0 ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run A))) :=
    sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  simp only [Whole.heading, L.hideX, L.hideE, L.collide, L.search]
  refine (add_le_add (e₁ (by norm_num) (by norm_num)) (flat (y := ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run A))) +
    (726 / 10 + G.n) * eps Q) ?_ (by linarith only [u0, ε, b₂]))).trans (by linarith only [ε])
  refine (add_le_add (add_le_add (add_le_add (add_le_add le_rfl (e₃ (by norm_num) (by norm_num))) le_rfl) e₂) le_rfl).trans ?_
  linarith only [b₂, d, p, ε0]
end Key
end Rime.Mldsa87.MaskedForm.Model.Closed
