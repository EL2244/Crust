import Rime.Estimates.Repair.Proof.Closed.Real
import Rime.Estimates.Repair.Proof.HashBytes.Game
open Rime.Model
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Estimates.Repair.Closed
open Classical Real Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Closed (Lin eps Size cnt pair pair' mul_le)
open Rime.Estimates.Keygen (width)
variable {v : Gains} {f : ℕ → ℕ → ℕ} {Q : ℕ} {G : Setting} {T : Signer G} {c : Win} {C' : PieceSet G} {ld : Party G}
section
open Rime.Estimates.Repair.Still.Keygen
variable {A : Still.Attacker T}
theorem run_le (S : Size Q) (L : Lin v f) (hn : G.n ≤ 10) (hC : #G.W.C + 1 ≤ 7) (hi : G.W.qRun ≤ 2 ^ 64) {κ : ℕ} (hc : #(cover C') ≤ κ)
    (κ1 : 1 ≤ κ) (κ2 : κ ≤ 56) {M n r : ℕ} (hM : 2 ^ 17 * M ≤ Q) (h₁ : f 1 n ≤ Q) (h₂ : f (width G) n ≤ Q) {x X : ℝ} (hx : x ≤ X) (X0 : 0 ≤ X) :
    solvers.run T c C' ld A v M n r x ≤ X +
      ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A))) +
      ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) +
      (1001 / 1000 * κ * G.W.qRun + 14) * eps Q := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have i0 : 0 ≤ (G.W.qRun : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have i1 : (G.W.qRun : ℝ) * eps Q ≤ (κ * G.W.qRun : ℕ) * eps Q :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_left _ κ1) ε
  have m1 : #(cover C') * G.W.qRun ≤ κ * G.W.qRun := Nat.mul_le_mul_right _ hc
  have i2 : ((#(cover C') * G.W.qRun : ℕ) : ℝ) * eps Q ≤ (κ * G.W.qRun : ℕ) * eps Q := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) ε
  have a₀ := Model.Closed.sq_le S hi
  have a₁ := sq_le S (a := #(cover C') * G.W.qRun) (m1.trans ((Nat.mul_le_mul κ2 hi).trans (by norm_num)))
  have a₂ := mul_le (a := G.W.qRun) hM
  have e₁ : (f 1 n : ℝ) * (G.W.qRun / 2 ^ 512) ≤ G.W.qRun / 2 ^ 256 * eps Q := (cnt h₁ 256 (Nat.cast_nonneg _)).2
  have e₂ : (f 1 n : ℝ) * (G.n / 2 ^ 256) ≤ G.n / 2 ^ 0 * eps Q := (cnt h₁ 0 (Nat.cast_nonneg _)).2
  have e₃ : (f 1 n : ℝ) * ((G.n ^ 2 : ℕ) / 2 ^ 512) ≤ (G.n ^ 2 : ℕ) / 2 ^ 256 * eps Q := (cnt h₁ 256 (Nat.cast_nonneg _)).2
  have e₄ : (f 1 n : ℝ) * ((#(cover C') * G.W.qRun : ℕ) / 2 ^ 256) ≤ (#(cover C') * G.W.qRun : ℕ) / 2 ^ 0 * eps Q :=
    (cnt h₁ 0 (Nat.cast_nonneg _)).2
  have e₅ : (f 1 n : ℝ) * ((1 : ℕ) / 2 ^ 384) ≤ (1 : ℕ) / 2 ^ 128 * eps Q := (cnt h₁ 128 (Nat.cast_nonneg _)).2
  have n2 : G.n ^ 2 ≤ 100 := Nat.pow_le_pow_left hn 2
  have b₂ : (G.n : ℝ) * eps Q ≤ 10 * eps Q := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ε
  have b₃ : ((G.n ^ 2 : ℕ) : ℝ) * eps Q ≤ 100 * eps Q := mul_le_mul_of_nonneg_right (by exact_mod_cast n2) ε
  have d₂ : ((G.n ^ 2 + G.n + 1 : ℕ) : ℝ) ^ 2 ≤ 111 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega)) 2
  have d₃ : ((G.n ^ 2 : ℕ) : ℝ) ^ 2 ≤ 100 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast n2) 2
  have g : (#G.W.C + 1 : ℝ) * ((f (width G) n : ℝ) * (f (width G) n - 1) / 2 / ((2 ^ 512 : ℕ) : ℝ)) ≤ 7 * (eps Q / 2) :=
    mul_le_mul (by exact_mod_cast hC) (pair' S h₂).2 (pair' S h₂).1 (by norm_num)
  have k0 : 0 ≤ ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have p0 : 0 ≤ ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) :=
    sum_nonneg fun _ _ => abs_nonneg _
  have o : ((G.W.qRun * M + 1 : ℕ) : ℝ) = ((G.W.qRun * M : ℕ) : ℝ) + 1 := Nat.cast_succ _
  have one : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  have t : (1001 / 1000 * κ * G.W.qRun + 14) * eps Q = 1001 / 1000 * ((κ * G.W.qRun : ℕ) * eps Q) + 14 * eps Q := by push_cast; ring
  rw [t]
  simp only [Solvers.run, solvers, toll, hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, L.hideX, L.hideE, L.factor, add_zero]
  refine le_trans (le_of_eq (by rw [add_zero])) (Closed.flat ?_ (by linarith only [X0, k0, p0, i0, i1, ε]))
  rw [o]; rw [one] at e₅ ⊢
  linarith only [hx, a₀, a₁, a₂, e₁, e₂, e₃, e₄, e₅, b₂, b₃, d₂, d₃, g, ε0, i0, i1, i2]
theorem terms_le (S : Size Q) (L : Lin v f) (hi : G.W.qRun ≤ 2 ^ 64) {w N : ℕ} (hM : 2 ^ 17 * calls G w N ≤ Q)
    (h₁ : f 1 (calls G w N) ≤ Q) (h₂ : f 1 (calls G w (calls G w N) + 1 * calls G w N) ≤ Q) {x Y : ℕ → ℝ}
    (hY : ∀ r, solvers.run T c C' ld A (v.under id (calls G w N)) (calls G w N) (calls G w (calls G w N)) r (x r) ≤ Y r) :
    solvers.terms T c C' ld w A v N x ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) +
      ∑ r ∈ range G.W.qG, Y r + (1 / 2 + G.W.qRun / 2 ^ 15) * eps Q := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have i0 : 0 ≤ (G.W.qRun : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have a₁ := Model.Closed.sq_le S hi
  have a₂ := mul_le (a := G.W.qRun) hM
  have e₁ : (f 1 (calls G w (calls G w N) + 1 * calls G w N) : ℝ) * (G.W.qRun / 2 ^ 512) ≤ G.W.qRun / 2 ^ 256 * eps Q :=
    (cnt h₂ 256 (Nat.cast_nonneg _)).2
  have s := sum_le_sum (s := range G.W.qG) fun r _ => hY r
  have t := Closed.flat (x := ((G.W.qRun * calls G w N : ℕ) : ℝ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 +
    (f 1 (calls G w (calls G w N) + 1 * calls G w N) : ℝ) * (G.W.qRun / 2 ^ 512) + G.W.qRun ^ 2 / (2 * 2 ^ 512))
    (y := G.W.qRun / 2 ^ 15 * eps Q) (by linarith only [a₁, a₂, e₁, i0]) (by linarith only [i0])
  have p := (pair S h₁).2
  simp only [Solvers.terms, (L.under _ _).hideX, (L.under _ _).hideE, L.collide, id]
  simp only [solvers] at s ⊢
  linarith only [s, t, p]
end
variable [M : Caps] {A : Attacker T}
theorem seeds_le (S : Size Q) (hn : G.n ≤ 10) (hN : M.devices ≤ 2 ^ 64) {m : ℕ} (h : m ≤ Q) :
    (m : ℝ) * ((G.n + M.devices) / 2 ^ 256) + (G.n + M.devices) ^ 2 / (2 * 2 ^ 256) ≤ (10001 / 1000 + 10005 / 10000 * M.devices) * eps Q := by
  have ε : 0 ≤ eps Q := by linarith only [S.eps.1]
  have e : (m : ℝ) * ((G.n + M.devices) / 2 ^ 256) ≤ (G.n + M.devices) / 2 ^ 0 * eps Q := (cnt h 0 (by positivity)).2
  have a := sq_le S (a := G.n + M.devices) (by omega)
  have b : (G.n : ℝ) * eps Q ≤ 10 * eps Q := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ε
  have z : 0 ≤ (M.devices : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  rw [Nat.cast_add] at a
  linarith only [e, a, b, z, ε]
theorem over_le (S : Size Q) (L : Lin v f) (hn : G.n ≤ 10) (hN : M.devices ≤ 2 ^ 64) (hG : M.messages ≤ 2 ^ 64) (hT : M.restores ≤ 2 ^ 64) {w N : ℕ}
    (hM : 2 ^ 17 * (N + 1) ≤ Q) (h₁ : f 1 (Keygen.calls G w N) ≤ Q) {x : ℕ → ℝ} {Y : ℝ} (Y0 : 0 ≤ Y)
    (hY : Still.Keygen.solvers.terms T c C' ld w ((Moves.toStill T).run A) (v.under id ((8 * G.n + 16) * (N + 2))) (2 * (N + 2)) x ≤ Y) :
    Keygen.solvers.terms T c C' ld w A v N x ≤ Y + ∑ i ∈ range M.keys, ∑ j ∈ range M.perKey,
      (cca G.W.kem ((toLast G.W.kem _ _ M.keys M.perKey i j).run ((Moves.toLasting T c).run A)) +
        slip G.W.kem ((toSlip G.W.kem _ _ M.keys M.perKey i j).run ((Moves.toLasting T c).run A))) +
      (106 / 10 + 10005 / 10000 * M.devices + 1001 / 1000 * M.messages) * eps Q := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have g0 : 0 ≤ (M.messages : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have n0 : 0 ≤ (M.devices : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have s := seeds_le (G := G) S hn hN h₁
  have a := Model.Closed.sq_le S hG
  have e₁ : (f 1 (Keygen.calls G w N) : ℝ) * (M.messages / 2 ^ 256) ≤ M.messages / 2 ^ 0 * eps Q := (cnt h₁ 0 (Nat.cast_nonneg _)).2
  have e₂ : (f 1 (Keygen.calls G w N) : ℝ) * (M.messages / 2 ^ 512) ≤ M.messages / 2 ^ 256 * eps Q := (cnt h₁ 256 (Nat.cast_nonneg _)).2
  have p := (pair S h₁).2
  have z : ((M.messages + M.restores : ℕ) : ℝ) ≤ 2 ^ 65 := by exact_mod_cast (by omega : M.messages + M.restores ≤ 2 ^ 65)
  have b : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 2 ^ 239 * (2 ^ 256 * eps Q) := by
    have u := mul_le (a := N + 1) hM
    have u' : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (by have := S.hi; omega : N + 1 ≤ 2 ^ 256)
    rw [Nat.cast_mul, ← sq] at u
    exact u.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u' ε) (by positivity))
  have k0 : 0 ≤ ∑ i ∈ range M.keys, ∑ j ∈ range M.perKey,
      (cca G.W.kem ((toLast G.W.kem _ _ M.keys M.perKey i j).run ((Moves.toLasting T c).run A)) +
        slip G.W.kem ((toSlip G.W.kem _ _ M.keys M.perKey i j).run ((Moves.toLasting T c).run A))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  simp only [Keygen.Solvers.terms, Keygen.solvers, Keygen.hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, L.hideX, L.hideE,
    L.collide, add_zero, Nat.cast_add G.n]
  refine le_trans (le_of_eq (by rw [add_zero])) (Closed.flat ?_ (by linarith only [Y0, k0, g0, n0, ε]))
  linarith only [hY, s, a, e₁, e₂, p, z, b, ε0, g0]
theorem heading_le (S : Size Q) (L : Lin v f) (hn : G.n ≤ 10) (hN : M.devices ≤ 2 ^ 64) {n : ℕ} (h : f 1 n ≤ Q) :
    Whole.heading A v n ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Whole.toEufOpen T).run ((Moves.moves 0 T).run ((Whole.toRec T).run A)))) +
      (466 / 10 + 10005 / 10000 * M.devices) * eps Q := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have n0 : 0 ≤ (M.devices : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have e₁ {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 36) : max 0 ((f 1 n : ℝ) * (a / 2 ^ 512)) ≤ 36 / 2 ^ 256 * eps Q :=
    max_le (by positivity) ((cnt h 256 a0).2.trans (by gcongr))
  have e₃ {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 36) : max 0 ((f 1 n : ℝ) * (a / 2 ^ 256)) ≤ 36 / 2 ^ 0 * eps Q :=
    max_le (by positivity) ((cnt h 0 a0).2.trans (by gcongr))
  have s := seeds_le (G := G) S hn hN h
  have p := (pair S h).2
  have u0 : 0 ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Whole.toEufOpen T).run ((Moves.moves 0 T).run ((Whole.toRec T).run A)))) :=
    sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have e := e₃ (a := 36) (by norm_num) le_rfl
  simp only [Whole.heading, L.hideX, L.hideE, L.collide, L.search]
  refine (add_le_add (e₁ (by norm_num) (by norm_num)) (Closed.flat (y := ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Whole.toEufOpen T).run
    ((Moves.moves 0 T).run ((Whole.toRec T).run A)))) + (4655 / 100 + 10005 / 10000 * M.devices) * eps Q) ?_
    (by linarith only [u0, ε, n0]))).trans (by linarith only [ε])
  linarith only [s, p, e, ε]
end Rime.Estimates.Repair.Closed
