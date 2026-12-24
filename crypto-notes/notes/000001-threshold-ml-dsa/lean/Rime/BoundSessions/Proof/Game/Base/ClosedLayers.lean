import Rime.BoundSessions.Proof.Bound.Statement.Small
import Rime.BoundSessions.Proof.Game.Base.Spec
import Rime.Proof.Closed.Layers
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls hops width)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model.Closed
export Rime.Model.Closed (Lin Size cnt eps flat mul_le pair pair' sq_le)
end Rime.BoundSessions.Model.Closed
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.BoundSessions.Model.Closed
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen

variable {v : Gains} {f : ℕ → ℕ → ℕ} {Q : ℕ}

section Key
variable {G : Setting} {T : Signer G} {c : Win} {C' : PieceSet G} {ld : Party G} {A : Attacker T}
theorem run_le (S : Size Q) (L : Lin v f) (hn : G.n ≤ 5) (hC : #G.W.C + 1 ≤ 5) (hi : G.W.qRun ≤ 2 ^ 64) {M n r : ℕ}
    (hM : 2 ^ 17 * M ≤ Q) (h₁ : f 1 n ≤ Q) (h₂ : f (width G) n ≤ Q) {x X : ℝ} (hx : x ≤ X) (X0 : 0 ≤ X) :
    solvers.run T c C' ld A v M n r x ≤ X +
      ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A))) +
      ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) + (1001 / 1000 * G.W.qRun + 8) * eps Q := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have i0 : 0 ≤ (G.W.qRun : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have a₁ := sq_le S hi
  have a₂ := mul_le (a := G.W.qRun) hM
  have e₁ : (f 1 n : ℝ) * (G.W.qRun / 2 ^ 512) ≤ G.W.qRun / 2 ^ 256 * eps Q := (cnt h₁ 256 (Nat.cast_nonneg _)).2
  have e₂ : (f 1 n : ℝ) * (G.n / 2 ^ 256) ≤ G.n / 2 ^ 0 * eps Q := (cnt h₁ 0 (Nat.cast_nonneg _)).2
  have e₃ : (f 1 n : ℝ) * ((G.n ^ 2 : ℕ) / 2 ^ 512) ≤ (G.n ^ 2 : ℕ) / 2 ^ 256 * eps Q := (cnt h₁ 256 (Nat.cast_nonneg _)).2
  have e₄ : (f 1 n : ℝ) * (G.W.qRun / 2 ^ 256) ≤ G.W.qRun / 2 ^ 0 * eps Q := (cnt h₁ 0 (Nat.cast_nonneg _)).2
  have e₅ : (f 1 n : ℝ) * ((1 : ℕ) / 2 ^ 384) ≤ (1 : ℕ) / 2 ^ 128 * eps Q := (cnt h₁ 128 (Nat.cast_nonneg _)).2
  have n2 : G.n ^ 2 ≤ 25 := Nat.pow_le_pow_left hn 2
  have b₂ : (G.n : ℝ) * eps Q ≤ 5 * eps Q := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ε
  have b₃ : ((G.n ^ 2 : ℕ) : ℝ) * eps Q ≤ 25 * eps Q := mul_le_mul_of_nonneg_right (by exact_mod_cast n2) ε
  have d₂ : ((G.n ^ 2 + G.n + 1 : ℕ) : ℝ) ^ 2 ≤ 31 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega)) 2
  have d₃ : ((G.n ^ 2 : ℕ) : ℝ) ^ 2 ≤ 25 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast n2) 2
  have g : (#G.W.C + 1 : ℝ) * ((f (width G) n : ℝ) * (f (width G) n - 1) / 2 / ((2 ^ 512 : ℕ) : ℝ)) ≤ 5 * (eps Q / 2) :=
    mul_le_mul (by exact_mod_cast hC) (pair' S h₂).2 (pair' S h₂).1 (by norm_num)
  have k0 : 0 ≤ ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A))) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have p0 : 0 ≤ ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) :=
    sum_nonneg fun _ _ => abs_nonneg _
  have o : ((G.W.qRun * M + 1 : ℕ) : ℝ) = ((G.W.qRun * M : ℕ) : ℝ) + 1 := Nat.cast_succ _
  have one : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  simp only [Solvers.run, solvers, hops, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, L.hideX, L.hideE, L.factor, add_zero]
  refine le_trans (le_of_eq (by rw [add_zero])) (flat ?_ (by linarith only [X0, k0, p0, i0, ε]))
  rw [o]; rw [one] at e₅ ⊢
  linarith only [hx, a₁, a₂, e₁, e₂, e₃, e₄, e₅, b₂, b₃, d₂, d₃, g, ε0, i0]
theorem terms_le (S : Size Q) (L : Lin v f) (hn : G.n ≤ 5) (hi : G.W.qRun ≤ 2 ^ 64) {w N : ℕ} (hM : 2 ^ 17 * calls G w N ≤ Q)
    (h₁ : f 1 (calls G w N) ≤ Q) (h₂ : f 1 (calls G w (calls G w N) + 1 * calls G w N) ≤ Q) {x Y : ℕ → ℝ} (Y0 : ∀ r, 0 ≤ Y r)
    (hY : ∀ r, solvers.run T c C' ld A (v.under id (calls G w N)) (calls G w N) (calls G w (calls G w N)) r (x r) ≤ Y r) :
    solvers.terms T c C' ld w A v N x ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) +
      ∑ r ∈ range G.W.qG, Y r + (57 / 10 + G.W.qRun / 2 ^ 15) * eps Q := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have i0 : 0 ≤ (G.W.qRun : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have a₁ := sq_le S hi
  have a₂ := mul_le (a := G.W.qRun) hM
  have e₁ : (f 1 (calls G w (calls G w N) + 1 * calls G w N) : ℝ) * (G.W.qRun / 2 ^ 512) ≤ G.W.qRun / 2 ^ 256 * eps Q :=
    (cnt h₂ 256 (Nat.cast_nonneg _)).2
  have e₂ : (f 1 (calls G w N) : ℝ) * (G.n / 2 ^ 256) ≤ G.n / 2 ^ 0 * eps Q := (cnt h₁ 0 (Nat.cast_nonneg _)).2
  have b₂ : (G.n : ℝ) * eps Q ≤ 5 * eps Q := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ε
  have d : (G.n : ℝ) ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) 2
  have s := sum_le_sum (s := range G.W.qG) fun r _ => hY r
  have s0 : 0 ≤ ∑ r ∈ range G.W.qG, Y r := sum_nonneg fun r _ => Y0 r
  have u0 : 0 ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have t := flat (x := ((G.W.qRun * calls G w N : ℕ) : ℝ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 +
    (f 1 (calls G w (calls G w N) + 1 * calls G w N) : ℝ) * (G.W.qRun / 2 ^ 512) + G.W.qRun ^ 2 / (2 * 2 ^ 512))
    (y := G.W.qRun / 2 ^ 15 * eps Q) (by linarith only [a₁, a₂, e₁, i0]) (by linarith only [i0])
  have p := (pair S h₁).2
  simp only [Solvers.terms, (L.under _ _).hideX, (L.under _ _).hideE, L.hideX, L.hideE, L.collide, id]
  refine flat ?_ (by linarith only [u0, s0, i0, ε])
  simp only [solvers] at s ⊢
  linarith only [s, t, p, e₂, b₂, d, ε0]
theorem heading_le (S : Size Q) (L : Lin v f) (hn : G.n ≤ 5) {n : ℕ} (h : f 1 n ≤ Q) :
    Whole.heading A v n ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run A))) + 777 / 10 * eps Q := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have e₁ {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 72) : max 0 ((f 1 n : ℝ) * (a / 2 ^ 512)) ≤ 72 / 2 ^ 256 * eps Q :=
    max_le (by positivity) ((cnt h 256 a0).2.trans (by gcongr))
  have e₃ {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 72) : max 0 ((f 1 n : ℝ) * (a / 2 ^ 256)) ≤ 72 / 2 ^ 0 * eps Q :=
    max_le (by positivity) ((cnt h 0 a0).2.trans (by gcongr))
  have e₂ : (f 1 n : ℝ) * (G.n / 2 ^ 256) ≤ G.n / 2 ^ 0 * eps Q := (cnt h 0 (Nat.cast_nonneg _)).2
  have b₂ : (G.n : ℝ) * eps Q ≤ 5 * eps Q := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ε
  have d : (G.n : ℝ) ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) 2
  have p := (pair S h).2
  have u0 : 0 ≤ ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run A))) :=
    sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  simp only [Whole.heading, L.hideX, L.hideE, L.collide, L.search]
  refine (add_le_add (e₁ (by norm_num) (by norm_num)) (flat (y := ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run A))) +
    776 / 10 * eps Q) ?_ (by linarith only [u0, ε]))).trans (by linarith only [ε])
  refine (add_le_add (add_le_add (add_le_add (add_le_add le_rfl (e₃ (by norm_num) (by norm_num))) le_rfl) e₂) le_rfl).trans ?_
  linarith only [b₂, d, p, ε0]
end Key
end Rime.BoundSessions.Model.Closed
