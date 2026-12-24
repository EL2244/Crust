import Quantum.Proof.RationalOps
import Common.OracleGames.Proof.Alike
import Common.OracleGames.Proof.CountLaw
import Common.OracleGames.Proof.DenseTop
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Programs with coins that play draws, outcomes and routines

A law on finitely many outcomes with rational chances is the image of a uniform coin, and a routine with no draw is a
program with no coin. -/
noncomputable section
namespace Quantum.Rat
open Classical Matrix Finset Common
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {S : Regs}

theorem pmf_eq_of_le {p q : PMF β} (h : ∀ b, p b ≤ q b) : p = q := by
  ext b
  by_contra hb
  have := ENNReal.tsum_lt_tsum (f := p) (g := q) (i := b) (by rw [p.tsum_coe]; exact ENNReal.one_ne_top) h
    (lt_of_le_of_ne (h b) hb)
  rw [p.tsum_coe, q.tsum_coe] at this
  exact lt_irrefl _ this
theorem exists_exact [Fintype β] (p : PMF β) (w : β → ℝ) (hw : ∀ b, w b ∈ rats) (h0 : ∀ b, 0 ≤ w b)
    (h : ∀ b, p b = .ofReal (w b)) : ∃ (N : ℕ) (φ : Fin (N + 1) → β), p = (unif (Fin (N + 1))).map φ := by
  choose r hr using hw
  obtain ⟨N, hN⟩ : ∃ N, ∏ b, (r b).den = N + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (prod_pos fun b _ => (r b).den_pos)).symm⟩
  have whole (b : β) : ∃ a : ℕ, (a : ℝ) = w b * (N + 1 : ℕ) := by
    obtain ⟨c, hc⟩ : (r b).den ∣ N + 1 := hN ▸ dvd_prod_of_mem _ (mem_univ b)
    have e : w b = (r b : ℝ) := (hr b).symm
    have n0 : 0 ≤ (r b).num := Rat.num_nonneg.2 (by have := h0 b; rw [e] at this; exact_mod_cast this)
    refine ⟨(r b).num.toNat * c, ?_⟩
    have : (((r b).num.toNat : ℕ) : ℝ) = ((r b).num : ℝ) := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg n0)
    rw [hc, e, Nat.cast_mul, Nat.cast_mul, this, ← mul_assoc]
    congr 1
    exact_mod_cast (Rat.mul_den_eq_num (r b)).symm
  choose a ha using whole
  have pos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have one : ∑ b, w b = 1 := by
    have := p.tsum_coe
    rw [tsum_fintype, sum_congr rfl fun b _ => h b, ← ENNReal.ofReal_sum_of_nonneg fun b _ => h0 b] at this
    exact ENNReal.ofReal_eq_one.1 this
  have sum : ∑ b, a b ≤ N + 1 := by
    have : ((∑ b, a b : ℕ) : ℝ) = (N + 1 : ℕ) := by
      rw [Nat.cast_sum, sum_congr rfl fun b _ => ha b, ← sum_mul, one, one_mul]
    exact (Nat.cast_injective this).le
  obtain ⟨b0, -⟩ := p.support_nonempty
  obtain ⟨φ, hφ⟩ := Approx.exists_map univ b0 a N sum
  refine ⟨N, φ, pmf_eq_of_le fun b => le_trans (le_of_eq ?_) (hφ b (mem_univ b))⟩
  have : w b = (a b : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹ := by rw [ha, mul_assoc, mul_inv_cancel₀ pos.ne', mul_one]
  rw [h, this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos pos, ENNReal.ofReal_natCast]
/-- Born's law is the image of a coin where all masses are rational. -/
theorem born_exact {m : ℕ} (op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ) (ψ : S.Basis → ℂ) (h : ∀ o, mass (op o *ᵥ ψ) ∈ rats)
    (hψ : mass ψ ∈ rats) : ∃ (N : ℕ) (φ : Fin (N + 1) → Fin (m + 1)), born op ψ = (unif (Fin (N + 1))).map φ := by
  unfold born
  dsimp only
  split_ifs with e
  · exact exists_exact _ (fun o => mass (op o *ᵥ ψ) / mass ψ) (fun o => div_mem (h o) hψ)
      (fun o => div_nonneg (mass_nonneg _) (mass_nonneg _)) fun o => rfl
  · exact ⟨0, fun _ => 0, (PMF.map_const _ _).symm⟩
/-- Some program with coins plays p. -/
def Played (p : Prog Q R α) : Prop := ∃ c : Common.Coin.Prog Q R α, Alike (ofCoins c) p
theorem Played.ret (a : α) : Played (.ret a : Prog Q R α) := ⟨.ret a, .ret a⟩
theorem Played.ask (x : Q) {k : R x → Prog Q R α} (h : ∀ r, Played (k r)) : Played (.ask x k) := by
  choose c hc using h
  exact ⟨.ask x c, .ask x hc⟩
theorem Played.draw {N : ℕ} (φ : Fin (N + 1) → β) {k : β → Prog Q R α} (h : ∀ i, Played (k (φ i))) :
    Played (.draw ((unif (Fin (N + 1))).map φ) k) := by
  choose c hc using h
  exact ⟨.coin N c, .map _ φ fun i _ => hc i⟩
theorem Played.bind {p : Prog Q R β} (hp : NoDraw p) {k : β → Prog Q R α} (h : ∀ b, Played (k b)) : Played (p.bind k) := by
  induction p with
  | ret b => exact h b
  | draw q f ih => exact hp.elim
  | ask x f ih => exact .ask x fun r => ih r (hp r)
theorem noDraw_bind {p : Prog Q R β} (hp : NoDraw p) {k : β → Prog Q R α} (h : ∀ b, NoDraw (k b)) : NoDraw (p.bind k) := by
  induction p with
  | ret b => exact h b
  | draw q f ih => exact hp.elim
  | ask x f ih => exact fun r => ih r (hp r)
theorem noDraw_each (n : ℕ) (f : Fin n → Prog Q R β) (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (h 0) fun a => noDraw_bind (ih _ fun i => h i.succ) fun v => trivial
theorem noDraw_every {f : S.X → Prog Q R S.V} (h : ∀ x, NoDraw (f x)) : NoDraw (every f) :=
  noDraw_bind (noDraw_each _ _ fun _ => h _) fun _ => trivial
end Quantum.Rat
