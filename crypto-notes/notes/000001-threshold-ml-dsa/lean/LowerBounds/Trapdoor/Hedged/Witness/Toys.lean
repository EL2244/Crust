import LowerBounds.Trapdoor.Hedged.Main
/-! # The terms of the claims are needed

A toy signer returns a random bit as its signature, and its nonce is that bit. `Repeat` asks twice and wins if the two
answers agree. Under a hedged signer with a single value of `rnd` it always wins, beside the signer on uniform nonces half
the time, and the written distinguisher has no advantage: the term `q² / |rnd|` cannot be dropped. `Reads` reads the seed
and wins if the answer is the seed. With `F` that ignores `rnd`, the game gains one half over uniform nonces when it knows
the seed, and nothing when it does not: the claim with a secret seed says nothing once the game reads it. -/
noncomputable section
namespace LowerBounds.Trapdoor.Hedged.Witness
open Classical Function Common
open scoped ENNReal

/-- A signer whose signature is one uniform bit. -/
abbrev coin : Scheme := ⟨Unit, Unit, Bool, .ret ((), ()), fun _ _ => .draw (unif Bool) fun b => .ret (some b), fun _ _ _ => .ret True⟩
/-- Its nonce is its signature. -/
def bit : Nonced coin Bool Unit := ⟨fun _ _ => (), fun _ _ y => some y⟩
theorem bit_exact : bit.Exact := fun _ _ => by
  rw [distr_draw]; simp only [distr_ret]; rfl
theorem half : ex (unif Bool) (fun b => ind (b = true)) = 2⁻¹ := by
  rw [ex_bool]; simp [ind]
theorem toReal_half : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by simp
theorem pure_true (p : Prop) : (PMF.pure p) True = ind p := by
  by_cases h : p <;> simp [ind, PMF.pure_apply, h]
theorem halves : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ := by
  rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

namespace Repeat
/-- Two requests for the same message. -/
abbrev G : Game coin := ⟨Unit, PMF.pure (), fun _ => (), Prop,
  fun _ => .ask (.inr []) fun a => .ask (.inr []) fun b => .ret (a = b), fun _ r => PMF.pure r.1⟩
/-- The hedged signer with one value of `rnd`, whose nonces are the seed. -/
def F : Bool → Unit × Unit → Bool := fun κ _ => κ
theorem J_eq (z : Unit) (r : Prop × Log coin) : G.J z r = ind r.1 := by
  exact pure_true r.1
theorem uniform_eq : G.uniform = 1 / 2 := by
  rw [Game.uniform_eq bit G bit_exact, ← toReal_half]
  congr 1
  simp only [ex_pure, val, uniformly, ex_map, Game.J, pure_true, bit]
  rw [ex_bool, ex_bool, ex_bool]; simp [ind, halves]
theorem hidden_eq : G.hidden bit F = 1 := by
  rw [Game.hidden_eq bit G F]
  simp only [ex_pure, val, hedging, ex_map, Game.J, pure_true, F, bit]
  simp [ind, ex_const]
theorem advantage_eq : G.advantage bit F = 0 := by
  rw [Game.real_eq bit G F, hidden_eq, Game.ideal_eq]
  simp only [ex_pure, val, lazily, Game.J, pure_true, bit, ex_bind]
  simp [ex_map, ex_const, ind, update_self, ex_pure]
/-- **Control.** Two requests and one value of `rnd`: the gap is one half, and the advantage is zero. -/
theorem repeat_needed : (∀ z, (G.play z).Calls Sum.isRight 2) ∧
    G.hidden bit F - G.uniform - G.advantage bit F = 1 / 2 ∧ (2 : ℝ) ^ 2 / Fintype.card Unit = 4 := by
  refine ⟨fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩, ?_, by norm_num⟩
  rw [hidden_eq, uniform_eq, advantage_eq]; norm_num
end Repeat

namespace Reads
/-- One request, won if the answer is the seed, which the game reads. -/
abbrev G : Game coin := ⟨Bool, unif Bool, fun _ => (), Prop, fun z => .ask (.inr []) fun a => .ret (a = some z),
  fun _ r => PMF.pure r.1⟩
/-- Nonces that are the seed, whatever `rnd` is. -/
def F : Bool → Bool × Unit → Bool := fun κ _ => κ
theorem J_eq (z : Bool) (r : Prop × Log coin) : G.J z r = ind r.1 := by
  exact pure_true r.1
theorem uniform_eq : G.uniform = 1 / 2 := by
  rw [Game.uniform_eq bit G bit_exact, ← toReal_half]
  congr 1
  simp only [val, uniformly, ex_map, Game.J, pure_true, bit]
  rw [ex_bool, ex_bool, ex_bool]; simp [ind, halves]
theorem known_eq : G.known bit F (fun z => z) = 1 := by
  rw [Game.known_eq bit G F]
  simp only [val, hedging, ex_map, Game.J, pure_true, F, bit]
  simp [ind, ex_const]
theorem hidden_eq : G.hidden bit F = 1 / 2 := by
  rw [Game.hidden_eq bit G F, ← toReal_half]
  congr 1
  simp only [val, hedging, ex_map, Game.J, pure_true, F, bit, ex_const]
  rw [ex_bool, ex_bool, ex_bool]; simp [ind, halves]
/-- **Control.** A game that reads the seed gains one half, though a game that does not gains nothing; the gain is the
advantage of the distinguisher keyed by `rnd`. -/
theorem reads_key : G.known bit F (fun z => z) - G.uniform = 1 / 2 ∧ G.hidden bit F = G.uniform ∧
    G.advantageRnd bit F (fun z => z) 0 = 1 / 2 := by
  have k := known G bit F (fun z => z) 1 bit_exact fun _ => ⟨by simp, fun _ => trivial⟩
  simp only [Finset.sum_range_one] at k
  rw [known_eq, uniform_eq, hidden_eq] at *
  exact ⟨by norm_num, rfl, by linarith⟩
end Reads

/-- **Control.** With one value of `rnd`, as for the deterministic signer, the bound of `SwapClaim` holds for any pair, exact or
not, once one request is made, so it says nothing. -/
theorem deterministic_void {Γ : Scheme} {N D K : Type} [Fintype N] [Nonempty N] [Fintype K] [Nonempty K]
    (G : Game Γ) (ν : Nonced Γ N D) (F : K → Unit × D → N) (q : ℕ) (hq : 1 ≤ q) :
    |G.hidden ν F - G.uniform - G.advantage ν F| ≤ q ^ 2 / Fintype.card Unit := by
  rw [Game.real_eq]
  have le1 : ∀ (p : PMF Prop), 0 ≤ (p True).toReal ∧ (p True).toReal ≤ 1 := fun p =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one p True)⟩
  have a : 0 ≤ G.uniform ∧ G.uniform ≤ 1 := le1 _
  have b : 0 ≤ Env.closed.Pr (aside (fun _ => unif N) (G.byKey (Rnd := Unit) ν)) ∧
      Env.closed.Pr (aside (fun _ => unif N) (G.byKey (Rnd := Unit) ν)) ≤ 1 := le1 _
  have c : (1 : ℝ) ≤ q ^ 2 / Fintype.card Unit := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    simp; nlinarith
  refine le_trans (abs_le.2 ⟨by linarith, by linarith⟩) c

end LowerBounds.Trapdoor.Hedged.Witness
