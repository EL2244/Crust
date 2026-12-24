import Gyre.Records.Quantum.Proof.Defs
import Gyre.Keyed.Quantum.Proof.Top
import Gyre.Keyed.Quantum.Proof.Pass
import Gyre.Late.Proof.Sum
/-! # The steps joined, for any good suite -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Quantum
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Keyed.Typed.Lifted (fewer calls_fewer law_closed)
variable {p : Setup} {π : Primitives}

theorem rooted_mono (p : Setup) (π : Primitives) (a : ℕ) {e₁ x e₂ e₃ b b' : ℝ} (hx : 0 ≤ x) (h : b ≤ b') :
    rooted p π a e₁ x e₂ e₃ b ≤ rooted p π a e₁ x e₂ e₃ b' := by
  unfold rooted; gcongr
theorem down_any [Inhabited π.kem.EK] (h₀ : Splits) (h₁ : Conceals) (h₂ : Scrubs) (h₃ : Redraws) (h₄ : Follows) {Γ : Suite} (G : Γ.Good) (enc mat H E)
    (𝒜 : Adversary p π) (NG N a : ℕ) {e₁ x e₂ e₃ b : ℝ} (fair : Fair p π enc) (z₁ : 0 ≤ e₁) (zx : 0 ≤ x) (z₂ : 0 ≤ e₂) (m : Meets 𝒜 a e₁ x e₂ e₃)
    (hb : Env.closed.Pr (seeds π >>= fun z => Late.game (format mat z.public) Γ H E NG N (simulator z enc mat Γ H E 𝒜)) ≤ b + e₃) :
    chance p.C True (Givers.client enc mat Γ H E NG N 𝒜) ≤ rooted p π a e₁ x e₂ e₃ b := by
  have c := fun k => (m k).1
  have a₀ := h₀ p π enc mat Γ G H E 𝒜 NG N a fair c e₁ z₁ fun k => (m k).2.1
  have a₁ := games.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 _ _ _ _ ENNReal.toReal_nonneg
    (h₁ p π enc mat Γ G H E 𝒜 NG N a fair c x e₂ zx z₂ fun k => (m k).2.2.1)
  have a₂ := h₂ p π enc mat Γ G H E 𝒜 NG N a fair c
  have a₃ := h₃ p π enc mat Γ G H E 𝒜 NG N a fair c
  have a₄ := h₄ p π enc mat Γ G H E 𝒜 NG N a fair c
  dsimp only at a₂ a₃ a₄
  have l := add_le_add_left (a₂.trans (add_le_add_left (a₃.trans (a₄.trans hb)) _)) e₂
  have := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) zx) (add_le_add_left (Real.sqrt_le_sqrt l) x) 2
  unfold rooted; change wins 0 enc mat Γ H E NG N 𝒜 ≤ _ at a₁; linarith
/-- A bound for each value of a first draw gives a bound by forgers that make the draw. -/
theorem over_draw {Z Sh : Type} (H E) (hst : Gyre.Late.Attempts Sh) (c : Prog Empty Nil Z) (G : Z → Prog Empty Nil Prop) (NG : ℕ)
    (B : ℕ → Z → Gyre.Late.Forger Sh) (Pr : Gyre.Late.Forger Sh → ℝ) (h₀ : ∀ B, 0 ≤ Pr B)
    (hPr : ∀ B, ENNReal.ofReal (Pr B) = Gyre.Late.worth H E hst B) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ z, Env.closed.Pr (G z) ≤ ∑ g ∈ range NG, Pr (B g z) + e) :
    Env.closed.Pr (c >>= G) ≤ ∑ g ∈ range NG, Pr (fun pk => closed c >>= fun z => B g z pk) + e := by
  have one (g) : Gyre.Late.worth H E hst (fun pk => closed c >>= fun z => B g z pk) =
      mean (Env.closed.law c) fun z => Gyre.Late.worth H E hst (B g z) := by
    simp only [Gyre.Late.worth, mean_lawWith_seq, law_closed, Common.mean_map]
    rw [mean_comm (Env.closed.law c)]
    exact mean_congr _ fun _ _ => mean_comm ..
  have law : Env.closed.law (c >>= G) True = mean (Env.closed.law c) fun z => Env.closed.law (G z) True := by
    simp only [← mean_ind_true, Env.mean_law, Env.closed, Env.fixed, Common.mean_pure, mean_lawWith_seq]
  have sum {f : ℕ → Gyre.Late.Forger Sh} : ENNReal.ofReal (∑ g ∈ range NG, Pr (f g) + e) = ∑ g ∈ range NG, Gyre.Late.worth H E hst (f g) + .ofReal e := by
    rw [ENNReal.ofReal_add (sum_nonneg fun g _ => h₀ _) he, ENNReal.ofReal_sum_of_nonneg fun g _ => h₀ _]; simp only [hPr]
  refine Env.pr_le_ofReal _ (add_nonneg (sum_nonneg fun g _ => h₀ _) he) ?_
  rw [law, sum]
  simp only [one]
  rw [← mean_sum, ← mean_add_const]
  exact mean_mono _ fun z _ => by rw [← Env.ofReal_pr, ← sum]; exact ENNReal.ofReal_le_ofReal (h z)
theorem share_nonneg (p : Setup) : 0 ≤ Late.share p := by unfold Late.share; positivity
/-- The shadow of a quantum adversary meets the three rules. -/
theorem meets_shadow (A : Quantum.Attacker (Public p.N π) (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)) {a q d k : ℕ}
    (caps : A.Caps Sum.isLeft 1 q d k) (ha : ∀ key, Law.Calls Sum.isRight (A.shadow key) a) :
    Meets A.shadow a (collisions p q d k a) (2 * √(d * q / 2 ^ 256)) (k / 2 ^ 256) (chains p π q d k a) := fun key => by
  let B : Quantum.Attacker Unit _ _ _ := ⟨A.S, A.start, fun _ => A.tree key⟩
  have cB : B.Caps Sum.isLeft 1 q d k := ⟨caps.1, fun _ => caps.2 key⟩
  refine ⟨ha key, ?_, ?_, ?_⟩
  · have := allClaims.2.2.2.2.2.2.2.2.1 _ _ _ B _ 1 q d k cB 2 (2 * busy p * a) (1 / 2 ^ 512) (by positivity)
    unfold collisions; norm_num at this ⊢; exact this
  · have := allClaims.2.2.1.1 _ _ _ B _ 1 q d k cB 1 0 (1 / 2 ^ 256)
    simp only [div_eq_mul_inv, one_mul, Nat.cast_one, Nat.cast_zero, zero_add] at this ⊢; exact this
  · have := allClaims.2.2.2.2.2.2.2.2.2.1 _ _ _ B Sum.isLeft hashes q d k (sizes p π) (chained p π * a) (parted p * a) (Late.share p)
      ⟨caps.1, fun _ => fewer ((caps.2 key).mono (fun f u => ⟨⟨1, u⟩, calls_fewer u le_rfl⟩) le_rfl le_rfl le_rfl)
        (fun x u => (Bool.and_eq_true_iff.1 u).1) le_rfl⟩ (share_nonneg p) fun _ _ => le_rfl
    unfold chains; push_cast at this; exact this
end Gyre.Records.Typed.Lifted
