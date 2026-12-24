import Gyre.Party.Many.Quantum.Statement.Claim
import Gyre.Party.Many.Quantum.Proof.Translate
import Gyre.Party.Many.Proof.Encodes
import Gyre.Party.Quantum.Proof.Top
/-! # The claim on bytes from its layers -/
noncomputable section
namespace Gyre.Party.Many.Lifted
open Common Classical Finset Quantum
open scoped BigOperators
open Gyre.Engine (Setup)
open Gyre.Records.Typed.Givers (client)
open Gyre.Records.Typed.Lifted (busy chained parted sizes rooted Fair)
open Gyre.Keyed.Typed.Lifted (fewer calls_fewer)
open Gyre.Party.Lifted (jensen)

theorem rooted_mean {ι : Type} [Fintype ι] [Nonempty ι] (p : Setup) (π : Records.Primitives) (a : ℕ) {e₁ x e₂ e₃ : ℝ} (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (zx : 0 ≤ x) (z₂ : 0 ≤ e₂) (z₃ : 0 ≤ e₃) : (𝔼 i, rooted p π a e₁ x e₂ e₃ (b i)) ≤ rooted p π a e₁ x e₂ e₃ (𝔼 i, b i) := by
  have := jensen (fun i => b i + e₃ + (3 * p.N * a + Records.Typed.Lifted.linked π * π.slots) / 2 ^ 256 + e₂) (fun i => by have := hb i; positivity) x zx
  simp only [rooted, expect_add_distrib, Fintype.expect_const] at this ⊢
  linarith
variable (hH : Records.Typed.Lifted.Hides) (hR : Records.Typed.Lifted.ByRules) (hW : Band.Records.Lifted.ByRules)
include hH hR hW
/-- For each table the typed bound holds, and the terms of the key are not negative. -/
theorem each_table {wide} {p : Setup} {κ K H E Ends dec} {𝒜 : Adversary p} {NG N L a F G : ℕ} {e₁ x e₂ e₃ : ℝ} (pre : Premises wide p κ dec L a)
    (z₁ : 0 ≤ e₁) (zx : 0 ≤ x) (z₂ : 0 ≤ e₂) (z₃ : 0 ≤ e₃) (m : Meets κ K 𝒜 a F G e₁ x e₂ e₃) (g : Table) : let 𝒯 := translatorOn κ K wide H E Ends g 𝒜
    Records.chance p.C False (client enc (mat E) (suiteOf wide) H E NG N 𝒯) ≤
      linkTerms κ K H E wide 𝒯 NG N + rooted p (primitives p κ K) (movesOf a G) e₁ x e₂ e₃ (keyTerms κ K H E wide 𝒯 NG N L) ∧
      0 ≤ keyTerms κ K H E wide 𝒯 NG N L := by
  obtain ⟨-, hN, hr, -, -, -, hL⟩ := pre
  have fair : Fair p (primitives p κ K) enc := ⟨hN, hr, le_rfl, enc_injective⟩
  have t := passes wide p κ K H E Ends 𝒜 a F G e₁ x e₂ e₃ g m
  cases wide
  · refine ⟨hR p _ enc (mat E) H E _ NG N L _ _ _ _ _ fair hL z₁ zx z₂ z₃ t, ?_⟩
    have st := (hH p _ enc (mat E) H E _ NG N _ _ _ _ _ fair z₁ zx z₂ z₃ t).2
    refine (sum_nonneg fun k _ => Env.pr_nonneg _ _).trans ((sum_le_sum fun k (_ : k ∈ range NG) => (Online.unforgeable H E N L _ (st k) hL).1).trans_eq ?_)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; rfl
  · obtain ⟨b, st⟩ := hW p _ enc (mat E) H E _ NG N L _ _ _ _ _ fair hL z₁ zx z₂ z₃ t
    refine ⟨b, (sum_nonneg fun k _ => Env.pr_nonneg _ _).trans ((sum_le_sum fun k (_ : k ∈ range NG) => (Band.unforgeable H E N L _ (st k) hL).1).trans_eq ?_)⟩
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; rfl
theorem byRules_of (hS : Drawn.SeedsBy) : ByRules := by
  intro wide p κ K H E Ends dec 𝒜 NG N L a F G e₁ x e₂ e₃ y e pre z₁ zx z₂ z₃ zy m hid
  have s₃ := each_table hH hR hW (H := H) (E := E) (Ends := Ends) (NG := NG) (N := N) pre z₁ zx z₂ z₃ m
  obtain ⟨cd, -, -, sz, gd, ha, -⟩ := pre
  have s₁ := hS p κ K H E Ends dec wide NG N 𝒜 a y e cd.2.1 ha zy hid
  have s₂ := translatesBy wide p κ K H E Ends dec 𝒜 NG N a F G e₁ x e₂ e₃ cd sz gd z₁ m
  have m₁ := expect_le_expect (s := univ) fun g _ => (s₃ g).1
  have m₂ := rooted_mean p (primitives p κ K) (movesOf a G) (e₁ := e₁) _ (fun g => (s₃ g).2) zx z₂ z₃
  rw [expect_add_distrib] at m₁
  exact s₁.trans (add_le_add_left (Real.sqrt_le_sqrt (by linarith)) _)
omit hH hR hW
theorem masses_nonneg (K a : ℕ) (i) : 0 ≤ Drawn.masses K a i := by fin_cases i <;> simp only [Drawn.masses] <;> simp <;> positivity
/-- The shadow of a quantum adversary meets the premises on the games at these gains. -/
theorem meets_shadow {p : Setup} (κ K) (A : Circuit p) {a F G q d h : ℕ} (caps : A.Caps isHash 1 q d h) (hs : ∀ k, Sends (A.shadow k) a F G) :
    Meets κ K A.shadow a F G (collided p q d h a F G) (2 * √(d * q / 2 ^ 256)) ((own p a F + h) / 2 ^ 256) (chains p κ K q d h a F G) ∧
    Drawn.Hides K A.shadow a (fun i => 2 * √(d * q * Drawn.masses K a i)) fun i => h * Drawn.masses K a i := by
  let a' := movesOf a G; let μ := Drawn.masses K a
  have cB (k) : (⟨A.S, A.start, fun _ => A.tree k⟩ : Attacker Unit _ _ _).Caps isHash 1 q d h := ⟨caps.1, fun _ => caps.2 k⟩
  have hide (k n) (ν : ℝ) := allClaims.2.2.1.1 _ _ _ _ _ 1 q d h (cB k) 1 n ν
  simp only [Nat.cast_one, one_mul] at hide
  have zero (k i) := hide k 0 (μ i)
  simp only [Nat.cast_zero, zero_add] at zero
  refine ⟨fun k => ⟨hs k, ?_, ?_, ?_⟩, fun k => ⟨(hs k).calls, zero k 0, zero k 1, zero k 2⟩⟩
  · have := allClaims.2.2.2.2.2.2.2.2.1 _ _ _ _ _ 1 q d h (cB k) 2 (2 * busy p * a' + 2 * own p a F) (1 / 2 ^ 512) (by positivity)
    simp only [collided]; norm_num at this ⊢; exact this
  · have := hide k (own p a F) (1 / 2 ^ 256)
    simp only [div_eq_mul_inv, one_mul] at this ⊢; exact this
  · have := allClaims.2.2.2.2.2.2.2.2.2.1 _ _ _ ⟨A.S, A.start, fun _ => A.tree k⟩ isHash (fun _ => true) q d h (sizes p (primitives p κ K))
      (chained p (primitives p κ K) * a' + own p a F) (parted p * a' + own p a F) (Records.Late.share p)
      ⟨caps.1, fun _ => fewer ((caps.2 k).mono (fun f u => ⟨⟨1, u⟩, calls_fewer u le_rfl⟩) le_rfl le_rfl le_rfl)
        (fun x u => (Bool.and_eq_true_iff.1 u).1) le_rfl⟩ (by unfold Records.Late.share; positivity) fun _ _ => le_rfl
    simp only [chains]; push_cast at this; exact this
theorem againstQuantum_of (hB : ByRules) : AgainstQuantum := fun wide p κ K H E Ends dec A NG N L a F G q d h pre caps hs =>
  hB wide p κ K H E Ends dec _ NG N L a F G _ _ _ _ _ _ pre (by unfold collided collisionBound; positivity) (by positivity) (by positivity)
    (by unfold chains chainBound; positivity) (fun i => ⟨by positivity, mul_nonneg (Nat.cast_nonneg _) (masses_nonneg K a i)⟩)
    (meets_shadow κ K A caps hs).1 (meets_shadow κ K A caps hs).2
end Gyre.Party.Many.Lifted
