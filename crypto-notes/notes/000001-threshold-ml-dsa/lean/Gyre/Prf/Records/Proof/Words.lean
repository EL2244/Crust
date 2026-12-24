import Gyre.Prf.Records.Statement
import Gyre.Prf.Records.Proof.Ideal
import Gyre.Prf.Records.Proof.Code
/-! # The bound at the named family -/
noncomputable section
namespace Gyre.Prf.Records
open Common Classical Finset Quantum Gyre.Records Gyre.Records.Typed.Lifted
open Gyre.Engine (Setup)
open Gyre.Keyed.Typed.Lifted (played)
open Gyre.Party.Bridge (suiteOf)
open Gyre.Prf.Words (Writes write Apart Parts advantage counter any close_column)
open Gyre.Prf.Words.Main (near_prf)
open Gyre.Band.Records.Lifted (bandLayer)
open scoped BigOperators

theorem coded : Coded := fun p π _ _ _ a b c => by
  haveI := Parts.mk a; haveI := Parts.mk b; haveI := Parts.mk c
  exact ⟨Parts.apart.injective, Parts.apart.injective⟩
theorem shares : Share := fun p a q h hN ha hq hh => by
  have hb : busy p ≤ 2 ^ 45 := (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right hN 2) 2)).trans (by norm_num)
  have hs : spent p ≤ 2 ^ 50 := by unfold spent; omega
  have h₁ := Nat.mul_le_mul hs (Nat.add_le_add_right ha 2)
  have h₂ := Nat.mul_le_mul hb (Nat.add_le_add_right ha 2)
  exact ⟨Words.Main.share.2 _ _ _ (by unfold outerCalls; omega), Words.Main.share.2 _ _ _ (by unfold innerCalls; omega)⟩
section
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK]
  (c₁ : Apart π.kem.EK) (c₂ : Apart π.kem.CT) (c₃ : Apart π.sig.PK) {enc mat H E} {w : Bool} {A : Rival p π} {NG N a q d h : ℕ}
include c₁ c₂ c₃
theorem near_served (ideal) (u : (teller A (parties enc mat H E w NG N) (serviceCode p π ideal) (outerCalls p a h)).Caps (ownCalls _ _) 1 q d (outerCalls p a h)) :
    (served enc mat H E w A NG N a h ideal).Caps (ownCalls _ _) 1 q d (outerCalls p a h) ∧
    |told Env.closed A (parties enc mat H E w NG N) (forParties p π) (serviceCode p π ideal) (outerCalls p a h) -
      advantage counter (served enc mat H E w A NG N a h ideal)| ≤ Words.share 1 q (outerCalls p a h) :=
  near_prf A (parties enc mat H E w NG N) (serviceCode p π ideal) counter (m := typed) finite_typed (coded p π c₁ c₂ c₃).1 close_typed u
theorem near_keying (hT : p.T < 2 ^ 25) (u : Gaining enc mat H E w A N q d (innerCalls p a h)) :
    (∀ g, (keying enc mat H E w A N a h g).Caps (ownCalls _ _) 5 q d (innerCalls p a h)) ∧
    ∑ g ∈ range NG, gain enc mat H E w A (forForgers p π) N (innerCalls p a h) g ≤ keyGains enc mat H E w A NG N a q h := by
  have i := (coded p π c₁ c₂ c₃).2
  have one {x y s : ℝ} (v : |x - y| ≤ s) : x ≤ y + s := by linarith [abs_le.1 v]
  cases w
  · have t (g) := near_prf A (onlineLayer enc mat H E g N) (onlineCode H E) counter (m := wide) finite_wide i (by
      rintro (((x | x | a) | x) | c); exacts [close_typed x, close_typed x, any (close_keys hT) le_rfl, close_late x, close_column]) (u g)
    exact ⟨fun g => (t g).1, sum_le_sum fun g _ => one (t g).2⟩
  · have t (g) := near_prf A (bandLayer enc mat H E g N) (bandCode H E) counter (m := wide) finite_wide i (by
      rintro (((x | x | a) | x) | c); exacts [close_typed x, close_typed x, any (close_keys hT) le_rfl, close_late x, close_column]) (u g)
    exact ⟨fun g => (t g).1, sum_le_sum fun g _ => one (t g).2⟩
end
theorem onTypes : OnTypes := by
  intro w full p π _ _ _ _ _ enc mat H E A NG N L a q d h r pre R c₁ c₂ c₃ fair hT hL caps ha cl term
  obtain ⟨b, o₁, i₁, o₂, i₂⟩ := onFamilies w full p π enc mat H E A (forForgers p π) (forParties p π) NG N L a q d h r pre R fair hL caps ha
  have s (ideal) := near_served c₁ c₂ c₃ ideal (o₁ ideal)
  obtain ⟨k₁, k₂⟩ := near_keying (NG := NG) c₁ c₂ c₃ hT i₁
  refine ⟨b.trans (add_le_add ?_ (rooted_mono p π a (by positivity) (add_le_add_right k₂ _))), ⟨fun i => (s i).1, k₁⟩, o₂, i₂⟩
  have two {x y y' z z' s : ℝ} (u : |y - y'| ≤ s) (v : |z - z'| ≤ s) : x + (y - z) ≤ x + (y' - z') + 2 * s := by linarith [abs_le.1 u, abs_le.1 v]
  exact two (s False).2 (s True).2
theorem total : Total := by
  intro w full p π _ _ _ _ _ enc mat H E A NG N L a q d h r pre R s c e m t μ l c₁ c₂ c₃ cn he hL caps ha cl F s₀ c₀ e₀ m₀ μ₀ l₀ hs hc he' hm ts tk hμ hl
  obtain ⟨-, pr⟩ := Typed.Lifted.Main.priced p π q d h a cn
  obtain ⟨hN, hT, -, hr, -, hs', hk, -, -, hq, -, hh, hv⟩ := cn
  obtain ⟨s₁, s₂⟩ := shares p a q h (by omega) (by omega) hq hh
  have u := (onTypes w full p π enc mat H E A NG N L a q d h r pre R c₁ c₂ c₃ ⟨by omega, by omega, by omega, he⟩ (by omega) hL caps ha).1
  have ht : 0 ≤ t := (abs_nonneg _).trans (ts True)
  have l₁ : ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (played A cl (forgerLayer i) 0) ≤ 2 ^ 10 * s := (sum_le_card_nsmul _ _ _ fun i _ => hs i).trans (by
    rw [nsmul_eq_mul]; gcongr; exact_mod_cast (card_le_univ _).trans (by simpa using hN))
  have hk' : (π.slots : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hk
  have l₂ : ∑ y : Tag π.seats × Slot π, π.kem.cca Env.closed (played A cl (distinguisherLayer y.1 y.2) 0) ≤ 50 * 2 ^ 30 * c :=
    (sum_le_card_nsmul _ _ _ fun y _ => hc y.1 y.2).trans (by
      rw [nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hs']; push_cast; gcongr)
  have l₃ : (2 * π.seats * π.slots : ℝ) * π.failure ≤ 50 * 2 ^ 30 * π.failure := by
    have : 0 ≤ π.failure := Env.pr_nonneg _ _
    rw [hs']; gcongr; push_cast; linarith
  have g : keyGains enc mat H E w A NG N a q h ≤ NG * (t + 1 / 2 ^ 340) :=
    (sum_le_sum fun g _ => add_le_add (tk g) s₂).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
  have kb : keyTerms enc mat H E w A F NG N L full pre R r ≤ NG * (e + N * m) + NG * (μ + N / 2 ^ 299) + NG * l :=
    add_le_add (add_le_add ((sum_le_card_nsmul (range NG) _ (e + N * m) fun g _ => add_le_add (he' g)
      ((sum_le_card_nsmul (range N) _ m fun τ _ => hm g τ).trans_eq (by rw [card_range, nsmul_eq_mul]))).trans_eq (by rw [card_range, nsmul_eq_mul]))
      (mul_le_mul_of_nonneg_left (add_le_add_left hμ _) (Nat.cast_nonneg _))) (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  have v := (rooted_mono p π a (by positivity) (add_le_add kb g)).trans (pr _ (by positivity))
  have a₁ := abs_le.1 (ts False); have a₂ := abs_le.1 (ts True)
  refine u.trans ((add_le_add (add_le_add_left (add_le_add_left (add_le_add (add_le_add l₁ l₂) l₃) _) _) v).trans ?_)
  generalize (1 : ℝ) / 2 ^ 340 = ε at *
  generalize (N : ℝ) / 2 ^ 299 = δ
  linarith
end Gyre.Prf.Records
