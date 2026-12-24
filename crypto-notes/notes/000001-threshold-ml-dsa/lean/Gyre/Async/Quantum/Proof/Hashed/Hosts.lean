import Gyre.Async.Quantum.Proof.Rule.Hosts
import Gyre.Async.Quantum.Statement.Hashed
import Common.OracleGames.Proof.HashChainTop
open Common
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ahead Common.Ahead Classical
variable {L : Type} [Field L] [Algebra Fq L]

omit [Field L] [Algebra Fq L] in
theorem oracle_stem (x : Call (V L)) : oracle (stem x) = oracle x := by
  cases x <;> rfl
theorem rule_of {p : Game.Setup L} {𝒜 : Adv L} {a : ℕ} {x e g : ℝ} (h : Resists p 𝒜 a x e g) (u : Public) :
    RuleCOn stem oracle (𝒜 u) (1 / 2 ^ 256) x e :=
  coinedOn.2 (bridgedOn oracle_stem (by positivity) (h.2.2.2 u).1)
theorem hosts : Hosts L := fun p u H h h' τ τ' ς π => by
  refine ⟨fun x σ hx => ?_, fun x m hx => ?_, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩,
    fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  · cases x
    case act => cases hx
    all_goals rfl
  · cases x
    case act => cases hx
    case fips y => exact ⟨Coin.call (Ask.hash y), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    all_goals exact ⟨.ret _, trivial, rfl⟩

omit [Algebra Fq L] in
theorem hide_of_bounded (𝒜 : Adv L) (q a : ℕ) (h : Bounded 𝒜 q a) (u : Public) :
    Hide.ResistsOn stem (Hide.player oracle (𝒜 u)) (1 / 2 ^ 256) 0 (q / 2 ^ 256) := fun _ _ C out ok _ hid =>
  chains.1 _ _ _ (by
    have := (abs_le.1 (Hide.countedHidden _ _ _ _ _ _ _ C (Hide.player oracle (𝒜 u)) out q _ ok hid
      (Rule.calls_player oracle _ (fun _ => rfl) (fun _ => rfl) q (h u).1))).2
    have e : (q : ℝ) * (1 / 2 ^ 256) = q / 2 ^ 256 := by ring
    linarith)
set_option exponentiation.threshold 1024 in
theorem classical : Classical L := fun p 𝒜 q qh a h hh => by
  have hε : (0 : ℝ) ≤ 28 * p.eps / (6 * Common.q ^ 16) := by positivity
  refine ⟨le_rfl, by positivity, by positivity, fun u => ⟨hide_of_bounded 𝒜 q a h u, ?_⟩⟩
  have hc : (fun x : Call (V L) => oracle x && x matches .hash _) = (· matches .hash _) := by
    funext x
    cases x <;> rfl
  have key := HashChain.counted.2 _ _ _ oracle (· matches .hash _) (ofCoins (𝒜 u)) (sizes p) qh (2 ^ 16 * a) (31 * a) _
    (by rw [hc]; exact calls_coins _ (𝒜 u) qh (hh u)) (by simp only [sizes]; positivity) hε fun r _ => by
      simp only [sizes]
      split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (by positivity)
  convert key using 1
  · simp only [sizes]
    push_cast
    ring
end Gyre.Async.Hashed
