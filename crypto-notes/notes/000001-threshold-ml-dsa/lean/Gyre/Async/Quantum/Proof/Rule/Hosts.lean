import Gyre.Async.Quantum.Proof.Rule.CoinTop
import Gyre.Async.Quantum.Proof.Rule.Plan
import Common.OracleGames.Proof.Chains
import Common.OracleGames.Proof.HidePlainTop
import Common.OracleGames.Proof.HideTop
open Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Digests Gyre.Async.Ahead Common.Ahead Classical
variable {L : Type} [Field L] [Algebra Fq L]

theorem relay_pointwise (p : Game.Setup L) : Pointwise oracle oracle 1 (relay p) := fun x xs hx => by
  have one (y : Call₂ (V L)) (hy : oracle y) : Common.Plain oracle (Coin.call y : Coin.Prog _ Call₂.Reply _) 1 :=
    ⟨hy, one_pos, fun _ => trivial⟩
  rcases x with (y | ⟨s, b, i, l, h, y⟩ | y | a) | y | ⟨y, v⟩
  · exact ⟨_, one (.old (.hash (onPlace (behind p xs) y))) rfl, rfl⟩
  · by_cases e : Few p s
    · exact ⟨_, one (.old (.guess s b i l h y)) rfl, if_pos e⟩
    · exact ⟨.ret false, trivial, if_neg e⟩
  · exact ⟨_, one (.old (.fips y)) rfl, rfl⟩
  · cases hx
  · exact ⟨_, one (.mul (onMul (behind p xs) y)) rfl, rfl⟩
  · exact ⟨_, one (.salt y v) rfl, rfl⟩
theorem relay_acts (p : Game.Setup L) (x : Call₂ (V L)) (xs) (hx : ¬ oracle x) :
    ∃ k, Common.Plain (fun z => !oracle z) (relay p x xs) k := by
  rcases x with (y | _ | y | a) | y | _ <;> try exact absurd rfl hx
  refine ⟨1, ?_⟩
  rw [relay]
  cases named p xs a
  exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
theorem hosts : Hosts L := fun p u H τ τ' υ ς π => by
  refine ⟨fun step x σ hx => ?_, relay_pointwise p, fun x m hx => ?_, fun τ₁ τ₁' υ₁ ς₁ π₁ x m hx h1 h2 => ?_,
    fun _ _ _ _ _ _ _ => rfl⟩
  · rcases x with (y | _ | y | a) | y | _
    · show (p.reply H τ υ ς step (.old (.hash (onPlace (behind p σ.procs) y))) σ).2 = σ
      cases onPlace (behind p σ.procs) y <;> rfl
    case old.act => cases hx
    all_goals rfl
  · rcases x with (y | _ | y | a) | y | _
    case old.act => cases hx
    case old.fips => exact ⟨Coin.call (Ask.hash y), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    all_goals exact ⟨.ret _, trivial, rfl⟩
  · rcases x with (y | _ | y | a) | y | _
    · cases y <;> simp only [Setup.answer, Setup.reply, h1 _ rfl]
    case old.act => cases hx
    case mul => simp only [Setup.answer, h2 _ rfl]
    all_goals rfl

theorem calls_player {Q α : Type} {R : Q → Type} (o : Q → Bool) (a : Coin.Prog Q R α) {c : Hide.Call Q Q → Bool}
    (c1 : ∀ x, c (.ask x) = true) (c2 : ∀ x, c (.send x) = false) : ∀ n, a.Calls o n → Law.Calls c (Hide.player o a) n := by
  induction a with
  | ret a => exact fun _ _ => trivial
  | coin m k ih => exact fun n h i _ => ih i n (h i)
  | ask x k ih =>
    intro n h
    have h1 := h.1
    have h2 := fun r => ih r _ (h.2 r)
    unfold Hide.player at h2 ⊢
    rw [ofCoins, Hide.playerLaw]
    by_cases e : o x
    · rw [if_pos e]
      rw [e, ← c1 x] at h1 h2
      exact ⟨h1, h2⟩
    · rw [if_neg e]
      rw [Bool.eq_false_iff.2 e, ← c2 x] at h1 h2
      exact ⟨h1, h2⟩
omit [Algebra Fq L] in
theorem resists_of_bounded (𝒜 : Adv L) (q a : ℕ) (h : Bounded 𝒜 q a) : Resists 𝒜 0 (q * ·) := fun μ hμ =>
  ⟨le_rfl, by positivity, fun u _ _ C out ok _ hid => chains.1 _ _ _ (by
    have := (abs_le.1 (Hide.countedHidden _ _ _ _ _ _ _ C (Hide.player oracle (𝒜 u)) out q μ ok hid
      (calls_player oracle _ (fun _ => rfl) (fun _ => rfl) q (h u).1))).2
    linarith)⟩
omit [Algebra Fq L] in
theorem oracle_stem (x : Call₂ (V L)) : oracle (stem x) = oracle x := by
  rcases x with (y | _ | _ | _) | _ | _
  · cases y <;> rfl
  all_goals rfl
theorem rules_of {𝒜 : Adv L} {x e : ℝ → ℝ} (h : Resists 𝒜 x e) (u : Public) : Rules (𝒜 u) x e := fun μ hμ =>
  ⟨(h μ hμ).1, (h μ hμ).2.1, coinedOn.2 (bridgedOn oracle_stem hμ ((h μ hμ).2.2 u))⟩
theorem rules_wrap (p : Game.Setup L) {𝒜 : Adv L} {x e : ℝ → ℝ} (h : Resists 𝒜 x e) (u : Public) :
    Rules (wrap p 𝒜 u) x e := fun μ hμ => ⟨(h μ hμ).1, (h μ hμ).2.1,
  servedOn oracle_stem oracle_stem (fun y t => by
    rcases y with (y | _ | _ | _) | _ | _
    · cases y <;> rfl
    all_goals rfl) (relay_pointwise p) (relay_acts p) (rules_of h u μ hμ).2.2⟩
end Gyre.Async.Rule
