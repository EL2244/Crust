import Gyre.Party.Many.Statement.More
import Gyre.Party.Many.Proof.Codec
import Gyre.Party.Many.Proof.Encodes
import Gyre.Standard.Proof.Bridge
/-! # The numbers at 25 members, the count of requests, `t₁` alone and the standard -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical
open Finset hiding image
open Gyre.Engine (Setup)
open Gyre.Reshare (luck)
open Fips204 (ml65 verifyInternal decodeSig pkOf matrixOf)
open scoped BigOperators

theorem luck_le {p : Setup} (hT : p.T ≤ 25) (hr : p.rows ≤ 2 ^ 24) : luck p ≤ 5200301 * 2 ^ 24 / (q : ℝ) ^ 16 := by
  have h₀ : p.T.choose (min (p.f + 2) (p.T / 2)) ≤ 5200300 :=
    (Nat.choose_le_choose _ hT).trans ((Nat.choose_le_middle _ 25).trans (by decide +kernel))
  have h₁ : p.T.choose (min (p.f + 2) (p.T / 2)) * p.rows + 16 ^ 6 ≤ 5200301 * 2 ^ 24 :=
    (Nat.add_le_add_right (Nat.mul_le_mul h₀ hr) _).trans (by norm_num)
  rw [luck]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h₁) (by positivity)
set_option exponentiation.threshold 600 in
theorem small : Small := by
  intro p κ K Q a F G hT hN hr hK hQ ha hF hG Q₀ a₀ π
  have c₁ : Q₀ ≤ 2 ^ 128 + 2 ^ 100 := by
    have : (2 ^ 23 + 32 * p.N) * (F + a) ≤ (2 ^ 23 + 32 * 2 ^ 20) * (2 ^ 64 + 2 ^ 64) := by gcongr
    simp only [Q₀, callsOf]; omega
  have c₂ : a₀ ≤ 2 ^ 80 := by simp only [a₀, movesOf]; omega
  have T : (p.T : ℝ) ≤ 25 := by exact_mod_cast hT
  have N : (p.N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
  have k : (K : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hK
  have q₁ : (Q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hQ
  have a₁ : (a : ℝ) ≤ 2 ^ 64 := by exact_mod_cast ha
  have d₁ : (Q₀ : ℝ) ≤ 2 ^ 128 + 2 ^ 100 := by exact_mod_cast c₁
  have d₂ : (a₀ : ℝ) ≤ 2 ^ 80 := by exact_mod_cast c₂
  have l := luck_le hT hr
  have l₀ : 0 ≤ luck p := by unfold luck; positivity
  have one : (((p.T : ℝ) + 1) * (Q₀ + 3 * a₀) + (p.N + p.T) * (p.N + 5 * a₀)) * luck p ≤ 1 / 2 ^ 188 :=
    le_trans (b := ((25 + 1) * (2 ^ 128 + 2 ^ 100 + 3 * 2 ^ 80) + (2 ^ 20 + 25) * (2 ^ 20 + 5 * 2 ^ 80)) * (5200301 * 2 ^ 24 / (q : ℝ) ^ 16))
      (by gcongr) (by norm_num [q])
  refine ⟨one, ?_⟩
  have e : π.bare.clash = π.clash := rfl
  have s : π.bare.slots = K := rfl
  simp only [Band.Records.Typed.oracle, Records.guesses, Records.Typed.clashes, Bridge.twins, Drawn.guessed, e, s]
  push_cast
  generalize (K : ℝ) ^ 2 * π.clash = z
  refine le_trans (b := 1 / 2 ^ 188 + ((4 * ((25 + 1) * (2 ^ 128 + 2 ^ 100 + 3 * 2 ^ 80)) + 2 * 2 ^ 20 * (2 ^ 20 + 5 * 2 ^ 80) + 2 * (2 ^ 40) ^ 2) / 2 ^ 256 +
    8 * (2 ^ 20) ^ 2 * (2 ^ 40 + 2) * ((25 + 1) * (2 ^ 128 + 2 ^ 100 + 3 * 2 ^ 80) + (2 ^ 20 + 5 * 2 ^ 80) + 1) ^ 2 / 2 ^ 512 + z) +
    (25 + 4) ^ 4 * (2 ^ 128 + 2 ^ 100 + 1) ^ 2 / 2 ^ 512 + (2 * (2 ^ 128 + 2 ^ 100)) ^ 2 / 2 ^ 512 +
    ((128 * 2 ^ 128 + (2 ^ 20) ^ 2) / 2 ^ 256 + ((2 ^ 20 + 2 ^ 40 + 4 * 2 ^ 64) * 2 ^ 128 + (2 ^ 20 + 2 ^ 40) ^ 2 + 5 * (2 ^ 64) ^ 2) / 2 ^ 512))
    (by gcongr) ?_
  have key {x₁ x₂ x₃ x₄ x₅ x₆ y : ℝ} (h : x₁ + x₂ + x₃ + x₄ + x₅ + x₆ ≤ y) : x₁ + (x₂ + x₃ + z) + x₄ + x₅ + x₆ ≤ y + z := by linarith
  exact key (by norm_num)

theorem asks : Asks := fun _ _ _ _ _ _ _ _ wide N L _ => by
  cases wide
  exacts [Online.asksOnce' _ L N _ (Reshare.starts _ _ _ _ _), Band.asksOnce' _ L N _ (Band.Reshare.starts _ _ _ _ _)]
variable {p κ K H E Ends dec enc₀ wide NG N Q a F G L}
/-- The two bounds in one form. -/
theorem Unforgeable.either (hU : Unforgeable) {𝒜} (h : Premises wide p κ K dec enc₀ 𝒜 Q a F G L) :
    game p κ K (fun g => machine (oracles κ g) H E Ends dec) wide H E NG N 𝒜 ≤
      ∑ g ∈ range NG, (World.plain H E).euf65 true L (forger p κ K H E Ends enc₀ 𝒜 wide N L g) + others p κ K H E Ends enc₀ 𝒜 wide NG N Q a F G L := by
  cases wide
  · refine ((hU p κ K H E Ends dec enc₀ 𝒜 NG N Q a F G L).1 h).trans_eq ?_
    simp only [bound, others, Bool.false_eq_true, if_false, sum_add_distrib, add_assoc]; rfl
  · refine ((hU p κ K H E Ends dec enc₀ 𝒜 NG N Q a F G L).2 h).trans_eq ?_
    simp only [wideBound, others, if_true, add_assoc]; rfl
theorem highBits_of (hU : Unforgeable) : HighBits := by
  intro p κ K H E Ends dec enc₀ 𝒜 wide NG N Q a F G L n pre R h
  refine ⟨(hU.either h).trans (add_le_add_left ?_ _), fun g => LowBits.Main.asks _ pre R n _ N (asks p κ K H E Ends enc₀ 𝒜 wide N L g)⟩
  have hs := sum_le_sum (s := range NG) fun g _ => (LowBits.Main.forTypicalKeys H E Stock.key L pre R n
    (forger p κ K H E Ends enc₀ 𝒜 wide N L g) fun s hs => Stock.key_short hs).1
  rwa [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
/-- Bytes that the standard accepts win the game once decoded, if its verifier agrees with the game's under the matrix `E`. -/
theorem onBytes_le {X b} (M : Table → Machine) (𝒜 : Attacker p) (hV : ∀ rho t m s,
    verifyInternal ml65 X b (pkOf false ((rho, matrixOf X.G b rho), t)).1 m s = some true → Fips204.Fixed.accepted X (.of (rho, E rho) t) m (decodeSig s)) :
    onBytes p κ K M wide X b NG N 𝒜 ≤ game p κ K M wide X.out E NG N (decoded 𝒜) := by
  let run : Prog Empty (fun _ => Unit) ((g : Table) × (Fin p.N → Seed) × (Bytes × Bytes × Bytes) × State p (M g).σ (M g).Held) := do
    let g ← sample (unif Table); let ids ← sample (unif (Fin p.N → Seed)); let links ← sample (unif (Fin K → Seed))
    (fun r => ⟨g, ids, r⟩) <$> (𝒜 (keys κ ids)).serve (answer κ K ids g (M g) links wide) ⟨[], [], [], [], [], []⟩
  let win (V : Sharing → Bytes → Bytes → Prop) (r : (g : Table) × (Fin p.N → Seed) × (Bytes × Bytes × Bytes) × State p (M g).σ (M g).Held) : Prop :=
    match r.2.2.2.disk.find? fun x => ((M r.1).sharing x.held).name = r.2.2.1.1 with
    | some h => V ((M r.1).sharing h.held) r.2.2.1.2.1 r.2.2.1.2.2 ∧
        r.2.2.2.Open κ r.2.1 (oracles κ r.1) (M r.1).sharing (M r.1).log NG N h r.2.2.1.2.1
    | none => False
  have e1 : onBytes p κ K M wide X b NG N 𝒜 = Env.closed.Pr (win (fun k m s =>
      verifyInternal ml65 X b (pkOf false ((k.rho, matrixOf X.G b k.rho), k.t)).1 m s = some true) <$> run) := by
    unfold onBytes
    simp only [run, _root_.map_bind, Functor.map_map]
    generalize unif Table = d
    refine congrArg Env.closed.Pr (bind_congr fun g => bind_congr fun ids => bind_congr fun links => ?_)
    rw [← bind_pure_comp]
    refine bind_congr fun ⟨⟨nm, m, σ⟩, s⟩ => ?_
    simp only [win]
    cases List.find? _ s.disk <;> rfl
  have e2 : game p κ K M wide X.out E NG N (decoded 𝒜) = Env.closed.Pr (win (fun k m s =>
      Fips204.Fixed.accepted X (.of (k.rho, E k.rho) k.t) m (decodeSig s)) <$> run) := by
    unfold game
    simp only [run, decoded, serve_map, _root_.map_bind, Functor.map_map, bind_map_left]
    generalize unif Table = d
    refine congrArg Env.closed.Pr (bind_congr fun g => bind_congr fun ids => bind_congr fun links => ?_)
    rw [← bind_pure_comp]
    refine bind_congr fun ⟨⟨nm, m, σ⟩, s⟩ => ?_
    simp only [win]
    cases List.find? _ s.disk <;> rfl
  rw [e1, e2]
  refine Env.pr_mono_map _ _ fun r _ w => ?_
  simp only [win] at w ⊢
  split at w
  · exact ⟨hV _ _ _ _ w.1, w.2⟩
  · exact w
theorem toStandard_of (hU : Unforgeable) : ToStandard := by
  intro p κ K Ends dec enc₀ 𝒜 wide NG N Q a F G n X b pre R hb h H E B
  have step g := Standard.toStandard (X := X) hb pre R n N false (B g) (asks p κ K H E Ends enc₀ _ wide N b.tries g)
  exact ⟨(onBytes_le _ 𝒜 fun rho t _ _ w => (Standard.sound hb rho t w).1).trans
    ((hU.either h).trans (add_le_add_left (sum_le_sum fun g _ => (step g).1) _)), fun g => (step g).2⟩
end Gyre.Party.Many
