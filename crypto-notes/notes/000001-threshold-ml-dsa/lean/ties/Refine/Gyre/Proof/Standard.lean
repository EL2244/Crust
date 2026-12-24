import Gyre.Standard.Proof.Bridge
import Gyre.Band.Engine.Main
import Gyre.Engine.Main
import Common.Tools.ChallengeSpectrum
import Common.Regularity.Main
import Gyre.Online.Main
import Refine.Gyre.Statement.Circuit
import Refine.Gyre.Statement.Standard
/-! # From the code's ExpandA and decoded signatures to the standard -/
noncomputable section
namespace Refine.Gyre
open Common gyre Classical Finset
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Bridge
open Fips204 (real ml65 verifyInternal decodeSig pkOf matrixFails expandA)
open Mldsa (used)
open scoped ENNReal BigOperators
set_option maxRecDepth 10000

/-- Two expansions of seeds give chances that differ by at most the share of seeds on which they differ. -/
theorem swap_matrix (E E' : Rho → Mat) (bad : Set Rho) (h : ∀ ρ ∉ bad, E ρ = E' ρ) (f : Rho × Mat → Prog Empty (fun _ => Unit) Prop) :
    Env.closed.Pr (((fun ρ => (ρ, E ρ)) <$> sample (unif Rho)) >>= f) ≤
      Env.closed.Pr (((fun ρ => (ρ, E' ρ)) <$> sample (unif Rho)) >>= f) + ((unif Rho).toOuterMeasure bad).toReal := by
  have fin : (unif Rho).toOuterMeasure bad ≠ ⊤ := by
    rw [show bad = {ρ | ρ ∈ bad} from rfl, ← mean_ind]
    exact mean_ne_top _ fun a => by unfold ind; split_ifs <;> simp
  rw [bind_map_left, bind_map_left]
  refine toReal_le_add (PMF.apply_ne_top _ _) fin ?_
  rw [Env.law_sample_seq, Env.law_sample_seq, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind,
    show bad = {ρ | ρ ∈ bad} from rfl, ← mean_ind, ← mean_add]
  refine mean_mono _ fun ρ _ => ?_
  by_cases c : ρ ∈ bad
  · refine le_add_left ((mean_le_one _ fun a => ?_).trans ?_)
    · unfold ind; split_ifs <;> simp
    · simp [ind, c]
  · rw [h ρ c]; exact le_self_add
variable (H : Bytes → Out) (E E' : Rho → Mat) (bad : Set Rho) (h : ∀ ρ ∉ bad, E ρ = E' ρ)
include h
theorem swap_euf (L : ℕ) (B : Fips204.Fixed.IdealForger) : (World.plain H E).euf65 true L B ≤
    (World.plain H E').euf65 true L B + ((unif Rho).toOuterMeasure bad).toReal := by
  let rest (a : Rho × Mat) : Prog Empty (fun _ => Unit) Prop := do
    let s ← sample Common.Stock.key
    let r ← (B (a, shown true (Common.image a.2 s))).serve (((World.plain H E).mldsa true Common.Stock.key L 55).oracle (a, s)) []
    pure ((← accepts (fun x => pure (H x)) 55 (.of a (shown true (Common.image a.2 s))) r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.map Prod.fst)
  have e (E₀ : Rho → Mat) : (World.plain H E₀).euf65 true L B =
      Env.closed.Pr (((fun ρ => (ρ, E₀ ρ)) <$> sample (unif Rho)) >>= rest) := by
    have o (k : (Rho × Mat) × Pair) : ((World.plain H E₀).mldsa true Common.Stock.key L 55).oracle k =
        ((World.plain H E).mldsa true Common.Stock.key L 55).oracle k := by
      funext x log; cases x <;> rfl
    simp only [World.euf65, SigScheme.euf, World.mldsa, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine congrArg Env.closed.Pr (bind_congr fun a => bind_congr fun s => ?_)
    exact congrArg (fun z => (B (a, shown true (Common.image a.2 s))).serve z [] >>= fun r => (do
      pure ((← accepts (fun x => pure (H x)) 55 (.of a (shown true (Common.image a.2 s))) r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.map Prod.fst) :
        Prog Empty (fun _ => Unit) Prop)) (o (a, s))
  rw [e, e]
  exact swap_matrix E E' bad h rest
theorem swap_mlwe (D : Rho × Mat → Vec 6 Fq → Prog Empty (fun _ => Unit) Prop) : (World.plain H E).mlwe65 D ≤
    (World.plain H E').mlwe65 D + 2 * ((unif Rho).toOuterMeasure bad).toReal := by
  have h1 := swap_matrix E E' bad h fun a => do D a (image a.2 (← sample Common.Stock.key))
  have h2 := swap_matrix E' E bad (fun ρ c => (h ρ c).symm) fun a => do D a (← sample (unif (Vec 6 Fq)))
  have key {a b c d e : ℝ} (u : a ≤ b + e) (v : d ≤ c + e) : a - c ≤ b - d + 2 * e := by linarith
  exact key h1 h2
theorem swap_mean (φ : Mat → ℝ) (lo : ∀ A, 0 ≤ φ A) (hi : ∀ A, φ A ≤ 1) :
    𝔼 ρ, φ (E ρ) ≤ 𝔼 ρ, φ (E' ρ) + ((unif Rho).toOuterMeasure bad).toReal := by
  rw [show bad = {ρ | ρ ∈ bad} from rfl, ← mean_ind, mean_unif_ind_real, ENNReal.toReal_ofReal (by positivity),
    ← Fintype.expect_eq_sum_div_card, ← expect_add_distrib]
  refine expect_le_expect fun ρ _ => ?_
  split_ifs with c
  · linarith [hi (E ρ), lo (E' ρ)]
  · rw [h ρ c, add_zero]
omit h

/-- The seeds on which ExpandA passes its bound. -/
def overrun : Set Rho := {ρ | expandA ml65 ⟨fun _ _ => 0, real.G⟩ used (List.ofFn ρ) = none}
theorem same_matrix (hE : Expands) (ρ : Rho) (c : ρ ∉ overrun) : Refine.Gyre.E ρ = Fips204.matrixOf real.G used ρ := by
  obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.1 c
  rw [Fips204.matrixOf, hA, hE.1 ρ A (by rw [Fips204.Derived.expand_G]; exact hA)]; rfl
/-- Bytes that the standard accepts decode to a signature that the game accepts, under the code's matrix. -/
theorem accepted_of (hE : Expands) (ρ : Rho) (t : Vec 6 Fq) {m s : Bytes}
    (w : verifyInternal ml65 real used (pkOf false ((ρ, Refine.Gyre.E ρ), t)).1 m s = some true) :
    Fips204.Fixed.accepted real (.of (ρ, Refine.Gyre.E ρ) t) m (decodeSig s) := by
  have w' : verifyInternal ml65 real used (pkOf false ((ρ, Fips204.matrixOf real.G used ρ), t)).1 m s = some true := w
  have c : ρ ∉ overrun := fun c => by
    obtain ⟨-, seed, -⟩ := Standard.pk_facts (X := real) (b := used) ρ t
    rw [verifyInternal, Fips204.verifyMu_eq, seed, Fips204.Derived.expand_G, show expandA _ _ _ _ = none from c] at w'
    split_ifs at w'
    · cases w'
    · revert w'; cases (Fips204.sigDecode ml65 s).2.2 <;> simp
  rw [same_matrix hE ρ c]
  exact (Standard.sound (by decide) ρ t w').1
theorem onBytes_le (hE : Expands) (p : Engine.Setup) (κ : Fixed) (M : Table → Machine) (NG N : ℕ) (𝒜 : Attacker) :
    onBytes p κ M NG N 𝒜 ≤ Party.game p κ M Refine.Gyre.H Refine.Gyre.E NG N (decoded 𝒜) := by
  let run : Prog Empty (fun _ => Unit) ((g : Table) × (Bytes × Bytes × Bytes) × Party.State (M g)) := do
    let g ← sample (unif Table); let ids ← sample (unif (Fin p.N → Party.Seed)); let links ← sample (unif (Fin p.N → Party.Seed))
    (fun r => ⟨g, r⟩) <$> (𝒜 ((upTo p.N).map fun i => if Honest p i then (Party.identity p κ ids i []).vk else [])).serve
      (answer p κ g (M g) ids links) ⟨[], none, [], [], []⟩
  let win (V : Party.Sharing → Bytes → Bytes → Prop) (r : (g : Table) × (Bytes × Bytes × Bytes) × Party.State (M g)) : Prop :=
    match r.2.2.disk.find? fun x => ((M r.1).sharing x.2).name = r.2.1.1 with
    | some h => let k := (M r.1).sharing h.2
      V k r.2.1.2.1 r.2.1.2.2 ∧ #p.C + #{j : Fin p.N | (j.val + 1, (k.rho, k.t), r.2.1.2.1) ∈ r.2.2.approved} < p.T ∧
        r.2.2.born.length ≤ NG ∧ (r.2.2.opened.map (·.2.2.2)).sum ≤ N
    | none => False
  have e1 : onBytes p κ M NG N 𝒜 = Env.closed.Pr (win (fun k m s =>
      verifyInternal ml65 real used (pkOf false ((k.rho, Refine.Gyre.E k.rho), k.t)).1 m s = some true) <$> run) := by
    unfold onBytes
    simp only [run, _root_.map_bind, Functor.map_map]
    generalize unif Table = d
    refine congrArg Env.closed.Pr (bind_congr fun g => bind_congr fun ids => bind_congr fun links => ?_)
    rw [← bind_pure_comp]
    refine bind_congr fun ⟨⟨nm, m, σ⟩, s⟩ => ?_
    simp only [win]
    cases List.find? _ s.disk <;> rfl
  have e2 : Party.game p κ M Refine.Gyre.H Refine.Gyre.E NG N (decoded 𝒜) = Env.closed.Pr (win (fun k m s =>
      Fips204.Fixed.accepted real (.of (k.rho, Refine.Gyre.E k.rho) k.t) m (decodeSig s)) <$> run) := by
    unfold Party.game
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
  · exact ⟨accepted_of hE _ _ w.1, w.2⟩
  · exact w
theorem toStandard_of (hE : Expands) (hU : Unforgeable) : ToStandard := by
  intro w p κ X enc₀ 𝒜 NG N Q a F G n pre S hN hκ hA hP
  have asks g : ∀ k, (stock p κ enc₀ 𝒜 g N k).Calls Sum.isRight N :=
    Online.asksOnce' _ used.tries N (online p κ enc₀ 𝒜 g N) (Engine.starts _ _ g N _)
  have st g := Standard.toStandard (X := real) (b := used) (by decide) pre S n N false _ (asks g)
  refine ⟨((onBytes_le hE p κ _ NG N 𝒜).trans (hU w p κ X enc₀ _ NG N Q a F G _ hN hκ hA hP)).trans ?_, fun g => (st g).2⟩
  have s := same_matrix hE
  have one g : (World.plain Refine.Gyre.H Refine.Gyre.E).euf65 true used.tries (stock p κ enc₀ 𝒜 g N) +
      ∑ τ ∈ range N, (World.plain Refine.Gyre.H Refine.Gyre.E).mlwe65 (solver p κ enc₀ 𝒜 g N τ) ≤
      Standard.forging real used pre S n false (stock p κ enc₀ 𝒜 g N) N + ∑ τ ∈ range N, (Fips204.Fixed.plain real used).mlwe65 (solver p κ enc₀ 𝒜 g N τ) +
      (1 + 2 * N) * matrixFails real.G used := by
    have h1 := (swap_euf Refine.Gyre.H _ _ overrun s used.tries (stock p κ enc₀ 𝒜 g N)).trans (add_le_add_left (st g).1 _)
    have h2 := sum_le_sum fun τ (_ : τ ∈ range N) => swap_mlwe Refine.Gyre.H _ _ overrun s (solver p κ enc₀ 𝒜 g N τ)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h2
    have key {u v x y e k : ℝ} (i : u ≤ v + e) (j : x ≤ y + k * (2 * e)) : u + x ≤ v + y + (1 + 2 * k) * e := by linarith
    exact key h1 h2
  have all := sum_le_sum fun g (_ : g ∈ range NG) => one g
  rw [sum_add_distrib (g := fun _ => (1 + 2 * (N : ℝ)) * matrixFails real.G used), sum_const, card_range, nsmul_eq_mul] at all
  have mean := swap_mean _ _ overrun s (fun A => min 1 (7 / 4 * Regularity.fine A))
    (fun A => le_min zero_le_one (mul_nonneg (by norm_num) (Regularity.Main.meanFine.1 A))) fun _ => min_le_left _ _
  have key {u v x y e z : ℝ} {G K : ℕ} (i : u ≤ v + G * ((1 + 2 * K) * e)) (j : x ≤ y + e) :
      u + G * (K * x + z) ≤ v + G * (K * y + z) + G * (1 + 3 * K) * e := by
    have := mul_le_mul_of_nonneg_left j (show (0 : ℝ) ≤ G * K by positivity)
    nlinarith
  have fin := key (z := N / 2 ^ 299) all mean
  unfold bound standardBound
  iterate 8 refine add_le_add_left ?_ _
  exact fin
theorem wideToStandard_of (hE : Expands) (hU : WideUnforgeable) : WideToStandard := by
  intro w p κ X enc₀ 𝒜 NG N Q a F G n pre S hN hκ hA hP
  have asks g : ∀ k, (wideStock p κ enc₀ 𝒜 g N k).Calls Sum.isRight N :=
    Band.asksOnce' _ used.tries N _ (Band.Engine.starts _ _ g N _)
  have st g := Standard.toStandard (X := real) (b := used) (by decide) pre S n N false _ (asks g)
  refine ⟨((onBytes_le hE p κ _ NG N 𝒜).trans (hU w p κ X enc₀ _ NG N Q a F G _ hN hκ hA hP)).trans ?_, fun g => (st g).2⟩
  have s := same_matrix hE
  have all := sum_le_sum fun g (_ : g ∈ range NG) =>
    (swap_euf Refine.Gyre.H _ _ overrun s used.tries (wideStock p κ enc₀ 𝒜 g N)).trans (add_le_add_left (st g).1 _)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at all
  have mean := swap_mean _ _ overrun s (fun A => min 1 (N * (Band.irregular A + 7 / 4 * Regularity.fine A)))
    (fun A => le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Band.loss_nonneg A))) fun _ => min_le_left _ _
  have key {u v x y e z : ℝ} {G : ℕ} (i : u ≤ v + G * e) (j : x ≤ y + e) : u + G * (x + z) ≤ v + G * (y + z) + G * 2 * e := by
    have := mul_le_mul_of_nonneg_left j (show (0 : ℝ) ≤ G by positivity)
    nlinarith
  have fin := key (z := N / 2 ^ 299) all mean
  unfold wideBound wideStandardBound
  iterate 4 refine add_le_add_left ?_ _
  exact fin
end Refine.Gyre
