import HelpedWhiteout.Statement.Grid
import HelpedWhiteout.Proof.All
import HelpedWhiteout.Proof.Solver
import Flurry.Proof.GridStays
/-! # The solver for the key on a grid -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Function Matrix ShortLived.Draw
open Flurry hiding Setting Mem Call Player Event
variable {I : Type} {ρ : Row} {π1 π2 a1 a2 μ : ℝ}
namespace Nonces
theorem roomy (keeps : Keeps ρ π1 π2 a1 a2)
    (sp : ρ.B / (ρ.σ1 ^ 2 - 4) + μ ≤ 1 / a1 ^ 2 - 1 / π1 ^ 2 ∧ ρ.B / (ρ.σ2 ^ 2 - 4) + μ ≤ 1 / a2 ^ 2 - 1 / π2 ^ 2)
    (p : Beside (Call.Reply (I := I)) Prop) : ∀ (k : Count I) T b S,
    Bridged.Form (machine ρ π1 π2 a1 a2) (1 / a1 ^ 2 - 1 / π1 ^ 2) (1 / a2 ^ 2 - 1 / π2 ^ 2) 0 S b →
    (∀ j l, (∀ c, Challenge.spec c (Challenge.zeta j) = Complex.normSq (ShortLived.atRoot c l)) → S (Challenge.zeta j) ≤ k.spent l) →
    Roomy (machine ρ π1 π2 a1 a2) μ (Prod.fst <$> p.serve (asking ρ) k) T b := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ => trivial
  | draw q f ih => exact fun k T b S fm bd x _ => ih x k T b S fm bd
  | ask x f ih =>
    intro k T b S fm bd
    rcases x with y | i | ⟨i, c⟩
    · exact fun r _ => ih r.1 k r.2 b S fm bd
    · exact fun v _ => ih v (k.more i) T b S fm bd
    by_cases t : k.Takes ρ i c
    swap
    · have e : asking ρ (.inr (.last i c)) k = pure (none, k) := by simp only [asking, late, if_neg t]
      rw [Prog.serve, e]; exact ih none k T b S fm bd
    let x : Ask := ⟨0, k.off i + 1, c⟩
    have fm' := Bridged.Form.step (x := x) fm
    have bd' : ∀ j l, (∀ c, Challenge.spec c (Challenge.zeta j) = Complex.normSq (ShortLived.atRoot c l)) →
        S (Challenge.zeta j) + 1 / x.k * Challenge.spec x.c (Challenge.zeta j) ≤ k.spent l + k.cost i c l := fun j l z => by
      refine add_le_add (bd j l z) (le_of_eq ?_)
      rw [z, Count.cost]; simp only [x]; push_cast; ring
    have fits (j) : S (Challenge.zeta j) + 1 / x.k * Challenge.spec x.c (Challenge.zeta j) ≤ ρ.B := by
      obtain ⟨l, z⟩ := ShortLived.spec_zeta j
      exact (bd' j l z).trans (t l)
    have e : asking ρ (.inr (.last i c)) k = (·, k.paid i c) <$> call (Sum.inr x) := by simp only [asking, late, if_pos t, x]
    rw [Prog.serve, e]
    exact ⟨⟨Nat.succ_pos _, fm'.posDef (keeps.1.1 0).1 (keeps.1.1 0).2 keeps.2.1 keeps.2.2 fits⟩,
      not_not.2 (fm'.spare (keeps.1.1 0).1 (keeps.1.1 0).2 sp.1 sp.2 fits), fun z => ih (some z) (k.paid i c) T _ _ fm' bd'⟩
theorem stays (keeps : Keeps ρ π1 π2 a1 a2)
    (sp : ρ.B / (ρ.σ1 ^ 2 - 4) + μ ≤ 1 / a1 ^ 2 - 1 / π1 ^ 2 ∧ ρ.B / (ρ.σ2 ^ 2 - 4) + μ ≤ 1 / a2 ^ 2 - 1 / π2 ^ 2) (Γ : Grid)
    (D : Player I Prop) : World.rom.mlwe65 ((machine ρ π1 π2 a1 a2).onGrid Γ (deferred ρ D)) =
      World.rom.mlwe65 ((machine ρ π1 π2 a1 a2).onGrid (Γ.above μ) (deferred ρ D)) := by
  set M := machine ρ π1 π2 a1 a2
  have st : Bridged.Form M (1 / a1 ^ 2 - 1 / π1 ^ 2) (1 / a2 ^ 2 - 1 / π2 ^ 2) 0 (fun _ => 0) M.first :=
    Bridged.first_eq ▸ Bridged.form_start ..
  have fs := st.spare (keeps.1.1 0).1 (keeps.1.1 0).2 sp.1 sp.2 fun _ => Nat.cast_nonneg _
  have room (A t) : Roomy M μ (deferred ρ D A t) (fun _ => none) M.first :=
    deferred_eq ρ D A t ▸ roomy keeps sp _ _ _ _ _ st fun _ _ _ => le_rfl
  rw [Bridged.mlwe_of _ _ (Bridged.win_onGrid _ Γ _), Bridged.mlwe_of _ _ (Bridged.win_onGrid _ (Γ.above μ) _)]
  have e : Bridged.drawnAccepts M Γ (deferred ρ D) = Bridged.drawnAccepts M (Γ.above μ) (deferred ρ D) := by
    funext A b
    refine mean_congr _ fun g _ => mean_congr _ fun ν _ => mean_congr _ fun j _ => (walked_above _ _ _ (room A _)).trans ?_
    simp only [Grid.above, if_pos fs]
  rw [e]
end Nonces
namespace Solver
def gridL (M : Machine) (Γ : Grid) := hintL (I' := (Rho × Mat) × Vec 6 Fq) (M.start Γ)
  (fun i x => ((i.1.2, i.2 + image i.1.2 x.1), x.2)) (fun x s => sample (M.walk Γ x s)) Prop
theorem run_gridL (M : Machine) (Γ : Grid) (D : Hinted Prop) (i) : (gridL M Γ).run (fun j => D j.1 j.2) i = M.onGrid Γ D i.1 i.2 :=
  (run_flat ..).trans (congrArg (Prog.draw (M.start Γ)) (funext fun x => congrArg
    (fun h => Prod.fst <$> (D i.1.2 (i.2 + image i.1.2 x.1)).serve h _) (funext₂ fun x _ => by cases x <;> rfl)))
end Solver
open Solver in
theorem keyOnGrid : KeyOnGrid := fun G w Γ a1 a2 => by
  refine ⟨fun keeps B => ⟨fun W n U ok s => Bridged.onGrid.2 _ keeps.1 W U Γ ok _ n fun A t =>
      Nonces.deferred_calls G.row (Sessions.Plan.asks G w n B s _ _ A t), fun μ sp => Nonces.stays keeps sp Γ _⟩,
    solves_under Sessions.won ((under_deferredL G.row).comp (under_hintL _ _ _ ⟨0, 0, [], []⟩ fun _ _ _ => trivial))
      (B := (deferredL G.row _).comp (gridL (Nonces.machine G.row G.π1 G.π2 a1 a2) Γ)) fun 𝒜 => funext fun i => ?_⟩
  rw [composes, run_deferredL, run_gridL]; rfl
namespace Rows
theorem spare {l : List ℕ} {B u v : ℕ} (hl : 100 ≤ norm2 l) (hv : 0 < v)
    (h : 25 * (v * 2 ^ 34) * B + 100 * (u * 2 ^ 34 - v) < (u * 2 ^ 34 - v) * 4096 * norm2 l) (huv : v ≤ u * 2 ^ 34) :
    (B : ℝ) / (spread l ^ 2 - 4) + 1 / 2 ^ 34 ≤ u / v := by
  have := Flurry.Rows.div_lt hl (by positivity) h
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  rw [Nat.cast_sub huv, show (((u * 2 ^ 34 : ℕ) : ℝ) - v) / ((v * 2 ^ 34 : ℕ) : ℝ) = u / v - 1 / 2 ^ 34 by
    push_cast; field_simp; ring] at this
  linarith
theorem spares : ∀ m ∈ List.range' 2 99, (norm2 (first m) ≤ 6553600 ∧ norm2 (second m) ≤ 6553600) ∧
    25 * (843554816 * 2 ^ 34) * budget m + 100 * (10451575 * 2 ^ 34 - 843554816) <
      (10451575 * 2 ^ 34 - 843554816) * 4096 * norm2 (first m) ∧
    25 * (3833856 * 2 ^ 34) * budget m + 100 * (105596 * 2 ^ 34 - 3833856) < (105596 * 2 ^ 34 - 3833856) * 4096 * norm2 (second m) := by
  decide +kernel
theorem gridFigures : GridFigures := by
  intro N T f m most C pick h1 h2 h3 h4 h5 G
  obtain ⟨⟨n1, n2⟩, t1, t2⟩ := spares m (List.mem_range'_1.2 ⟨h4, by omega⟩)
  obtain ⟨⟨-, -, -, w1, w2⟩, -⟩ := ok h4 h5
  have kp : Nonces.Keeps G.row G.π1 G.π2 8.9 6 := keeps (ok h4 h5)
  have sp : G.Spares 8.9 6 (1 / 2 ^ 34) := by
    refine ⟨?_, ?_⟩
    · show _ ≤ 1 / 8.9 ^ 2 - 1 / spread [1, 5] ^ 2
      rw [sq_key]; exact (spare w1 (by norm_num) t1 (by norm_num)).trans_eq (by norm_num)
    · show _ ≤ 1 / 6 ^ 2 - 1 / spread [1, 5] ^ 2
      rw [sq_key]; exact (spare w2 (by norm_num) t2 (by norm_num)).trans_eq (by norm_num)
  refine ⟨sp, fun Γ hp ok w qS 𝒜 s hn => ?_⟩
  have one (Γ : Grid) (hp : 512 ≤ Γ.p) (ok : Γ.Ok) : |World.rom.mlwe65 (Sessions.toKey 8.9 6 (front 𝒜))| ≤
      |World.rom.mlwe65 (Sessions.toKeyGrid Γ 8.9 6 (front 𝒜))| + 1 / 2 ^ 330 := by
    have := (((keyOnGrid G w Γ 8.9 6).1 kp (front 𝒜)).1 (2 ^ 15) _ ⟨fun _ => ⟨Flurry.Rows.narrow n1, Flurry.Rows.narrow n2⟩,
      Flurry.Rows.narrow (by decide), Flurry.Rows.narrow (by decide)⟩ ok (Plan.passing G w qS 𝒜 s).2.1).trans (cutting_le hp hn)
    linarith [abs_sub_abs_le_abs_sub (World.rom.mlwe65 (Sessions.toKey 8.9 6 (front 𝒜)))
      (World.rom.mlwe65 (Sessions.toKeyGrid Γ 8.9 6 (front 𝒜)))]
  rcases ok with ok | st
  · exact one Γ hp ok
  · rw [((keyOnGrid G w Γ 8.9 6).1 kp (front 𝒜)).2 _ sp]
    refine one _ hp (Bridged.onGrid.1.2 _ _ _ st ?_)
    rw [show (1 / 2 ^ 34 : ℝ) = (1 / 2 ^ 17) ^ 2 by norm_num, Real.sqrt_sq (by positivity), pow_add, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (two_pos (α := ℝ)) Γ.p]
end Rows
end HelpedWhiteout
