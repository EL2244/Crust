import RobustTools.Proof.BatchAcrossSteps
/-! From the parties of the wider engine to its middle world. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
variable {X : G.Profile} {M : G.Program → G.Matching} {m : Mid G} {Γ : Ghost G} {i j : G.H} {n : ℕ} {h : Past G} {B : G.Record}
  {T : G.Track} {P : G.Program} {rid : G.Dg}
variable {y₀ : G.Entry} {a : Aux G}

/-- What the shadow gives: a step of the middle world is a step on the shadow, bad events read no mark, and the added facts stay. -/
structure Shades (y₀ : G.Entry) (X : G.Profile) (M : G.Program → G.Matching) : Prop where
  step : ∀ {m Γ a}, Inv X M m Γ none → Kept X m a → ∀ c,
    midP y₀ X M true c (act m a) = (shadow y₀ X M c m a).map fun r => (r.1.1, act r.2 r.1.2)
  bad : ∀ O V Tp, Bad X (mark O V, Tp) ↔ Bad X (V, Tp)
  kept : ∀ {m Γ a}, Inv X M m Γ none → Kept X m a → ∀ c, ∀ r ∈ (shadow y₀ X M c m a).support, Kept X r.2 r.1.2

theorem midP_stays (c : Plus G) (s : MidP G) : ∀ r ∈ (midP y₀ X M true c s).support, Stays X s.2 r.2.2 := fun r hr => by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact plays_stay _ _ w hw

/-- The value of a run of the middle world, with one at bad states. -/
def worthP (y₀ : G.Entry) (X : G.Profile) (M : G.Program → G.Matching) {α : Type} (g : α → ℝ≥0∞) (p : Prog (Plus G) Plus.Ans α)
    (s : MidP G) : ℝ≥0∞ := mean (lawWith (midP y₀ X M true) p s) fun r => if Bad X r.2.2 then 1 else g r.1

theorem worthP_bad {α : Type} {g : α → ℝ≥0∞} (p : Prog (Plus G) Plus.Ans α) {s : MidP G} (hb : Bad X s.2) : 1 ≤ worthP y₀ X M g p s :=
  le_mean _ fun r hr => by
    rw [if_pos (lawWith_inv (h := midP y₀ X M true) (Inv := fun s => Bad X s.2)
      (fun c s h r hr => h.stays (midP_stays c s r hr)) p hb r hr)]

theorem run_leP (sure : Sure X M) (sh : Shades y₀ X M) {α : Type} {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (p : Prog (Plus G) Plus.Ans α)
    (hs : Backed X M m Γ none) (hk : Kept X m a) :
    mean (post X m Γ) (fun u => mean (lawWith (plusReal y₀ X M) p (realOf m Γ u, a)) fun r => g r.1) ≤ worthP y₀ X M g p (act m a) := by
  induction p generalizing m Γ a with
  | ret b =>
    simp only [worthP, lawWith, mean_pure, mean_const]
    split_ifs; exacts [hg b, le_rfl]
  | draw l f ih =>
    simp only [worthP, lawWith, mean_bind]
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b hs hk
  | ask c f ih =>
    by_cases hb : Bad X m.2
    · exact (mean_le_one _ fun u => mean_le_one _ fun r => hg _).trans (worthP_bad _ ((sh.bad _ _ _).2 hb))
    have := linksP (y₀ := y₀) sure hs hk hb c (fun b s => mean (lawWith (plusReal y₀ X M) (f b.1) (s, b.2)) fun r => g r.1)
      (fun b m' => if Kept X m' b.2 then worthP y₀ X M g (f b.1) (act m' b.2) else 1)
      (fun b s => mean_le_one _ fun r => hg _)
      (fun b m' h => by split_ifs; exacts [worthP_bad _ ((sh.bad _ _ _).2 h), le_rfl])
      (fun b m' Γ' h => by
        split_ifs with k
        exacts [ih b.1 h k, mean_le_one _ fun u => mean_le_one _ fun r => hg _])
    simp only [leftOf, mean_map, add_zero] at this
    simp only [worthP, lawWith, mean_bind, sh.step hs.1 hk c, mean_map]
    exact this.trans (le_of_eq (mean_congr _ fun r hr => if_pos (sh.kept hs.1 hk c r hr)))

theorem act_first (ω : Omega G) : act (Sim₀, Vault.first ω, Tape.first) (Aux.start : Aux G) = ((Sim₀, .start), Vault.first ω, Tape.first) := by
  have e : (fun rid => if (Aux.start : Aux G).spoiled rid then ((Vault.first ω).opened rid).or (some ((Vault.first ω).F.hid rid))
      else (Vault.first ω).opened rid) = (Vault.first ω).opened := funext fun _ => if_neg id
  unfold act mark
  rw [e]; rfl

theorem kept_first (ω : Omega G) : Kept X (Sim₀, Vault.first ω, Tape.first) (Aux.start : Aux G) :=
  ⟨fun _ h => h.elim, ⟨rfl, fun _ _ h => nomatch h⟩, fun _ h => h.elim⟩

theorem toMidP (sure : Sure X M) (sh : Shades y₀ X M) {α : Type} (p : Prog (Plus G) Plus.Ans α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (runReal y₀ X M p) (fun r => g r.1) ≤ mean (runMidP y₀ X M true p) fun r => if Bad X r.2.2 then 1 else g r.1 := by
  have free (ω : Omega G) (u : G.Table) : Matches X (Sim₀, Vault.first ω, Tape.first) Ghost.first u := fun _ _ _ h => nomatch h
  rw [runMidP, mean_bind, runReal, mean_bind]
  refine le_trans (le_of_eq ?_) (mean_mono _ fun ω _ =>
    (run_leP sure sh hg p ⟨Inv.first ω, Classical.arbitrary _, free ω _⟩ (kept_first ω)).trans (by rw [act_first]; rfl))
  simp only [post, given_all _ (free _)]
  exact (mean_glue fun t => mean (lawWith (plusReal y₀ X M) p ((realFirst t, Tape.first), .start)) fun r => g r.1).symm

theorem noFoulP (sure : Sure X M) (sh : Shades y₀ X M) {α : Type} (p : Prog (Plus G) Plus.Ans α) :
    ∀ r ∈ (runMidP y₀ X M true p).support, ¬ r.2.2.2.bad → ¬ r.2.2.1.foul := by
  intro r hr hb
  obtain ⟨ω, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  have := lawWith_inv (h := midP y₀ X M true)
    (Inv := fun s => ¬ s.2.2.bad → ∃ m Γ a, s = act m a ∧ Inv X M m Γ none ∧ Kept X m a)
    (fun c s hm r hr hb => by
      obtain ⟨m, Γ, a, rfl, hs, hk⟩ := hm fun h => hb ((midP_stays c s r hr).tape.bad h)
      rw [sh.step hs hk c] at hr
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨Γ', hs'⟩ := keepsP sure hs c w hw hb
      exact ⟨_, Γ', _, rfl, hs', sh.kept hs hk c w hw⟩) p
    (fun _ => ⟨_, _, _, (act_first ω).symm, Inv.first ω, kept_first ω⟩) r hr hb
  obtain ⟨m, Γ, a, e, hs, -⟩ := this
  rw [e]
  exact hs.base.fair

end RobustTools.Proof.Batch
