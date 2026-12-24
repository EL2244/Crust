import MoulinCores.Witness.Engine.Runs.MailSigns

/-! # Coins that meet no node under one reading -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Function Classical SeedEngine
open SeedEngine.Setting hiding w B A E K F top deep star θ
open SeedEngine.Proof.Honest (mean_meets)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {m : ℕ}

/-- **The premise on coins of `SignsWhenOnEngine` can be met.** If the rules are in bounds with residue fields of 16 or more elements and all layouts read coins
alike, some function for the engine's hash gives coins that meet no node, for all three programs and all digests. -/
theorem misses_met (c : p.Crew) (J : Joined X m) (hm : 16 ≤ m) (most : 0 < F.most) (one : ∀ o o', (X.layout o).coins = (X.layout o').coins) :
    ∃ hash, ∀ k g d, Misses X c hash k g d := by
  let g₀ : F.Dg := Classical.arbitrary _
  let o := order c .kits g₀ fun _ => g₀
  have fair : (o.program' (X.layout o)).Fair := (J.rules o most).2.2.2.2.2.2.2.2.2.2
  have off (r : (F.setting ∅ C').Rg) : ∃ x : ((F.setting ∅ C').ring r).Λ, ¬ Meets ((F.setting ∅ C').ring r).node x := by
    by_contra! all
    have := mean_meets fair 0 r
    rw [mean_congr _ fun x _ => ind_pos (all _), mean_const] at this
    have k : (16 : ENNReal) ≤ residues ((F.setting ∅ C').ring r).Λ := by exact_mod_cast hm.trans (J.fields.2 r)
    exact absurd (this.trans (ENNReal.div_le_div_left k _)) (not_le.2 (by rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num))
  choose x hx using off
  have onto (r) : ∃ u, (X.layout o).coins r u = fun r => (0, x r) := by
    have all : (fun r => (0, x r)) ∈ (unif (F.setting ∅ C').Coins).support := PMF.mem_support_uniformOfFintype _
    rw [← fair.1 r] at all
    exact ((PMF.mem_support_map_iff ..).1 all).imp fun _ h => h.2
  choose u hu using onto
  exact ⟨fun | .chain r d _ => (d, u r) | z => (Setting.Hash.law _ z).support_nonempty.some, fun k g d r _ ⟨i, _, _, _, z⟩ => hx i (by
    dsimp only at z
    rwa [one _ o, hu] at z)⟩

end MoulinCores.Run.Honest
