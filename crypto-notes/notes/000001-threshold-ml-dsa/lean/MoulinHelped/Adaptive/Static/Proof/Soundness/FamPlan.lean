-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.FamPlan`.
import MoulinHelped.Adaptive.Static.Proof.Invariants.Grow
import MoulinHelped.Adaptive.Static.Proof.PostPlan
import MoulinHelped.Adaptive.Static.Proof.Soundness.RarePlan
open Common MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
open Common (mean)
open Moulin.Base (mean_mono mean_le mean_map mean_sum mean_const)
open scoped ENNReal
variable {G : Setup} {α : Type} (ρ : Task G → Plan) {U : Above G} (aim : Aim G) (I : SessionId G) (v : ℕ) {X : Type}
  [Fintype X] [AddCommGroup X] (D : X → Table G)

def Stop.InFamily (w : World G) : Prop :=
  w.Sane ρ ∧ (∀ δ, (w.bump I (D δ)).Sane ρ) ∧ (w.tables.lookup I).isSome ∧ ∀ a, ¬ w.Lister ρ I v a
def Stop.StepOk (N : ℕ) (w : World G) (s : U.σ) (x : Move G) : Prop :=
  ((∀ δ, Stop.host ρ U aim x (w.bump I (D δ), s) =
      (Stop.host ρ U aim x (w, s)).map fun r => (r.1, r.2.1.bump I (D δ), r.2.2)) ∧
    ∀ r ∈ (Stop.host ρ U aim x (w, s)).support, ∀ a, ¬ r.2.1.Lister ρ I v a) ∨
  (∀ δ, ∀ r ∈ (Stop.host ρ U aim x (w.bump I (D δ), s)).support, r.2.1.Safe ρ I v) ∨
  ∃ (c : X) (B : Finset X), #B ≤ N ∧
    ∀ δ, ∀ r ∈ (Stop.host ρ U aim x (w.bump I (D δ), s)).support, ¬ r.2.1.Safe ρ I v → c + δ ∈ B

theorem World.bump_zero (w : World G) (I : SessionId G) : w.bump I 0 = w := by
  cases w
  simp [World.bump]
theorem Stop.spike_zero (P : Plan) (v : ℕ) : Stop.spike P v (0, 0) = 0 := by
  funext n
  simp [Stop.spike, MoulinMajority.narrow, Moulin.Engine.nth]
theorem Stop.lookup_isSome_append {l m : List (SessionId G × Table G)} {J : SessionId G} (h : (l.lookup J).isSome) :
    ((m ++ l).lookup J).isSome := by
  induction m with
  | nil => simpa using h
  | cons y m ih =>
    obtain ⟨k, b⟩ := y
    simp only [List.cons_append, List.lookup]
    split <;> simp_all
theorem Stop.sum_shift_mem (c : X) (B : Finset X) :
    (∑ δ : X, if c + δ ∈ B then (1 : ℝ≥0∞) else 0) = #B := by
  rw [Fintype.sum_equiv (Equiv.addLeft c) (fun δ => if c + δ ∈ B then (1 : ℝ≥0∞) else 0)
    (fun δ => if δ ∈ B then (1 : ℝ≥0∞) else 0) (fun δ => rfl), Finset.sum_boole]
  simp

variable {ρ aim I v D}
theorem Stop.family_of (keeps : Keeps) (stays : Stop.Stays) (hG : G.Ok) (hρ : Fitting ρ) {N : ℕ}
    (steps : ∀ (w : World G) (s : U.σ) (x : Move G), Stop.InFamily ρ I v D w → Stop.StepOk ρ aim I v D N w s x)
    (A : Prog (Move G) Move.Reply α) : ∀ (w : World G) (s : U.σ), Stop.InFamily ρ I v D w →
      ∑ δ, Stop.reach (Stop.host ρ U aim) (fun z => z.1.Hit ρ I v) A (w.bump I (D δ), s) ≤ N := by
  have hK := keeps G ρ hG hρ
  have keepS : ∀ (x : Move G) (z : World G × U.σ), z.1.Sane ρ →
      ∀ r ∈ (Stop.host ρ U aim x z).support, r.2.1.Sane ρ :=
    fun x z hz r hr => hK.2.1 x z.1 (r.1, r.2.1) hz (hK.2.2 U _ x z r hr)
  have noHit : ∀ (w : World G), (∀ a, ¬ w.Lister ρ I v a) → ∀ δ, ¬ (w.bump I (D δ)).Hit ρ I v := by
    rintro w hl δ ⟨⟨a, ha⟩, -⟩
    exact hl a ha
  have zero : ∀ (A' : Prog (Move G) Move.Reply α) (z : World G × U.σ), z.1.Sane ρ → z.1.Safe ρ I v →
      Stop.reach (Stop.host ρ U aim) (fun z => z.1.Hit ρ I v) A' z = 0 := fun A' z hz hs =>
    Stop.reach_zero (Inv := fun z : World G × U.σ => z.1.Sane ρ ∧ z.1.Safe ρ I v)
      (fun x z hz r hr => ⟨keepS x z hz.1 r hr,
        (stays G ρ x z.1 (r.1, r.2.1) I v hG hρ hz.1 (hK.2.2 U _ x z r hr)).1 hz.2⟩)
      (fun z hz h => h.2 hz.2) A' z ⟨hz, hs⟩
  induction A with
  | ret a =>
    intro w s hw
    refine (Finset.sum_eq_zero fun δ _ => ?_).le.trans zero_le
    exact if_neg (noHit w hw.2.2.2 δ)
  | draw p k ih =>
    intro w s hw
    show ∑ δ, mean p (fun b => Stop.reach (Stop.host ρ U aim) (fun z => z.1.Hit ρ I v) (k b) (w.bump I (D δ), s)) ≤ N
    rw [← mean_sum]
    exact mean_le p fun b _ => ih b w s hw
  | ask x k ih =>
    intro w s hw
    have e : ∀ δ, Stop.reach (Stop.host ρ U aim) (fun z => z.1.Hit ρ I v) (.ask x k) (w.bump I (D δ), s) =
        mean (Stop.host ρ U aim x (w.bump I (D δ), s))
          fun r => Stop.reach (Stop.host ρ U aim) (fun z => z.1.Hit ρ I v) (k r.1) r.2 :=
      fun δ => if_neg (noHit w hw.2.2.2 δ)
    simp only [e]
    rcases steps w s x hw with ⟨hmap, hnl⟩ | hsafe | ⟨c, B, hB, hbad⟩
    · simp only [hmap, mean_map]
      rw [← mean_sum]
      refine mean_le _ fun r hr => ih r.1 r.2.1 r.2.2 ⟨keepS x (w, s) hw.1 r hr, fun δ => ?_, ?_, hnl r hr⟩
      · have hr' : (r.1, r.2.1.bump I (D δ), r.2.2) ∈ (Stop.host ρ U aim x (w.bump I (D δ), s)).support := by
          rw [hmap δ, PMF.mem_support_map_iff]
          exact ⟨r, hr, rfl⟩
        exact keepS x _ (hw.2.1 δ) _ hr'
      · obtain ⟨m, hm⟩ := (grows_move hG hρ hw.1 (hK.2.2 U _ x (w, s) r hr)).tables
        rw [← hm]
        exact Stop.lookup_isSome_append hw.2.2.1
    · refine (Finset.sum_eq_zero fun δ _ => ?_).le.trans zero_le
      exact le_antisymm (mean_le _ fun r hr => (zero _ _ (keepS x _ (hw.2.1 δ) r hr) (hsafe δ r hr)).le) zero_le
    · calc ∑ δ, mean (Stop.host ρ U aim x (w.bump I (D δ), s))
              (fun r => Stop.reach (Stop.host ρ U aim) (fun z => z.1.Hit ρ I v) (k r.1) r.2)
          ≤ ∑ δ : X, if c + δ ∈ B then (1 : ℝ≥0∞) else 0 := Finset.sum_le_sum fun δ _ => mean_le _ fun r hr => by
            by_cases hs : r.2.1.Safe ρ I v
            · rw [zero _ _ (keepS x _ (hw.2.1 δ) r hr) hs]
              exact zero_le
            · rw [if_pos (hbad δ r hr hs)]
              exact Stop.reach_le_one _ _
        _ = #B := Stop.sum_shift_mem c B
        _ ≤ N := by exact_mod_cast hB
end MoulinHelped.Adaptive
