import MoulinHelped.LateNames.Proof.CheckBase
/-! # Families of shifted tables under late names -/
open MoulinMajority.Check MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.LateNames
open MoulinMajority
open Classical Finset Shared.Games Moulin.Proof
open Common (mean Prog)
open Moulin.Base (mean_mono mean_le mean_map mean_sum mean_const)
open scoped ENNReal
variable {G : Setup} {α : Type} {ρ : Task G → Plan} {U : Above G} {aim : Aim G} {I : SessionId G} {v : ℕ} {X : Type}
  [Fintype X] [AddCommGroup X] {D : X → Table G}

theorem family_of (hG : G.Ok) (hρ : Fitting ρ) {N : ℕ}
    (steps : ∀ (w : World G) (s : U.σ) (x : Move G), Stop.InFamily ρ I v D w → Stop.StepOk ρ aim I v D N w s x)
    (A : Prog (Move G) Move.Reply α) : ∀ (w : World G) (s : U.σ), Stop.InFamily ρ I v D w →
      ∑ δ, Stop.reach (hostAt ρ U aim) (fun z => z.1.Hit ρ I v) A (w.bump I (D δ), s) ≤ N := by
  have keepS : ∀ (x : Move G) (z : World G × U.σ), z.1.Sane ρ →
      ∀ r ∈ (hostAt ρ U aim x z).support, r.2.1.Sane ρ :=
    fun x z hz r hr => (stays_late hG hρ x z hz r hr).1
  have noHit : ∀ (w : World G), (∀ a, ¬ w.Lister ρ I v a) → ∀ δ, ¬ (w.bump I (D δ)).Hit ρ I v := by
    rintro w hl δ ⟨⟨a, ha⟩, -⟩
    exact hl a ha
  have zero : ∀ (A' : Prog (Move G) Move.Reply α) (z : World G × U.σ), z.1.Sane ρ → z.1.Safe ρ I v →
      Stop.reach (hostAt ρ U aim) (fun z => z.1.Hit ρ I v) A' z = 0 := fun A' z hz hs =>
    Stop.reach_zero (Inv := fun z : World G × U.σ => z.1.Sane ρ ∧ z.1.Safe ρ I v)
      (fun x z hz r hr => ⟨keepS x z hz.1 r hr,
        (stays_late hG hρ x z hz.1 r hr).2.1 I v hz.2⟩)
      (fun z hz h => h.2 hz.2) A' z ⟨hz, hs⟩
  induction A with
  | ret a =>
    intro w s hw
    refine (Finset.sum_eq_zero fun δ _ => ?_).le.trans zero_le
    exact if_neg (noHit w hw.2.2.2 δ)
  | draw p k ih =>
    intro w s hw
    show ∑ δ, mean p (fun b => Stop.reach (hostAt ρ U aim) (fun z => z.1.Hit ρ I v) (k b) (w.bump I (D δ), s)) ≤ N
    rw [← mean_sum]
    exact mean_le p fun b _ => ih b w s hw
  | ask x k ih =>
    intro w s hw
    have e : ∀ δ, Stop.reach (hostAt ρ U aim) (fun z => z.1.Hit ρ I v) (.ask x k) (w.bump I (D δ), s) =
        mean (hostAt ρ U aim x (w.bump I (D δ), s))
          fun r => Stop.reach (hostAt ρ U aim) (fun z => z.1.Hit ρ I v) (k r.1) r.2 :=
      fun δ => if_neg (noHit w hw.2.2.2 δ)
    simp only [e]
    have st := steps (w.late ρ x) s x (inFamily_late hw)
    have at' (δ) : Stop.host ρ U aim x ((w.late ρ x).bump I (D δ), s) = hostAt ρ U aim x (w.bump I (D δ), s) := by rw [← late_bump]; rfl
    simp only [Stop.StepOk, at', show Stop.host ρ U aim x (w.late ρ x, s) = hostAt ρ U aim x (w, s) from rfl] at st
    rcases st with ⟨hmap, hnl⟩ | hsafe | ⟨c, B, hB, hbad⟩
    · simp only [hmap, mean_map]
      rw [← mean_sum]
      refine mean_le _ fun r hr => ih r.1 r.2.1 r.2.2 ⟨keepS x (w, s) hw.1 r hr, fun δ => ?_, ?_, hnl r hr⟩
      · have hr' : (r.1, r.2.1.bump I (D δ), r.2.2) ∈ (hostAt ρ U aim x (w.bump I (D δ), s)).support := by
          rw [hmap δ, PMF.mem_support_map_iff]
          exact ⟨r, hr, rfl⟩
        exact keepS x _ (hw.2.1 δ) _ hr'
      · obtain ⟨m, hm⟩ := (stays_late hG hρ x (w, s) hw.1 r hr).2.2.2
        rw [← hm]
        exact Stop.lookup_isSome_append hw.2.2.1
    · refine (Finset.sum_eq_zero fun δ _ => ?_).le.trans zero_le
      exact le_antisymm (mean_le _ fun r hr => (zero _ _ (keepS x _ (hw.2.1 δ) r hr) (hsafe δ r hr)).le) zero_le
    · calc ∑ δ, mean (hostAt ρ U aim x (w.bump I (D δ), s))
              (fun r => Stop.reach (hostAt ρ U aim) (fun z => z.1.Hit ρ I v) (k r.1) r.2)
          ≤ ∑ δ : X, if c + δ ∈ B then (1 : ℝ≥0∞) else 0 := Finset.sum_le_sum fun δ _ => mean_le _ fun r hr => by
            by_cases hs : r.2.1.Safe ρ I v
            · rw [zero _ _ (keepS x _ (hw.2.1 δ) r hr) hs]
              exact zero_le
            · rw [if_pos (hbad δ r hr hs)]
              exact Stop.reach_le_one _ _
        _ = #B := Stop.sum_shift_mem c B
        _ ≤ N := by exact_mod_cast hB
def FamilyP : Prop := ∀ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G) (v : ℕ)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → v < 3 → Stop.ShiftOk I.1 false shift →
  ∀ (A : Prog (Move G) Move.Reply α) (w : World G) (s : U.σ),
    (∀ δ : Kp, (w.bump I (shift (Stop.spike (ρ I.1) v (δ, 0)))).Sane ρ) → (w.tables.lookup I).isSome →
    (∀ a, ¬ w.Lister ρ I v a) → ∑ δ : Kp, Stop.reach (hostAt ρ U aim) (fun z => z.1.Hit ρ I v) A
      (w.bump I (shift (Stop.spike (ρ I.1) v (δ, 0))), s) ≤ Stop.roots (ρ I.1) v
def FamilyQ : Prop := ∀ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → Stop.ShiftOk I.1 false shift →
  ∀ (A : Prog (Move G) Move.Reply α) (w : World G) (s : U.σ),
    (∀ δ : Kq, (w.bump I (shift (Stop.spike (ρ I.1) 3 (0, δ)))).Sane ρ) → (w.tables.lookup I).isSome →
    (∀ a, ¬ w.Lister ρ I 3 a) → ∑ δ : Kq, Stop.reach (hostAt ρ U aim) (fun z => z.1.Hit ρ I 3) A
      (w.bump I (shift (Stop.spike (ρ I.1) 3 (0, δ))), s) ≤ Stop.roots (ρ I.1) 3
theorem familyP : FamilyP := by
  intro G α ρ U aim I v shift hG hρ hI hk0 hv hs A w s hb hl hn
  by_cases hn' : I.1.receivers = ∅
  swap
  · refine (Finset.sum_eq_zero fun δ _ => ?_).le.trans zero_le
    exact Stop.reach_zero (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun z _ h => hn' h.1.choose_spec.1) A _ trivial
  have h0 : w.bump I (shift (Stop.spike (ρ I.1) v (0, 0))) = w := by
    rw [Stop.spike_zero, LinearMap.map_zero, World.bump_zero]
  exact family_of hG hρ (fun w s x hw => Stop.stepsP keeps G ρ U aim I v shift hG hρ hI hk0 hv hs hn' w s x hw) A w s
    ⟨(congrArg (fun w' : World G => w'.Sane ρ) h0).mp (hb 0), hb, hl, hn⟩
theorem familyQ : FamilyQ := by
  intro G α ρ U aim I shift hG hρ hI hk0 hs A w s hb hl hn
  by_cases hn' : I.1.receivers = ∅
  swap
  · refine (Finset.sum_eq_zero fun δ _ => ?_).le.trans zero_le
    exact Stop.reach_zero (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun z _ h => hn' h.1.choose_spec.1) A _ trivial
  have h0 : w.bump I (shift (Stop.spike (ρ I.1) 3 (0, 0))) = w := by
    rw [Stop.spike_zero, LinearMap.map_zero, World.bump_zero]
  exact family_of hG hρ (fun w s x hw => Stop.stepsQ keeps G ρ U aim I shift hG hρ hI hk0 hs hn' w s x hw) A w s
    ⟨(congrArg (fun w' : World G => w'.Sane ρ) h0).mp (hb 0), hb, hl, hn⟩
open Halt in
theorem familyPacked {N : ℕ} {shift : Vals →ₗ[Twin] Table G} {e : X → Vals} (st : Stages) (hG : G.Ok) (hρ : Fitting ρ) (hk : I.1.slots ≠ 0)
    (hs : KeptShift I.1 shift) (he : ∀ δ, Hidden I.1 v (e δ)) {w : World G} (s : U.σ) (fly : BlindFly) (reads : BadReads) (h0 : e 0 = 0)
    (few : ∀ x γ, Test I.1 γ 3 → ∃ (c : X) (B : Finset X), #B ≤ N ∧ ∀ δ, Halt.Bad I.1 (Halt.moved I.1 x (e δ)) γ v → c + δ ∈ B)
    (A : Prog (Move G) Move.Reply α) (hb : ∀ δ, (w.bump I (shift (e δ))).Sane ρ) (hl : (w.tables.lookup I).isSome)
    (hn : ∀ a, ¬ w.Lister ρ I v a) :
    ∑ δ, Check.Stop.reach (hostAt ρ U aim) (fun z => z.1.Hit ρ I v) A (w.bump I (shift (e δ)), s) ≤ N := by
  have sane : w.Sane ρ := by have := hb 0; rwa [h0, LinearMap.map_zero, World.bump_zero] at this
  refine family_of hG hρ (fun w s x hw => ?_) A w s ⟨sane, hb, hl, hn⟩
  cases x with
  | start j t => exact Stop.stepOk_start w s j t hw
  | abort c => exact Stop.stepOk_stop keeps hG hρ w s c hw
  | look => exact Stop.stepOk_look w s hw
  | online y => exact Stop.stepOk_after w s y hw
  | reply c r p =>
    rcases hc : w.runs[c]? with _ | a
    · exact Stop.stepOk_reply_none w s c r p hw hc
    by_cases hr : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I
    swap
    · exact Stop.stepOk_reply_off keeps hG hρ w s c r p a hw hc hr
    by_cases hd : w.DeadAt I
    · exact Stop.stepOk_dead keeps hG hρ w s _ hw hd
    by_cases hco : Stop.Comes ρ w I v a r p
    · exact reply_first keeps st hG hρ hk hs he s hw hc hr reads hd hco few
    · exact reply_blind keeps st hG hρ hk hs he s hw hc hr fly hco
end MoulinHelped.LateNames
