import SeedEngine.Specified.Proof.HopsJoin
import SeedEngine.Specified.Proof.ClockBase
import SeedEngine.Keyed.Proof.Top
/-! The claims on the real world from their steps. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open Keyed (answering mixed)
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type}

theorem toPlain_of (salts : RealSalts) (strings : RealStrings) (fit : RealFit) (hidden : HopsHidden)
    (ends : HopsEnds) (step : HopsStep) (values : ClockValues) (watch : WatchReal) (parts : ClockLayer) (keeps : ClockCounts) : ToPlain := by
  intro G _ Y S X hX C z hK hT ⟨short, hs, blind⟩ most hC I F α A N p m hA
  have hA' := keeps_more hA N.steps
  obtain ⟨Inv, hf, h₀⟩ := fit G Y S X short blind
  obtain ⟨e₁, -, -, -, counts⟩ := ends G Y S X I C F _ _ _ _ Inv short hf _ h₀ α A
  obtain ⟨c₁, -, c₃⟩ := counts N _ m hA'
  have a := salts G Y S X I C F α A N p m hA
  have b := (hidden G Y S C F z.most most α _ _ _ c₁ c₃).trans (hops_square (hopsKeys_touch z.most N _ m))
  have c := step G Y S X I C F _ _ _ _ Inv short z hf hs most _ h₀ α A N _ m hA'
  have d : statDist (hopsLowWorld X I C F (realCode S X) realMark realStage (.first (Classical.arbitrary _)) A)
      (behind X I C F (real X) A) ≤ G.readCost { N with hashes := N.hashes + p + N.steps } m z.δ z.apart :=
    statDist_bind_right _ fun ω _ => by
      have k := values G Y S X hX z.δ z.apart hK hT C hC α _ _ m (keeps G Y S X I C F ω α A N _ m hA')
      simp only [watch G X, ← Keyed.Proof.sameGame G X, ← parts G Y S X I C F ω, ← add_assoc] at k
      exact k
  rw [← strings, ← e₁] at b
  refine (statDist_triangle _ _ _).trans ((add_le_add a ((statDist_triangle _ _ _).trans (add_le_add b
    ((statDist_triangle _ _ _).trans (add_le_add c d))))).trans_eq ?_)
  rw [← hopsCost_add]
  ring

theorem realizesUnkeyed_of (toPlain : ToPlain) (fromPlain : FromPlain) (keeps : LayerKeeps) : RealizesUnkeyed := by
  intro G _ Y S X M C z h I F α A N p m hA
  have hX := Keyed.Proof.shaped_of_ok h.profile
  have a := toPlain G Y S X hX C z h.reads h.timed h.suffices' h.most h.plus I F α A N p m hA
  have b : statDist (behind X I C F (real X) A) (behind X I C F (Setting.ideal X M) A) ≤
      bound X { N with hashes := N.hashes + p + N.steps } z.k z.link :=
    statDist_bind_right _ fun ω _ => statDist_bind_right _ fun g _ =>
      SeedEngine.realizes G h.setting X M h.profile z.k z.link h.one h.rings h.linked α _ _ (keeps G Y S X I C F ω g α A N p m hA)
  have c := fromPlain G Y S X hX M C z h.suffices' h.most I F α A N p m hA
  rw [statDist_comm] at c
  refine (statDist_triangle _ _ _).trans ((add_le_add a ((statDist_triangle _ _ _).trans (add_le_add b c))).trans_eq ?_)
  simp only [price, layerCost]
  ring

theorem real_mixed (X : G.Profile) (I : Intake G) (C : Finset G.Sets) (F : S.short.Fn) (T : Finset G.KeyName) (A : S.Holder α) :
    keyed X I C F T A = Y.oracle.law (mixed F S.short.keyOf T (exposed X I C F A)) := by
  rw [(Keyed.Proof.mixed_eager F S.short.keyOf T (exposed X I C F A)).env_law]
  simp only [Env.law_sample_seq, keyed]
  refine congr (congrArg PMF.bind (Keyed.Proof.unif_irrel _ _ _ _)) (funext fun k => congrArg _ (funext fun r => ?_))
  refine congrArg (fun g => Y.oracle.law ((exposed X I C F A).via (answering g))) (funext fun l => ?_)
  split_ifs <;> rfl

/-- From keys to random functions, at exactly the sum of the terms. -/
theorem real_terms (X : G.Profile) (I : Intake G) (C : Finset G.Sets) (F : S.short.Fn) {T : Finset G.KeyName}
    (hT : T ⊆ hiddenKeys C) (A : S.Holder Prop) :
    (keyed X I C F T A True).toReal - (keyed X I C F (hiddenKeys C) A True).toReal = terms X I C F T A := by
  rw [real_mixed, real_mixed]
  refine (Keyed.Proof.eachKey _ _ _ _ _ _ Y.oracle F S.short.keyOf T (hiddenKeys C) (exposed X I C F A) hT).trans ?_
  exact sum_congr (by ext; simp only [mem_sdiff]) fun _ _ => rfl

theorem realizes_of (unkeyed : RealizesUnkeyed) : Realizes := by
  intro G _ Y S X M C z h I F T hT A N p m hA
  have d := (abs_apply_sub_le _ _ True).trans (unkeyed G Y S X M C z h I F Prop A N p m hA)
  refine (abs_sub_le _ (keyed X I C F (hiddenKeys C) A True).toReal _).trans ?_
  rw [real_terms X I C F hT]
  linarith

end SeedEngine.Specified.Proof
