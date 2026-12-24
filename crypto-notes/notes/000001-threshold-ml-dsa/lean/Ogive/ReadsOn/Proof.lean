import Ogive.ReadsOn.Statement
import Ogive.Proof.Shared.CallsThree
import Fips204.ReadsOn.Proof.Tools
noncomputable section
namespace Ogive.ReadsOn
open Classical Common Common.Hop _root_.ReadsOn Three Logic

theorem step : ReadsOn.Step := by
  intro Γ new A v n hv hn
  have own := (owns _ _ _ _ _ _ _ _ (game new) Sum.isLeft (onSide hash.isH) A n hn).1 (fun s => s.2.2.Short) 1024 ⟨fun _ => ?_, ?_, ?_⟩
  · refine within_gains (Γ := game new) hash ?_ hv own le_rfl
    rintro (z | m) s hx
    · rcases z with y | x | x
      · exact ⟨.ask (.inr (.inl y)) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      · exact ⟨.ask (.inr (.inr (.inl x))) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      · by_cases k : x.Known
        · refine ⟨.ask (.inr (.inr (.inr x))) fun r => .ret (some r), ?_, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
          show lower ((·, s) <$> ite _ _ _) = _
          rw [if_pos k]; rfl
        · refine ⟨.ret none, ?_, fun _ => trivial⟩
          show lower ((·, s) <$> ite _ _ _) = _
          rw [if_neg k]; rfl
    · cases hx
  · exact spends_lowered fun _ _ _ _ => short_start
  · rintro (z | m) ⟨a, x, σ⟩ hx i
    · exact absurd rfl hx
    · have u := onMap (f := fun r : m.Reply × State Γ => (r.1, a, x, r.2)) (P' := fun y => State.Short y.2.2.2) (uses_move weighs_fips a x m i)
      exact spends_lowered (spends_of u.1.law u.2)
  · rintro o ⟨a, x, σ⟩ _
    refine calls_lowered ?_
    dsimp only
    cases σ.key
    exacts [trivial, Law.calls_mono (uses_wins ..).1.law (by norm_num)]
theorem lead_of (h : Three.Unforgeable) : Lead := fun Γ κ δ f e A q n c =>
  (step Γ _ A _ n ((meets _ _ _ _ Sum.isLeft).1 A q c.1) c.2).mono (add_le_add (h Γ κ δ f e A q n c) (counted_one _ _).le)
end Ogive.ReadsOn
