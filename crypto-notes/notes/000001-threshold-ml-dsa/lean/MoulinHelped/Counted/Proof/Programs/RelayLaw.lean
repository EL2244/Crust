import MoulinHelped.Counted.Proof.Programs.RelayLawStep
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Relay
open Classical Function Shared.Games Moulin.Proof MoulinHelped
open Common
open scoped ENNReal
variable {G : Setup} (k : Kit G) {α σ : Type} (h : (x : Move G) → σ → PMF (x.Reply × σ)) (φ : α × σ → ℝ≥0∞)

theorem below (x : Move G) {p : x.Reply → Prog _ (Two Move.Reply Cell.Ans) α} {p' : x.Reply → Prog _ (Two Move.Reply Even) α}
    {u T T'} (H : ∀ y u, mean h φ Cell.law (p y) u T = mean h φ ν' (p' y) u T') :
    mean h φ Cell.law (.ask (.inl x) p) u T = mean h φ ν' (.ask (.inl x) p') u T' :=
  (mean_below ..).trans ((congrArg _ (funext fun (r : _ × σ) => H r.1 r.2)).trans (mean_below ..).symm)
theorem serve_mean (A : Prog _ (Beneath G) α) : ∀ (s : HiddenStore G) (t : Shelf G) (u : σ) T T', View s t → Tabs (look s) t T T' →
    mean h φ Cell.law (A.serve (relay k α).host s >>= fun r => pure r.1) u T =
      mean h φ ν' (A.serve (relay' k α).host t >>= fun r => pure r.1) u T' := by
  induction A with
  | ret a => exact fun s t u T T' V g => (avg_pure _ _).trans (Eq.symm (avg_pure _ _))
  | draw q f ih =>
    exact fun s t u T T' V g => (mean_draw ..).trans
      ((congrArg _ (funext fun b => ih b s t u T T' V g)).trans (mean_draw ..).symm)
  | ask x f ih =>
    intro s t u T T' V g
    rcases x with (x | _ | _ | _ | _) | x
    · exact below h φ x fun y u => ih y s t u T T' V g
    · exact below h φ (.reply ..) fun y u => ih y s t u T T' V g
    · exact below h φ (.online (.next ..)) fun y u => ih y s t u T T' V g
    · exact below h φ (.online (.fastSign ..)) fun y u => ih y s t u T T' V g
    · exact below h φ (.online (.fastNext ..)) fun y u => ih y s t u T T' V g
    have e := mean_side h φ (ν := Cell.law) (fun r : x.Reply × HiddenStore G => (f r.1).serve (relay k α).host r.2 >>= fun r => pure r.1) u (s.answer k x) T
    have e' := mean_side h φ (ν := ν') (fun r : x.Reply × Shelf G => (f r.1).serve (relay' k α).host r.2 >>= fun r => pure r.1) u (t.answer k x) T'
    refine Eq.trans (congrArg (mean h φ _ · u T) (bind_bind _ _ _)) (e.trans (Eq.trans ?_
      (e'.symm.trans (congrArg (mean h φ _ · u T') (bind_bind _ _ _).symm))))
    refine answer_step V k x T T' _ _ g (fun _ => fills_mean h φ _ _) fun a a' U U' b => ?_
    rw [← b.1]; exact ih a.1 a.2 a'.2 u U U' b.2.1 b.2.2
theorem start_view (x : Party G → Dig) : View ({ seeds := x } : HiddenStore G) { seeds := x } :=
  ⟨rfl, rfl, fun _ => rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp, fun _ => rfl, by simp, fun _ => rfl, fun _ => rfl, by simp⟩
theorem law : RelayLaw k := fun α A σ h u => by
  have mean (φ : α × σ → ℝ≥0∞) : avg (lawWith h ((relay k α).run A ()) u) φ = avg (lawWith h ((relay' k α).run A ()) u) φ := by
    rw [Layer.run, Layer.run, avg_aside, avg_aside]
    refine (mean_draw h φ _ _ u).trans (Eq.trans ?_ (mean_draw h φ _ _ u).symm)
    exact congrArg _ (funext fun x => serve_mean k h φ _ _ _ u _ _ (start_view x)
      ⟨fun _ => rfl, fun _ => rfl, fun _ _ e => (nomatch e), fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ _ _ _ => rfl,
        fun _ _ _ _ => iff_of_true rfl rfl⟩)
  ext a
  have := mean fun b => Linking.Defer.mark (b ∈ ({a} : Set _))
  rw [Linking.Defer.avg_event, Linking.Defer.avg_event, PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at this
  exact this.symm
end MoulinHelped.Counted.Programs.Relay
