-- Counterpart under static corruption: `MoulinMajority.Proof.PostReplyA`.
import MoulinMajority.Adaptive.Static.Proof.PostForms
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {k : ℕ} {f₁ f₂ : First U} {w : World G} {s : U.σ}

theorem take_putRun (ω : Draw G) (a : PrepRun G) (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G) (p : Private G) :
    (w.putRun k ω a).take tags apart r p = a.take tags apart r p := by
  simp only [Run.take, putRun_wait, putRun_log, putRun_seat, putRun_dg]
theorem hears_put (ω : Draw G) (c : ℕ) (r : Broadcast G) (p : Private G) : (w.put k ω).hears c r p = w.hears c r p := by
  simp only [World.hears, post_put_get, put_length, put_tags]
  cases w.runs[c]? with
  | none => rfl
  | some a => simp [take_putRun, put_apart, apart_putRun]
theorem heard_putRun (ω : Draw G) (a : PrepRun G) (r : Broadcast G) (p : Private G) (v : ℕ → Pair) :
    heard (w.putRun k ω a) r p v = heard a r p v := by
  simp only [heard, putRun_dg, putRun_seat, putRun_own1, putRun_log, putRun_kept]
theorem form_reply_none {c : ℕ} {r : Broadcast G} {p : Private G} (h : w.hears c r p = none) :
    Nonempty (MoveForm ρ U k f₁ f₂ (.reply c r p) w s) := by
  refine ⟨⟨Unit, .pure (), fun _ _ => .quiet, fun _ _ => w, fun _ => s, fun ω _ => ?_, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  have e (f : First U) : step ρ ((withFirst ρ f).given k ω) (.reply c r p) (w.put k ω, s) = PMF.pure (.quiet, w.put k ω, s) := by
    have hn : (w.put k ω).hears c r p = none := by rwa [hears_put]
    simp only [step, run_eq, answer_reply_none ρ _ _ hn, post_run_pure, PMF.pure_map]
  exact ⟨by rw [e, PMF.pure_map], by rw [e, PMF.pure_map]⟩
theorem form_reply_word {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} {x : Response G} (hc : w.runs[c]? = some a)
    (h : w.hears c r p = some (.inl x)) : Nonempty (MoveForm ρ U k f₁ f₂ (.reply c r p) w s) := by
  refine ⟨⟨Unit, .pure (), fun _ _ => x, fun _ _ => { w with runs := w.runs.set c { a with wait := none } }, fun _ => s,
    fun ω _ => ?_, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  have e (f : First U) : step ρ ((withFirst ρ f).given k ω) (.reply c r p) (w.put k ω, s) =
      PMF.pure (x, ({ w with runs := w.runs.set c { a with wait := none } } : World G).put k ω, s) := by
    have hc' : (w.put k ω).runs[c]? = some (w.putRun k ω a) := by rw [post_put_get, hc]; rfl
    have hn : (w.put k ω).hears c r p = some (.inl x) := by rwa [hears_put]
    simp only [step, run_eq, answer_reply_word ρ _ _ hc' hn, post_run_pure, PMF.pure_map, put_unwait]
  exact ⟨by rw [e, PMF.pure_map], by rw [e, PMF.pure_map]⟩
end MoulinMajority.Adaptive
