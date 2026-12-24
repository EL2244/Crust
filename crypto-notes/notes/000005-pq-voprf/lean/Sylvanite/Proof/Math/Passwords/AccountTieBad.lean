import Sylvanite.Proof.Math.Passwords.AccountTieKit
import Sylvanite.Proof.Math.Passwords.WebTie
/-! From couplings of steps to a bound on the games. -/
open ENNReal
namespace Sylvanite.Pw.Account
open Final Final.Model Harden Web Ind
open Sylvanite.Comp hiding pure
variable {Leak : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak) (hard) (shape : Bytes → Option Shape) {b : Bool}

theorem close_bad (N : M.Slices) {G RG} (F : Front More More.Ans G RG) {g : Game G RG Bool} {s₀}
    (R : g.σ S.CK S.St S.SK → F.ω → Rear S.CK S.St → Prop) (hi : g.init = pure s₀) (h₀ : R s₀ F.init {})
    (ht : ∀ n s, g.tick (K := S.CK) (St := S.St) (SK := S.SK) n s = s)
    (hj : ∀ a s, g.judge (K := S.CK) (St := S.St) (SK := S.SK) a s = a)
    (step : ∀ O q s w t, R s w t → Cp (fun q l => (world S hard q l).eval O) shape (g.step q s)
      ((F.step q w).sim (Rear.step shape b) t) fun o o' => o.1 = o'.1.1 ∧ R o.2 o'.1.2 o'.2)
    (A : Adv M Leak _ _ Bool) :
    adv (g.play S hard A) ((mild shape b).play S hard (F.adv A)) ≤ (mildSlip shape b).play S hard (F.adv A) true := by
  let G' := (mild shape b).through F
  let c := A.sim (G'.handle (M := M) S hard) ((F.init, {}), [])
  have e₁ : (mild shape b).play S hard (F.adv A) = (M.run c).map (·.1) := by
    rw [← play_through, Game.play_eq, ← run_map']; rfl
  have e₂ : (mildSlip shape b).play S hard (F.adv A) = (M.run c).map (·.2.1.2.bad shape) := by
    have : ((mildSlip shape b).through F).handle (M := M) S hard = G'.handle S hard := by
      funext q; rcases q with _ | _ | _ <;> rfl
    rw [← play_through, Game.play_eq, ← run_map', this]; rfl
  have e₀ : g.play S hard A = (M.run (A.sim (g.handle (M := M) S hard) (s₀, []))).map (·.1) := by
    rw [Game.play_eq, ← run_map', hi]; simp only [hj]; rfl
  rw [e₀, e₁, e₂, ← pr_true_eq]
  refine adv_le_of_close (Close.of_le fun E => ?_)
  rw [Privacy.Pr_map, Privacy.Pr_map, Privacy.Pr_map]
  refine le_trans ?_ (Privacy.Pr_or _ _ _)
  rw [← N.mean, ← N.mean]
  refine MeasureTheory.lintegral_mono fun O => ?_
  have hM := N.fixed O
  refine (Lift.pr_le (Φ := fun o o' => o'.2.1.2.bad shape ∨ o.1 = o'.1) (ε := 0) (run_lift_of fun t => ?_)
    fun _ _ x y => x.symm.imp_left fun e => by rw [← e]; exact y).trans_eq (add_zero _)
  simp only [c, run_sim]
  have hn {α} (x : Comp Bytes H α) (t) : Comp.run (N.step O) (hon (M := M) x) t = (x.eval O).map (·, t) := hM.hon x t
  refine Lift.map_iff ((run_until_bad (fun x y => R x.1.1 y.1.1.1 y.1.1.2 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2) (fun _ => False)
    (fun y => y.1.1.2.bad shape) nofun ?_ ?_ A ⟨h₀, rfl, rfl⟩).mono (fun _ _ x => (x.resolve_left id).imp_right (·.1)) le_rfl)
  · rintro (q | q | q) ⟨⟨⟨w, s⟩, l⟩, t⟩ x o ho <;>
      simp only [compose, Game.handle, run_map, run_ask, hn, eval_map, eval_sim, PMF.map_comp, PMF.mem_support_map_iff] at ho <;>
      obtain ⟨a, ha, rfl⟩ := ho
    · exact x
    · exact Sure.map (P := fun o : _ × _ × Rear _ _ => o.2.2.bad shape) (bad_sim (b := b) (F.step q w) s x) l a ha
    · cases (PMF.mem_support_pure_iff _ _).1 ha; exact x
  · rintro (q | q | q) ⟨⟨s, l⟩, t⟩ ⟨⟨⟨w, s'⟩, _⟩, _⟩ ⟨x, rfl, rfl⟩ - - <;>
      simp only [compose, Game.handle, run_map, run_ask, hn, eval_map, eval_sim, PMF.map_comp]
    · exact Lift.of_map _ _ _ fun _ _ => .inr (.inr ⟨rfl, by rw [Function.comp_apply, ht]; exact x, rfl, rfl⟩)
    · simp only [G', Game.through, run_map, PMF.map_comp]
      exact Lift.map_iff ((step O q s w s' x l).mono (fun _ _ y => .inr (y.imp_right fun y => ⟨y.1.1, y.1.2, y.2, rfl⟩)) le_rfl)
    · exact Lift.map_iff (Lift.pure (.inr (.inr ⟨rfl, x, rfl, rfl⟩)))

end Sylvanite.Pw.Account
