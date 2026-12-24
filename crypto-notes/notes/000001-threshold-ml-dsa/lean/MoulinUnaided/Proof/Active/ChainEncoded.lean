import MoulinUnaided.Proof.Active.ChainTop
import Common.Channels.Proof.Digests
/-! # Encoded contexts differ from whole ones on a collision alone -/
noncomputable section
namespace MoulinUnaided.Crossed
open Classical Function Common Common.Channels Suite

theorem encodes (many : ManyKeys) : Encodes := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E W G enc x₀ h B
  obtain rfl : F₀ = fun k x => G k (enc x) := funext₂ h
  have one : prfMany E G (encoded enc B) = oneKey E G (encoded enc B) σ.n := by
    rw [many _ _ _ _ _ _ _ _ _ _ (WireKeys.handles_all _ ∅), Fintype.card_fin]; rfl
  generalize B = B at one ⊢
  have keys : (encoded enc B).serve (underKeys G) (fun _ => none) = B.serve (underKeys fun k x => G k (enc x)) fun _ => none := by
    rw [encoded, serve_via]
    exact congrArg (B.serve · _) (funext₂ fun y T => by cases y <;> exact serve_call ..)
  have clash : E.Pr (aside (fun _ => unif K) (encoded enc B)) ≤ E.Pr (aside (fun _ => unif K) B) +
      collision E (fun x => pure (enc x)) (toTwins enc B x₀) := by
    let f (y : Fin σ.n × _) := (y.1, enc y.2)
    rw [show encoded enc B = B.via (Channels.through f) from congrArg B.via (funext fun y => by cases y <;> rfl), collision,
      Env.pr_eq_mean, Env.pr_eq_mean, Env.pr_eq_mean]
    refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
    rw [← mean_add]
    refine mean_mono _ fun s _ => (through_le E f B s).trans ((mean_ind_or_le _ _ _).trans (add_le_add ?_ ?_))
    · rw [aside, mean_lawWith_map]
    simp only [toTwins, bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
    refine mean_mono _ fun r _ => ind_mono ?_
    rintro ⟨⟨a, x⟩, ⟨a', x'⟩, hx, hx', ne, c⟩
    obtain ⟨rfl, c⟩ := Prod.mk.inj c
    have ex : ∃ y : _ × _, (∃ a, r.1.2 (a, y.1) ≠ none ∧ r.1.2 (a, y.2) ≠ none) ∧ y.1 ≠ y.2 ∧ enc y.1 = enc y.2 :=
      ⟨(x, x'), ⟨a, hx, hx'⟩, fun e => ne (congrArg (a, ·) e), c⟩
    rw [dif_pos ex]
    exact ex.choose_spec.2
  rw [← one, prfMany, prfMany, keys]
  linarith
end MoulinUnaided.Crossed
