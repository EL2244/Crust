import AllLive.Proof.Sessions.Factor
/-! # Factors: pads are read by their digests, at the price of Small range -/
noncomputable section
namespace AllLive.Proof.Fac
open Classical Common Common.Hop Common.SmallRange Function
open Finset hiding image
open Par
variable {G : Setting}

theorem calls_lifted (c) (z : Low G) : Law.Calls c (lifted z) (1 * true.toNat) := by
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> first | exact calls_map _ (calls_one _) | exact calls_one _
  all_goals first | exact calls_one _ | exact calls_pure _

theorem _root_.AllLive.Proof.factors : Factors := fun G A _ _ v M hv hM σ => by
  have few := few_redrawn (G := G) false false
  have pr : (toFactor σ).Profile isOra (fun _ => true) (max · 1) := fun x s o => by
    rcases x with (y | x) | x
    · exact ⟨(call (Low.f y)).via lifted, Common.via_map _ _ _, fun k => ⟨le_max_right _ _, fun _ => trivial⟩⟩
    · refine ⟨((red G).h s.1 s.2.2.written x).via lifted, Common.via_map _ _ _, fun k => ?_⟩
      simp only [red, redrawn, early, tokened]
      cases x with
      | commit gid j sd =>
        simp only [reads]
        cases s.2.2.written (gid, j, sd) with
        | none => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
        | some v => trivial
      | commitPad gid j sd k' =>
        simp only [reads]
        cases s.2.2.written (gid, j, sd) with
        | none => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
        | some v => trivial
      | expandA rho =>
        simp only [reads, planted]
        by_cases hr : rho = s.1.k.a.1
        · simp only [hr, if_true]; trivial
        · simp only [hr, if_false]; exact ⟨le_max_right _ _, fun _ => trivial⟩
      | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
    · exact absurd o (by simp [isOra])
  have own := (Rime.tools.owns _ _ _ _ _ _ _ _ (toFactor σ) isOra (onBelow fun _ => true) A M hM).1 (fun _ => True) (effort G.r)
    ⟨fun i => Law.calls_iff.1 (calls_begin σ), fun x s _ _ => Law.calls_iff.1 ?_, fun a s _ => ?_⟩
  · have h := Rime.tools.factors _ _ Dig (fun _ : Stem G => G.r.Wraps) stem ((toFactor σ).run A) _ (2 ^ 512) false
      (Nat.two_pow_pos _) card_dig.ge ((Rime.tools.passes _ _ _ _ _ _ _ _ _ _ _ _ pr).1
        ⟨⟨⟨⟨(0, 0), fun _ => 0, false⟩, fun _ => (G.κ.gen 0).1, fun _ _ => 0⟩, ⟨false, none, fun _ => none, [], []⟩, .empty⟩⟩
        A v _ own hv)
    rw [world_false, Bool.not_false, world_true] at h
    simp only [Gains.under, max_self, zero_add, one_mul] at h
    unfold mine
    generalize 2 ^ 512 = n at h ⊢
    exact_mod_cast h
  · rcases x with (y | x) | x
    · exact Law.calls_mono (calls_via (calls_map _ (few.f y)) (calls_lifted _)) (by unfold effort; omega)
    · exact Law.calls_mono (calls_via (calls_map _ (few.h _ _ x)) (calls_lifted _)) (by unfold effort; omega)
    · exact Law.calls_mono (calls_via (calls_reply few x s) (calls_lifted _)) (by simp)
  · exact Law.calls_mono (calls_via (calls_final few true a s) (calls_lifted _)) (by simp)
end AllLive.Proof.Fac
