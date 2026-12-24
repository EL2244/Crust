import GyreHelped.Proof.Blame.Real
import Common.Tools.Law
/-! # Public blame: what holds on every run

Every step of the game keeps the invariant of `GyreHelped.Blame.Real`, so it holds at the end of every run. There no
certificate names an honest holder, each published statement is a certificate against its author, and the honest signers
of an attempt sent round 1 under one binding. So these events have chance zero. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (shamir)

variable {N r : ℕ}

theorem leaves_serve_inv {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {I : σ → Prop}
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (stay : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α)
    (s : σ) (hs : I s) : Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b s hs
  | ask x k ih => exact leaves_bind' (stay x s hs) fun r hr => ih r.1 r.2 hr

/-- A program whose results are all false is true with chance zero. -/
theorem pr_zero_of_leaves (H : Bytes → Out) (expandA : Rho → Mat) {p : (W H expandA).Prog Prop}
    (h : Leaves (fun P : Prop => ¬ P) p) : (W H expandA).Pr p = 0 := by
  unfold World.Pr Env.Pr
  rw [ENNReal.toReal_eq_zero_iff]
  left
  rw [PMF.apply_eq_zero_iff]
  intro hm
  unfold Env.law at hm
  rw [PMF.mem_support_bind_iff] at hm
  obtain ⟨s, -, hs⟩ := hm
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨r, hr, e⟩ := hs
  exact lawWith_leaves h s r hr (e ▸ trivial)

/-- An event that fails in every state of the invariant has chance zero. -/
theorem play_zero {H : Bytes → Out} {expandA : Rho → Mat} (T : ℕ) (F : Forger H expandA N r) (goal : Final N r → Prop)
    (hg : ∀ f : Final N r, Real f.Γ f.share f.st → f.Γ.C.card < f.Γ.T → ¬ goal f) :
    (W H expandA).Pr (play T F goal) = 0 := by
  apply pr_zero_of_leaves
  unfold play
  refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun a _ => ?_
  refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun s _ => ?_
  refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun Cx _ => ?_
  obtain ⟨C, x⟩ := Cx
  dsimp only
  by_cases hT : T ≤ C.card
  · rw [if_pos hT]; exact not_false
  · rw [if_neg hT]
    refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun coef _ => ?_
    refine leaves_bind' (leaves_serve_inv (I := fun z : State N r × Hidden => Real ⟨H, a, image a.2 s, T, C⟩
        (shamir (modq s.1) coef) z.1) _ (fun y z hz => parties_real _ a.2 (by simpa using not_le.1 hT) y z hz) _ _
        (fun b B h => by simp at h)) fun res hres => ?_
    obtain ⟨out, st, X⟩ := res
    dsimp only
    exact hg _ hres (by simpa using not_le.1 hT)

/-- **One message for an attempt.** -/
theorem oneBinding : OneBinding := by
  intro H expandA N r T F
  refine play_zero T F _ fun _ hR _ ⟨b, a, B, t, i, j, β, β', hfd, hi, hj, hne⟩ => hne ?_
  exact oneBinding_of hR hfd hi hj

/-- **No certificate names an honest holder.** -/
theorem framesHolder_zero {H : Bytes → Out} {expandA : Rho → Mat} (T : ℕ) (F : Forger H expandA N r) :
    (W H expandA).Pr (play T F Final.FramesHolder) = 0 :=
  play_zero T F _ fun _ hR _ ⟨x, j, hj, h⟩ => not_framesHolder hR x j hj h

/-- **Each statement that an honest checker publishes is a certificate against its author.** -/
theorem convicts_zero {H : Bytes → Out} {expandA : Rho → Mat} (T : ℕ) (F : Forger H expandA N r) :
    (W H expandA).Pr (play T F fun f => ¬ f.Convicts) = 0 :=
  play_zero T F _ fun _ hR _ h => h (convicts_of hR)
end GyreHelped.Blame
