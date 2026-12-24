import Glaze.Game.Quantum.Proof.Wire.ShortTree
import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Plan
import Glaze.Game.Quantum.At228.Quantum.Statement.Whole
import Glaze.Game.Quantum.Proof.Wire.ShortHosts
/-! # The layers above the solvers pass a route on the adversary's own oracles -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Clerk Quantal own)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Tossing
export Glaze.Game.Quantum.Tossing (answer via_if)
end Glaze.Game.At228.Quantum.Tossing
namespace Glaze.Game.At228.Quantum.Tossing.Short
export Glaze.Game.Quantum.Tossing.Short (Calling clerked_routed compress_past own past routed serve_commutes serve_still via_elim via_foldlM wider)
end Glaze.Game.At228.Quantum.Tossing.Short
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing.Short
open Common hiding Vec
open Common.Threshold Classical Function _root_.Quantum
variable {Γ : Setting} {Z Z₀ β : Type} {V : Z → Type} {V₀ : Z₀ → Type} (τ : (z : Z₀) → Prog Z V (V₀ z))

/-! ## Seeds and samplers -/
variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} (C : Finset (Party Γ.ρ))
theorem unseeded_routed (𝒜 : Quantal (All.protocol D oneKey k).scheme V₀) : unseeded C (routed τ 𝒜) = routed (wider τ _) (unseeded C 𝒜) := by
  refine congrArg (Attacker.mk _ _) (funext fun x => congrArg (Tree.draw _) (funext fun s => serve_commutes _ (fun y T => ?_) _ _))
  rcases y with ((y | z) | _ | _ | _) | z
  · rfl
  · show Prog.bind (unseeding _ T) _ = _
    simp only [unseeding]; cases T z <;> rfl
  iterate 3 rfl
  refine (serve_still (V := V) (g' := fun y => call (R := Two (Move.Reply (S := (Draws.scheme D))) (Two V (Ora₄.Ans (ρ := Γ.ρ)))) (.inr (.inl y))) (fun _ => by rfl) _).trans ?_
  simp only [unseeding, Common.via_map, via_call, own, wider, via_via]
theorem recast_routed (𝒜 : Quantal (Draws.scheme D) V₀) : recast (routed τ 𝒜) = routed τ (recast 𝒜) := by
  refine congrArg (Attacker.mk _ _) (funext fun x => serve_commutes _ (fun y T => ?_) _ _)
  rcases y with (y | _ | _ | _) | z
  iterate 4 rfl
  refine (serve_still (V := V) (g' := fun y => call (R := Two (Move.Reply (S := scheme₃ Γ)) V) (.inr y)) (fun _ => by rfl) _).trans ?_
  simp only [Common.via_map, via_call, own]

/-! ## The argument -/
section
abbrev toBench := past (C := Cell Γ) (T := Tag Γ) (H := Dig) (own (wider τ (Apart.Ans (Γ := Γ))) (Move.Reply (S := scheme₂ Γ)))
theorem bench_via (p : Deep Γ β) : (bench (V := V₀) p).via (toBench τ) = bench p := by
  rw [bench, via_via]; exact congrArg p.via (funext fun x => by cases x <;> rfl)
theorem boarded_via (p : OnBoard Γ β) : (boarded (V := V₀) p).via (toBench τ) = boarded p := by
  rw [boarded, via_via]; rfl
theorem ahead_via (i s os g x) : (ahead (V := V₀) C i s os g x).via (toBench τ) = ahead C i s os g x := by
  cases x
  case pool2 => simp only [ahead, Common.via_map, via_elim, via_if, via_foldlM, Common.via_bind, Common.via_pure, bench_via, boarded_via]
  case answer =>
    simp only [ahead, Common.via_map, via_foldlM]
    congr 2; funext replies l
    split
    · rw [Common.via_bind, boarded_via]
      refine congrArg _ (funext fun y => ?_)
      split
      · simp only [Common.via_bind, via_if, Common.via_pure, bench_via, boarded_via]
      · rfl
    · rfl
  all_goals rfl
theorem behind_via (i : Party Γ.ρ) (s g x y) : (behind (V := V₀) i s g x y).via (toBench τ) = behind i s g x y := by
  unfold behind
  split
  · simp only [Common.via_map, via_if, bench_via, Common.via_pure]
  · simp only [Common.via_bind, via_elim, bench_via, boarded_via, Common.via_pure]
  · rfl
theorem measurer_via (Qa Qs Qr key) (x : Move (scheme₃ Γ)) (s) :
    (measurer (V := V₀) C Qa Qs Qr key (.inl x) s).via (toBench τ) = measurer (V := V) C Qa Qs Qr key (.inl x) s := by
  obtain ⟨w, st, g⟩ := s
  rcases x with (x | z | z) | ⟨i, run, t | ⟨x, os⟩⟩ | _ | _
  · exact (Common.via_map ..).trans (congrArg _ (boarded_via ..))
  · exact (Common.via_map ..).trans (congrArg _ (boarded_via ..))
  · exact (Common.via_map ..).trans (congrArg _ (bench_via ..))
  · simp only [measurer]
    refine (Common.via_bind ..).trans (congrArg₂ _ (boarded_via ..) (funext fun y => ?_))
    cases y
    · rfl
    · exact (Common.via_bind ..).trans (congrArg₂ _ (boarded_via ..) rfl)
  · simp only [measurer]
    refine (via_if ..).trans (congrArg₂ _ ?_ rfl)
    refine (Common.via_bind ..).trans (congrArg₂ _ (ahead_via ..) (funext fun y => ?_))
    iterate 3 refine (Common.via_bind ..).trans (congrArg₂ _ (boarded_via ..) (funext fun y => ?_))
    exact (Common.via_bind ..).trans (congrArg₂ _ (behind_via ..) rfl)
  · first | rfl | exact (Common.via_map ..).trans (congrArg _ (boarded_via ..))
  · first | rfl | exact (Common.via_map ..).trans (congrArg _ (boarded_via ..))
variable {τ}
theorem measuring_routed (u : Calling τ) (Qa Qs Qr) (𝒜 : Quantal (scheme₃ Γ) V₀) :
    measuring C Qa Qs Qr (routed τ 𝒜) = routed (wider τ _) (measuring C Qa Qs Qr 𝒜) := by
  refine congrArg (Attacker.mk _ _) (funext fun x => .trans (congrArg (Extract.compress mark · ∅) (serve_commutes (ρ' := toBench τ) _ (fun y s => ?_) _ _))
    (compress_past u.wider.own ..))
  rcases y with y | z
  · exact (serve_call ..).trans (measurer_via τ C ..).symm
  · refine (serve_still (V := V) (g' := fun y => call (R := Extract.Call.Reply (C := Cell Γ) (T := Tag Γ) Dig (Under₂ (Γ := Γ) V)) (.other (.inr (.inl y)))) (fun _ => by rfl) _).trans ?_
    simp only [measurer, Common.via_map, via_call, past, Extract.lift, own, wider, via_via]
end

/-! ## The pool -/
section
variable (s : Clerk Γ)
variable {τ}
/-- **The adversary with both databases passes the route on.** -/
theorem stacked_routed (u : Calling τ) (n : Numbers) (Qr) (𝒜 : Quantal (scheme₃ Γ) V₀) :
    stacked n Qr C (routed τ 𝒜) = routed (wider (wider τ _) _) (stacked n Qr C 𝒜) := by
  rw [stacked, measuring_routed C u, clerked_routed C u.wider]; rfl
end
end Glaze.Game.At228.Quantum.Tossing.Short
