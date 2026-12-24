import Rime.Mldsa87.Proof.BoxFrontRel
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open Rime.Mldsa87.Tokens (Head Shown)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {H : Mat → PMF (Head ρ)} {serves : Mldsa87.Bound 13 → Prop}
  {Z Q β γ σ : Type} {V : Z → Type} {κ : Type}
theorem filter_false' (o : Option β) : o.filter (fun _ => false) = none := by cases o <;> rfl
theorem fixed_leaves {g : (z : Z) → V z} {P : β → Prop} {p : Prog Z V β} (l : Leaves P p) : ∀ r ∈ (fixed g p).support, P r := by
  induction p with
  | ret a => intro r hr; obtain rfl := mem_pure_eq hr; exact l
  | draw q k ih => intro r hr; obtain ⟨b, -, hr⟩ := mem_bind_eq hr; exact ih b (l b) r hr
  | ask x k ih => exact ih _ (l _)
theorem common_lost (x : Call ρ W) (s : Front ρ W κ) (h : s.lost = true) : Leaves (fun r => r.2.lost = true) (common C' x s) := by
  cases x with
  | deal img => show Leaves _ (pure _); unfold Front.deal; split_ifs <;> exact h
  | load i E => show Leaves _ (pure _); unfold Front.load; split; dsimp only; split_ifs; all_goals first | exact h | rfl
  | activate tk total lists => exact h
  | tries => exact h
  | f | gm | ct | digits | offset => exact leaves_map _ fun _ => h
  | commit | ask | askOff => exact h
theorem fresh_lost {s : Front ρ W κ} (h : s.lost = true) (i S) : s.fresh i S = none := by
  simp [Front.fresh, h]
theorem holding_lost (exact) (x : Call ρ W) (s : Front ρ W (Kept ρ W)) (h : s.lost = true) :
    Leaves (fun r => r.2.lost = true) (holding C' exact H serves x s) := by
  cases x with
  | commit i S => simp only [holding, fresh_lost h]; exact h
  | ask n tk mu => simp only [holding, h, not_true_eq_false, decide_false, filter_false']; exact h
  | askOff n ct c => simp only [holding, h, not_true_eq_false, decide_false, filter_false']; exact h
  | _ => exact common_lost (C' := C') _ _ h
theorem host_lost (x : Call ρ W) (s : Above ρ W) (h : s.lost = true) : Leaves (fun r => r.2.lost = true) ((toTokens C').host x s) := by
  cases x with
  | commit i S => simp only [toTokens, fresh_lost h]; exact h
  | ask n tk mu => simp only [toTokens, h, not_true_eq_false, decide_false, filter_false']; exact h
  | askOff n ct c => simp only [toTokens, h, not_true_eq_false, decide_false, filter_false']; exact h
  | deal img => simp only [toTokens]; unfold Front.deal; split_ifs <;> exact h
  | load i E => simp only [toTokens]; unfold Front.load; split; dsimp only; split_ifs; all_goals first | exact h | rfl
  | tries => exact h
  | activate => exact h
  | _ => exact leaves_map _ fun _ => h
theorem right_dead (g : (z : Deep ρ W) → z.Ans) (x : Call ρ W) (p : Above ρ W × Shown ρ W.qC) (h : Dead' serves p) :
    ∀ r ∈ (fixed g (Law.nest (toTokens C').host (tok H) x p)).support, Dead' serves r.2 := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := mem_map_eq ((fixed_map ..).subst (motive := fun m => r ∈ m.support) hr)
  rcases h with h | h
  · exact .inl (serve_leaves (host_lost (C' := C') x p.1 h) p.2 q hq)
  · exact .inr fun k => h (served_of (serve_grows g _ p.2 q hq).1 (serve_grows g _ p.2 q hq).2 k)
end Rime.Mldsa87.Box
