import Ml87.Glaze.ReadsOn.Statement
import Ml87.Fips204.ReadsOn.Proof.Threshold
import Ml87.Glaze.Common.Tools.Calls
import Common.Hops.Proof.LawVia
-- A copy of `Glaze.ReadsOn.Proof` at the constants of ML-DSA-87.
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace Glaze.Game.ReadsOn
open Common hiding Vec
open Common.Threshold _root_.ReadsOn
variable {Γ : Setting}

/-- Marks the calls of H among the calls of a step. -/
abbrev onH {Z X : Type} : (Bytes ⊕ Z) ⊕ X → Bool := Sum.elim Sum.isLeft fun _ => false
def hashOp : Op Γ → Bool | .hash _ => true | _ => false
theorem calls_steer (R k mu x) : Law.Calls hashOp (steer (Γ := Γ) R k mu x) 128 := by
  refine calls_add (n := 64 * 1) (m := 64) (calls_each fun _ => calls_one _) fun y => calls_add (n := 64) (m := 0) ?_ fun _ => trivial
  unfold JointTest.challenges
  exact calls_each (n := 1) fun _ => zero_map (calls_one _)
theorem calls_control (k i run x l) : Law.Calls hashOp (control (Γ := Γ) k i run x l) (128 * Γ.ρ.K + 2) := by
  have d (M) : Law.Calls hashOp (digest (fun x => op (Γ := Γ) (.hash x)) k.pk M) 2 := (Prog.Calls.digest (k := 1) (fun _ => .call_one _) _ _).law
  unfold control
  split
  case h_6 =>
    split
    · split_ifs
      swap; · trivial
      refine calls_le (m := 0) (d _) (fun _ => ?_) (by omega)
      unfold op
      repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
    · trivial
  case h_7 =>
    split
    · split
      · refine zero_bind ?_ fun _ => calls_ite (calls_le (m := Γ.ρ.K * 128) (d _) (fun _ => calls_add (m := 0) (calls_each fun _ => zero_bind ?_ fun _ =>
          calls_add (m := 0) (calls_steer ..) fun _ => ?_) fun _ => trivial) (by omega)) trivial
        all_goals
          unfold op; try unfold forMembers
          repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
      · trivial
    · trivial
  all_goals
    try unfold forMembers
    try unfold op
    repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
theorem calls_operate (k i x s) : Law.Calls onH (operate (Γ := Γ) k i x s) (hashOp x).toNat := by
  cases x
  case hash => exact zero_map (calls_one _)
  all_goals
    show Law.Calls _ _ 0
    simp only [operate, ora, ask, masks, forMembers]
    repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
theorem calls_adapt (i pair sent x s) : Law.Calls onH (adapt (Γ := Γ) i pair sent x s) (onH x).toNat := by
  rcases x with (x | x) | x
  · exact zero_map (calls_one _)
  · exact zero_map (zero_call rfl)
  · show Law.Calls _ _ 0
    cases h : s x.pool <;> cases x <;> rw [adapt.eq_def] <;> simp only [h, ora₂, ask₂, forMembers]
    all_goals repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
theorem calls_inner (i run sent x s) : Law.Calls onH (inner (Γ := Γ) i run sent x s) (128 * Γ.ρ.K + 2) :=
  zero_map (calls_host (calls_adapt _ _ _) (zero_map (calls_host (calls_operate _ _) (calls_control ..) _)) _)
theorem calls_next (tr pair i p x) : Law.Calls onH (Round.next (Γ := Γ) tr pair i p x) 0 := by
  unfold Round.next
  simp only [ora₂, ask₂, forMembers]
  repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
theorem via_up {Q X α : Type} {R : Q → Type} {Y : X → Type} {g : (x : Q ⊕ X) → Prog Q R (Two R Y x)} (e : ∀ y, g (.inl y) = call y) (p : Prog Q R α) :
    (p.via fun y => call (R := Two R Y) (.inl y)).via g = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (congrArg (Prog.bind · _) (e x)).trans (congrArg _ (funext ih))
theorem calls_step₂ (i run x s) : Law.Calls onH (step₂ (Γ := Γ) i run x s) (128 * Γ.ρ.K + 3) := by
  have pool (id y) : Law.Calls onH ((s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s) fun r => (r.1, s.1, Function.update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i y : Calls₂ Γ _) 1 :=
    zero_elim trivial fun _ => calls_add (n := 1) (m := 0) (zero_map (calls_one _)) fun _ => zero_map (calls_next ..)
  have one (sent y s) := Law.calls_mono (calls_inner (Γ := Γ) i run sent y s) (Nat.le_succ _)
  unfold step₂ outer
  split
  case h_8 =>
    dsimp only; rw [show ∀ (p : Prog _ (Steps.Ans Γ) _) f g, Prog.via g (p >>= f) = p.via g >>= fun a => (f a).via g from fun _ _ _ => Hop.via_bind .., via_up fun _ => rfl]
    exact calls_le (pool _ _) (fun _ => calls_add (m := 0) (calls_inner ..) fun _ => trivial) (by omega)
  all_goals first
    | exact calls_add (m := 0) (one ..) fun _ => trivial
    | (dsimp only; rw [via_up fun _ => rfl]; exact Law.calls_mono (pool _ _) (by omega))
theorem calls_argue (i os y s) : Law.Calls onH (argue (Γ := Γ) i os y s) (onH y).toNat := by
  have pr {α : Type} (p : Code₃ Γ α) : Law.Calls onH (proving p) 0 :=
    calls_through (o := fun _ => false) (fun _ => zero_call rfl) (Prog.Calls.none p 0).law
  rcases y with (x | x) | x
  · exact zero_map (calls_one _)
  · exact zero_map (zero_call rfl)
  · show Law.Calls _ _ 0
    cases x <;> simp only [argue] <;> repeat' first | exact trivial | exact pr _ | exact zero_call rfl | apply zero_map | apply zero_elim | intro _
theorem step : Step := fun Γ C n Qr A h => by
  have st (i run x r s) : Law.Calls onH ((scheme₃ Γ).step i run x r s) (128 * Γ.ρ.K + 3) := by
    dsimp only
    split_ifs
    exacts [trivial, zero_map (calls_host (calls_argue _ _) (calls_step₂ ..) _)]
  have := calls_game (c := Sum.isLeft) (model₃ Γ n.Qa n.Qs Qr) C (a := 0) (t := 4) (fun _ _ _ _ _ _ => trivial) st (fun _ _ _ _ => calls_sample _)
    (calls_forged (model₃ Γ n.Qa n.Qs Qr) (fun _ _ _ _ => (Prog.Calls.accepts (k := 1) (fun _ => .call_one _) ..).law) 0
      fun w => (model₃ Γ n.Qa n.Qs Qr).New w w.Approved false 0) (fun x => (h x).1) fun x => (h x).2
  exact within_random (beside _) (Law.calls_mono this (by omega)) le_rfl
theorem lead_of (h : Closed) : Lead := fun ρ hρ L Qa Qs q qM a b c C Qr U j A s k =>
  (step _ C _ Qr A k).mono (add_le_add (h ρ hρ L Qa Qs q qM a b c C Qr U j A s k).1 le_rfl)
end Glaze.Game.ReadsOn
